import IP.TheoremAllOrders
import IP.IsometricPathLimit
import IP.SobolevFourier

/-! Theorem 1.4 of `IP.tex` in the Sobolev completion of spatial trigonometric
polynomials on the two-dimensional torus. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace IP

/-- The unweighted coefficients of the spatial cutoff polynomial at a given time. -/
def cutoffAmplitudes (α : ℝ) (g : Frequency → ℂ) (N n : ℕ) (t : ℝ) : Frequency →₀ ℂ :=
  Finsupp.onFinset (interactionCoefficient α g N n).support
    (fun k => fourierCoefficient α g N n k t) (by
      intro k hk
      by_contra h
      exact hk (by simp [fourierCoefficient, Finsupp.not_mem_support_iff.mp h]))

private theorem cutoffPolynomial_eq_synthesis (α s T : ℝ) (g : Frequency → ℂ) (N n : ℕ)
    (t : Set.Icc (-T) T) :
    sobolevPolynomial s (cutoffAmplitudes α g N n t) =
      (sobolevFourierIso s).symm (cutoffSobolevPath α s T g N n t) := by
  apply (sobolevFourierIso s).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply lp.ext
  funext k
  rw [sobolevFourierIso_polynomial_apply, cutoffSobolevPath_apply]
  rfl

/-- The order-`n` Duhamel coefficient, as a continuous path of spatial
trigonometric polynomials embedded in `H^s`. -/
def torusCutoffPath (α s T : ℝ) (g : Frequency → ℂ) (N n : ℕ) :
    C(Set.Icc (-T) T, TorusSobolev s) where
  toFun t := sobolevPolynomial s (cutoffAmplitudes α g N n t)
  continuous_toFun := by
    simp_rw [cutoffPolynomial_eq_synthesis α s T g N n]
    exact (sobolevFourierIso s).symm.continuous.comp (cutoffSobolevPath α s T g N n).continuous

theorem torusCutoffPath_eq (α s T : ℝ) (g : Frequency → ℂ) (N n : ℕ) :
    torusCutoffPath α s T g N n =
      pathCongr (sobolevFourierIso s).symm T (cutoffSobolevPath α s T g N n) :=
  ContinuousMap.ext (cutoffPolynomial_eq_synthesis α s T g N n)

/-- The spatial polynomial at each time has exactly the unweighted Fourier
coefficient specified by the manuscript's finite Duhamel recursion. -/
theorem torusFourierCoeff_cutoff (α s T : ℝ) (g : Frequency → ℂ) (N n : ℕ)
    (t : Set.Icc (-T) T) (k : Frequency) :
    torusFourierCoeff s (torusCutoffPath α s T g N n t) k = fourierCoefficient α g N n k t := by
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (sobolevWeight_pos s k).ne')
  rw [weight_mul_torusFourierCoeff]
  exact sobolevFourierIso_polynomial_apply s (cutoffAmplitudes α g N n t) k

/-- A single time-dependent field with compatible continuous Sobolev paths
on every compact interval and at every index below `σ`. The common Fourier
coefficients identify its restrictions on overlaps, including across indices. -/
structure LocalTorusPath (σ : ℝ) where
  restrict (s : ℝ) (hs : s < σ) (T : ℝ) (hT : 0 < T) : C(Set.Icc (-T) T, TorusSobolev s)
  fourier : ℝ → Frequency → ℂ
  fourier_restrict : ∀ s hs T hT (t : Set.Icc (-T) T) k,
    (sobolevWeightedFourierIso s (restrict s hs T hT t)).val k = fourier t k

instance (σ : ℝ) : Nonempty (LocalTorusPath σ) :=
  ⟨⟨fun _ _ _ _ => 0, fun _ _ => 0, by
    intro s hs T hT t k
    rw [sobolevWeightedFourierIso_apply]
    simp [torusFourierCoeff]⟩⟩

private def ConvergesOnIntervals (α : ℝ) (g : Frequency → ℂ) (n : ℕ)
    (u : LocalTorusPath (-α)) : Prop :=
  ∀ s hs T hT, Tendsto (fun N => torusCutoffPath α s T g N n) atTop (𝓝 (u.restrict s hs T hT))

private theorem exists_localPath {α : ℝ} {g : Frequency → ℂ} {n : ℕ}
    (h : ∀ s : ℝ, s < -α → ∀ T : ℝ, 0 ≤ T →
      ∃ v : SobolevPath T,
        Tendsto (fun N => cutoffSobolevPath α s T g N n) atTop (𝓝 v) ∧
        ∀ (t : Set.Icc (-T) T) k, v t k = (sobolevWeight s k : ℂ) * fourierLimit α g n t k) :
    ∃ u : LocalTorusPath (-α), ConvergesOnIntervals α g n u := by
  choose v hv hcoeff using h
  let u : LocalTorusPath (-α) := {
    restrict := fun s hs T hT => pathCongr (sobolevFourierIso s).symm T (v s hs T hT.le)
    fourier := fourierLimit α g n
    fourier_restrict := by
      intro s hs T hT t k
      rw [sobolevWeightedFourierIso_apply]
      apply mul_left_cancel₀ (show (sobolevWeight s k : ℂ) ≠ 0 by
        exact_mod_cast (sobolevWeight_pos s k).ne')
      rw [weight_mul_torusFourierCoeff, pathCongr_apply, LinearIsometryEquiv.apply_symm_apply]
      exact hcoeff s hs T hT.le t k }
  refine ⟨u, ?_⟩
  intro s hs T hT
  simp_rw [torusCutoffPath_eq]
  exact ((pathCongr (sobolevFourierIso s).symm T).continuous.tendsto _).comp (hv s hs T hT.le)

/-- Theorem 1.4. For fixed `0 ≤ α < 1` there is one random path per order.
For all `s < -α` and `0 < T < ∞`, the full sequence of cutoff polynomials
converges to its restriction in every finite Bochner `L^p`, `p ≥ 1`. A single
probability-one event gives uniform-in-time Sobolev convergence for all
orders, exponents and compact intervals. -/
theorem theorem_1_4_torus {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α : ℝ} (hα : 0 ≤ α) (hα' : α < 1)
    (g : Frequency → Ω → ℂ) (hg : ∀ k, MeasurePreserving (g k) μ circularGaussian)
    (hind : iIndepFun g μ) :
    ∃ u : ℕ → Ω → LocalTorusPath (-α),
      (∀ (n : ℕ) (s : ℝ) (hs : s < -α) (T : ℝ) (hT : 0 < T)
          (p : ℝ≥0∞) (hp : 1 ≤ p) (_ : p ≠ ∞),
        letI : Fact (1 ≤ p) := ⟨hp⟩
        ∃ (hN : ∀ N, MemLp (fun ω => torusCutoffPath α s T (fun k => g k ω) N n) p μ)
          (hU : MemLp (fun ω => (u n ω).restrict s hs T hT) p μ),
          Tendsto (fun N => (hN N).toLp _) atTop (𝓝 (hU.toLp _))) ∧
      ∀ᵐ ω ∂μ, ∀ n s hs T hT,
        Tendsto (fun N => torusCutoffPath α s T (fun k => g k ω) N n)
          atTop (𝓝 ((u n ω).restrict s hs T hT)) := by
  classical
  let u (n : ℕ) (ω : Ω) : LocalTorusPath (-α) :=
    Classical.epsilon (ConvergesOnIntervals α (fun k => g k ω) n)
  have hcommon : ∀ᵐ ω ∂μ, ∀ n, ConvergesOnIntervals α (fun k => g k ω) n (u n ω) := by
    filter_upwards [theorem_1_4_simultaneous hα hα' g hg hind] with ω hω
    exact fun n => Classical.epsilon_spec (exists_localPath (hω n))
  refine ⟨u, ?_, hcommon⟩
  intro n s hs T hT p hp hpfin
  letI : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨V,hV⟩ := theorem_1_4 hα hα' hs hT.le g hg hind n
  let e := pathCongr (sobolevFourierIso s).symm T
  have htransport := hV.map_isometry e
  have hlim : HasCutoffLimit μ (fun N ω => torusCutoffPath α s T (fun k => g k ω) N n)
      (fun ω => e (V ω)) := by simpa only [torusCutoffPath_eq, e] using htransport
  have heq : (fun ω => e (V ω)) =ᵐ[μ] fun ω => (u n ω).restrict s hs T hT := by
    filter_upwards [hlim.1, hcommon] with ω hv hu
    exact tendsto_nhds_unique hv (hu n s hs T hT)
  obtain ⟨hN,hU,ht⟩ := hlim.2 p hp hpfin
  refine ⟨hN, hU.ae_eq heq, ?_⟩
  rwa [← MemLp.toLp_congr hU (hU.ae_eq heq) heq]

end IP
