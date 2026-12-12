import IP.LinearCoefficient
import IP.GaussianMoments
import IP.FourierProbability
import IP.FreePathLp

/-!
# The Gaussian order-zero case of Theorem 1.4

The limit is the free Fourier series. We use the same random path for
almost-sure convergence and for every finite Bochner exponent. Only the
marginal law enters the proof at this order.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology NNReal ENNReal

namespace IP

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The free random Fourier series, with the Sobolev weight included in each coordinate. -/
def freeSobolevLimit (α s T : ℝ) (g : Frequency → Ω → ℂ) (ω : Ω) : SobolevPath T :=
  ∑' k, freeMode T (frequencySq k) k ((sobolevWeight (s + (α - 1)) k : ℂ) * g k ω)

private theorem memLp_gaussian_marginal {p : ℝ≥0∞} (hp : p ≠ ∞)
    {X : Ω → ℂ} (hX : MeasurePreserving X μ circularGaussian) : MemLp X p μ := by
  have h := (memLp_id_circularGaussian p.toNNReal).comp_measurePreserving hX
  simpa only [ENNReal.coe_toNNReal hp, Function.id_comp] using h

theorem ae_all_tendsto_gaussian_free (α : ℝ) (g : Frequency → Ω → ℂ)
    (hg : ∀ k, MeasurePreserving (g k) μ circularGaussian) :
    ∀ᵐ ω ∂μ, ∀ s : ℝ, s < -α → ∀ T : ℝ, 0 ≤ T →
      Tendsto (fun N => cutoffSobolevPath α s T (fun k => g k ω) N 0)
        atTop (𝓝 (freeSobolevLimit α s T g ω)) := by
  apply ae_all_tendsto_cutoffSobolevPath_zero α g
  · intro k
    exact (memLp_gaussian_marginal (p := 2) (by norm_num) (hg k)).integrable_norm_pow (p := 2)
      (by decide)
  · intro k
    have hm : AEStronglyMeasurable (fun z : ℂ => ‖z‖ ^ 2) (μ.map (g k)) :=
      (continuous_norm.pow 2).aestronglyMeasurable
    rw [← integral_map (hg k).aemeasurable hm, (hg k).map_eq]
    exact integral_norm_sq_circularGaussian

/-- The two convergence assertions for the actual order-zero Duhamel coefficient. -/
theorem theorem_1_4_zero [IsProbabilityMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {α s T : ℝ} (hs : s < -α) (hT : 0 ≤ T) (g : Frequency → Ω → ℂ)
    (hg : ∀ k, MeasurePreserving (g k) μ circularGaussian) :
    (∀ᵐ ω ∂μ, Tendsto (fun N => cutoffSobolevPath α s T (fun k => g k ω) N 0)
      atTop (𝓝 (freeSobolevLimit α s T g ω))) ∧
    ∃ (hcut : ∀ N, MemLp (fun ω => cutoffSobolevPath α s T (fun k => g k ω) N 0) p μ)
      (hlim : MemLp (freeSobolevLimit α s T g) p μ),
      Tendsto (fun N => (hcut N).toLp _) atTop (𝓝 (hlim.toLp _)) := by
  have hae := (ae_all_tendsto_gaussian_free α g hg).mono fun _ h => h s hs T hT
  refine ⟨hae, ?_⟩
  let w := sobolevWeight (s + (α - 1))
  let a (k : Frequency) := (w k : ℂ) • g k
  have ha (k) : MemLp (a k) (p * 2) μ :=
    (memLp_gaussian_marginal (ENNReal.mul_ne_top hp (by norm_num)) (hg k)).const_smul _
  let C := (eLpNorm (id : ℂ → ℂ) (p * 2) circularGaussian).toReal
  have hnorm (k) : (eLpNorm (a k) (p * 2) μ).toReal = w k * C := by
    have he : eLpNorm (g k) (p * 2) μ = eLpNorm (id : ℂ → ℂ) (p * 2) circularGaussian :=
      eLpNorm_comp_measurePreserving (g := id) continuous_id.aestronglyMeasurable (hg k)
    simp only [a, eLpNorm_const_smul, ENNReal.toReal_mul, he]
    rw [← ofReal_norm_eq_enorm, ENNReal.toReal_ofReal (norm_nonneg _), Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (sobolevWeight_pos _ _)]
  have hsum : Summable fun k => (eLpNorm (a k) (p * 2) μ).toReal ^ 2 := by
    simp_rw [hnorm, mul_pow]
    exact (summable_sq_sobolevWeight hs).mul_right (C ^ 2)
  have hp2 : p ≤ p * 2 := by simpa only [mul_two] using (le_add_right le_rfl : p ≤ p + p)
  obtain ⟨hlim, hconv⟩ := tendsto_freeModeLp_of_ae hT frequencySq (Fact.out : 1 ≤ p)
    hp2 ha hsum frequencyBall tendsto_frequencyBall (u := freeSobolevLimit α s T g)
    (by simpa only [cutoffSobolevPath_zero] using hae)
  have hrep (N : ℕ) :
      ⇑(∑ k ∈ frequencyBall N, freeModeLp T (frequencySq k) k ((ha k).mono_exponent hp2))
        =ᵐ[μ] fun ω => cutoffSobolevPath α s T (fun k => g k ω) N 0 := by
    simpa only [cutoffSobolevPath_zero] using
      freeModeLp_sum_ae T frequencySq (fun k => (ha k).mono_exponent hp2) (frequencyBall N)
  let hcut (N : ℕ) := (Lp.memLp _).ae_eq (hrep N)
  refine ⟨hcut, hlim, ?_⟩
  convert hconv using 1
  funext N
  exact Lp.ext ((hcut N).coeFn_toLp.trans (hrep N).symm)

/-- On the canonical product space the hypotheses about the Gaussian data are discharged. -/
theorem theorem_1_4_zero_canonical {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {α s T : ℝ} (hs : s < -α) (hT : 0 ≤ T) :
    let μ := fourierProductLaw circularGaussian
    let u := freeSobolevLimit α s T (fun k (ω : FourierSample) => ω k)
    (∀ᵐ ω ∂μ, Tendsto (fun N => cutoffSobolevPath α s T ω N 0) atTop (𝓝 (u ω))) ∧
    ∃ (hcut : ∀ N, MemLp (fun ω => cutoffSobolevPath α s T ω N 0) p μ)
      (hlim : MemLp u p μ), Tendsto (fun N => (hcut N).toLp _) atTop (𝓝 (hlim.toLp _)) :=
  theorem_1_4_zero hp hs hT _ (measurePreserving_fourierEval circularGaussian)

end IP
