import IP.AllOrderFixedTime
import IP.AllOrderPathLimit
import IP.AllOrderTimeGrid
import IP.CutoffRegularity
import IP.GaussianFreeEvolution

/-! Theorem 1.4 (`t:conv`) of `IP.tex` at arbitrary Duhamel order. -/

noncomputable section
open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology
namespace IP

private abbrev productGaussian := fourierProductLaw circularGaussian

private theorem positive_order_limit {α s T : ℝ} (hα : 0 ≤ α) (hα' : α < 1)
    (hs : s < -α) (hT : 0 ≤ T) {n : ℕ} (hn : 0 < n) :
    ∃ U, HasCutoffLimit productGaussian (fun N g => cutoffSobolevPath α s T g N n) U := by
  let β := 3*tailExponent α/8
  have hc := tailExponent_pos hα hα'
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβ' : β/2 ≤ 1 := by dsimp [β]; linarith [tailExponent_le_one (alpha := α)]
  apply cutoff_path_limit_of_estimates hT hβ hβ' n (4*(n+1)+4)
  · rw [show 2*β = 3*tailExponent α/4 by dsimp [β]; ring]
    exact allOrder_fixedTime_meanSquare hα hα' hs hn
  · exact fun q hq => cutoff_difference_timeGrid_majorant hα'.le (by linarith) hT n q hq

/-- All positive integer cutoffs converge almost surely and in every finite
Bochner space on the canonical Gaussian probability space. -/
theorem theorem_1_4_canonical {α s T : ℝ} (hα : 0 ≤ α) (hα' : α < 1) (hs : s < -α)
    (hT : 0 ≤ T) (n : ℕ) :
    ∃ U, HasCutoffLimit productGaussian (fun N g => cutoffSobolevPath α s T g N n) U := by
  cases n with
  | zero =>
    refine ⟨freeSobolevLimit α s T (fun k (g : FourierSample) => g k),
      (theorem_1_4_zero_canonical (p := 2) (by simp) hs hT).1,?_⟩
    intro p hp hfin
    letI : Fact (1 ≤ p) := ⟨hp⟩
    exact (theorem_1_4_zero_canonical hfin hs hT).2
  | succ n => exact positive_order_limit hα hα' hs hT (Nat.succ_pos n)

/-- Theorem 1.4 on any realization of the iid circular complex Gaussian
Fourier data. Constants in the proof may depend on the order. -/
theorem theorem_1_4 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α s T : ℝ} (hα : 0 ≤ α) (hα' : α < 1) (hs : s < -α) (hT : 0 ≤ T)
    (g : Frequency → Ω → ℂ) (hg : ∀ k, MeasurePreserving (g k) μ circularGaussian)
    (hind : iIndepFun g μ) (n : ℕ) :
    ∃ U, HasCutoffLimit μ (fun N ω => cutoffSobolevPath α s T (fun k => g k ω) N n) U := by
  obtain ⟨U,hU⟩ := theorem_1_4_canonical hα hα' hs hT n
  exact ⟨_,hasCutoffLimit_pullback _ (measurePreserving_fourierFamily circularGaussian g hg hind) _ U hU⟩

/-- The same path representing the Bochner limits has the indicated Fourier
coordinates almost surely, at every time in the interval. -/
theorem theorem_1_4_fourierLimit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α s T : ℝ} (hα : 0 ≤ α) (hα' : α < 1) (hs : s < -α) (hT : 0 ≤ T)
    (g : Frequency → Ω → ℂ) (hg : ∀ k, MeasurePreserving (g k) μ circularGaussian)
    (hind : iIndepFun g μ) (n : ℕ) :
    ∃ U, HasCutoffLimit μ (fun N ω => cutoffSobolevPath α s T (fun k => g k ω) N n) U ∧
      ∀ᵐ ω ∂μ, ∀ (t : Set.Icc (-T) T) (k : Frequency),
        U ω t k = (sobolevWeight s k : ℂ) * fourierLimit α (fun j => g j ω) n t k := by
  obtain ⟨U,hU⟩ := theorem_1_4 hα hα' hs hT g hg hind n
  exact ⟨U,hU,hU.1.mono (fun _ h => pathLimit_apply_eq_fourierLimit h)⟩

/-- A single probability-one event works for all orders, intervals and
Sobolev indices. The Fourier coefficients identify the same random path
under every restriction of the time interval or change of index. -/
theorem theorem_1_4_simultaneous {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α : ℝ} (hα : 0 ≤ α) (hα' : α < 1)
    (g : Frequency → Ω → ℂ) (hg : ∀ k, MeasurePreserving (g k) μ circularGaussian)
    (hind : iIndepFun g μ) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, ∀ s : ℝ, s < -α → ∀ T : ℝ, 0 ≤ T →
      ∃ u : SobolevPath T,
        Tendsto (fun N => cutoffSobolevPath α s T (fun k => g k ω) N n) atTop (𝓝 u) ∧
        ∀ (t : Set.Icc (-T) T) k, u t k =
          (sobolevWeight s k : ℂ) * fourierLimit α (fun j => g j ω) n t k := by
  apply ae_all_iff.mpr
  intro n
  apply ae_all_fourierLimit_of_cauchy
  intro q hq J
  obtain ⟨U,hae,_⟩ := theorem_1_4 hα hα' hq (Nat.cast_nonneg J) g hg hind n
  exact hae.mono fun _ h => h.cauchySeq

end IP
