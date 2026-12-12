import IP.FourierCoefficients
import IP.FreePath
import IP.LatticeSummability

/-!
# The order-zero coefficient of Theorem 1.4

We realize $H^s$ by the isometric Fourier coordinates
$u \mapsto (\langle k\rangle^s \widehat u(k))_k$ in complex ℓ². In these
coordinates the order-zero coefficient is a finite sum of free modes.
All cutoffs act on the original data at the Euclidean radius in `IP.tex`.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace IP

def sobolevWeight (s : ℝ) (k : Frequency) : ℝ := (1 + frequencySq k) ^ (s / 2)

theorem sobolevWeight_pos (s : ℝ) (k : Frequency) : 0 < sobolevWeight s k := by
  unfold sobolevWeight frequencySq
  positivity

theorem sobolevWeight_add (s r : ℝ) (k : Frequency) :
    sobolevWeight (s + r) k = sobolevWeight s k * sobolevWeight r k := by
  simp only [sobolevWeight, add_div]
  exact Real.rpow_add (by unfold frequencySq; positivity) _ _

/-- The actual cutoff coefficient at any Duhamel order, in weighted ℓ² coordinates. -/
def cutoffSobolevPath (α s T : ℝ) (g : Frequency → ℂ) (N n : ℕ) : SobolevPath T where
  toFun t := ∑ k ∈ (interactionCoefficient α g N n).support,
    lp.single 2 k ((sobolevWeight s k : ℂ) * fourierCoefficient α g N n k t)
  continuous_toFun := by
    apply continuous_finset_sum
    intro k _
    exact (lp.isometry_single (E := fun _ : Frequency => ℂ) (p := 2) k).continuous.comp
      (continuous_const.mul ((continuous_fourierCoefficient α g N n k).comp continuous_subtype_val))

theorem cutoffSobolevPath_apply (α s T : ℝ) (g : Frequency → ℂ) (N n : ℕ)
    (t : Set.Icc (-T) T) (k : Frequency) :
    cutoffSobolevPath α s T g N n t k =
      (sobolevWeight s k : ℂ) * fourierCoefficient α g N n k t := by
  change (∑ j ∈ (interactionCoefficient α g N n).support,
    (lp.single 2 j ((sobolevWeight s j : ℂ) * fourierCoefficient α g N n j t) : FourierHilbert)) k = _
  simp only [lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply, Finset.sum_pi_single]
  split_ifs with hk
  · rfl
  · simp [fourierCoefficient, Finsupp.not_mem_support_iff.mp hk]

theorem cutoffSobolevPath_zero (α s T : ℝ) (g : Frequency → ℂ) (N : ℕ) :
    cutoffSobolevPath α s T g N 0 = ∑ k ∈ frequencyBall N,
      freeMode T (frequencySq k) k ((sobolevWeight (s + (α - 1)) k : ℂ) * g k) := by
  ext t k
  rw [cutoffSobolevPath_apply, fourierCoefficient_zero]
  simp only [ContinuousMap.sum_apply, freeMode, ContinuousMap.coe_mk, lp.coeFn_sum,
    lp.coeFn_single, Finset.sum_apply, Finset.sum_pi_single]
  split_ifs with hk
  · simp only [sobolevWeight_add, Complex.ofReal_mul, Complex.ofReal_neg]
    have hphase : (-(frequencySq k : ℂ) * Complex.I * (t : ℝ)) =
        (-((t : ℝ) : ℂ) * (frequencySq k : ℂ) * Complex.I) := by ring
    rw [hphase]
    unfold sobolevWeight
    ring
  · simp

theorem summable_sq_sobolevWeight {α s : ℝ} (hs : s < -α) :
    Summable fun k => (sobolevWeight (s + (α - 1)) k) ^ 2 := by
  convert summable_sobolev_variance hs using 1
  funext k
  unfold sobolevWeight frequencySq
  rw [← Real.rpow_mul_natCast (by positivity), ← add_assoc]
  congr 1
  push_cast
  ring

theorem ae_summable_weighted_amplitudes
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {α s : ℝ}
    (hs : s < -α) (g : Frequency → Ω → ℂ)
    (hint : ∀ k, Integrable (fun ω => ‖g k ω‖ ^ 2) μ)
    (hunit : ∀ k, ∫ ω, ‖g k ω‖ ^ 2 ∂μ = 1) :
    ∀ᵐ ω ∂μ, Summable fun k => ‖(sobolevWeight (s + (α - 1)) k : ℂ) * g k ω‖ ^ 2 := by
  let w := sobolevWeight (s + (α - 1))
  have hsum : Summable (fun k => ∫ ω, (w k)^2 * ‖g k ω‖^2 ∂μ) := by
    simpa only [integral_const_mul, hunit, mul_one] using summable_sq_sobolevWeight hs
  filter_upwards [ae_summable_energy (μ := μ)
    (fun k => (hint k).const_mul ((w k)^2)) (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hsum]
    with ω hω
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (sobolevWeight_pos _ _), mul_pow, w] using hω

private theorem tendsto_cutoff_zero_of_summable {α s T : ℝ} (hT : 0 ≤ T)
    (g : Frequency → ℂ) (ha : Summable fun k => ‖(sobolevWeight (s + (α - 1)) k : ℂ) * g k‖ ^ 2) :
    Tendsto (fun N => cutoffSobolevPath α s T g N 0) atTop
      (𝓝 (∑' k, freeMode T (frequencySq k) k ((sobolevWeight (s + (α - 1)) k : ℂ) * g k))) := by
  simpa only [cutoffSobolevPath_zero] using
    (summable_freeMode hT frequencySq ha).hasSum.comp tendsto_frequencyBall

/-- A single full-measure event works on every bounded time interval and
for every subcritical Sobolev exponent in the order-zero case. -/
theorem ae_all_tendsto_cutoffSobolevPath_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (α : ℝ) (g : Frequency → Ω → ℂ)
    (hint : ∀ k, Integrable (fun ω => ‖g k ω‖ ^ 2) μ)
    (hunit : ∀ k, ∫ ω, ‖g k ω‖ ^ 2 ∂μ = 1) :
    ∀ᵐ ω ∂μ, ∀ s : ℝ, s < -α → ∀ T : ℝ, 0 ≤ T →
      Tendsto (fun N => cutoffSobolevPath α s T (fun k => g k ω) N 0) atTop
        (𝓝 (∑' k, freeMode T (frequencySq k) k
          ((sobolevWeight (s + (α - 1)) k : ℂ) * g k ω))) := by
  have hq (q : {q : ℚ // (q : ℝ) < -α}) :=
    ae_summable_weighted_amplitudes q.property g hint hunit
  filter_upwards [ae_all_iff.mpr hq] with ω hω
  intro s hs T hT
  obtain ⟨q, hsq, hqα⟩ := exists_rat_btwn hs
  apply tendsto_cutoff_zero_of_summable hT
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ (hω ⟨q, hqα⟩)
  intro k
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sobolevWeight_pos _ _)]
  have hbase : 1 ≤ 1 + frequencySq k := by unfold frequencySq; nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
  apply pow_le_pow_left₀ (mul_nonneg (sobolevWeight_pos _ _).le (norm_nonneg _)) _ 2
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hbase (by linarith))
    (norm_nonneg _)

end IP
