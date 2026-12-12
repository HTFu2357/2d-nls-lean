import IP.LinearCoefficient
import IP.FourierProbability

/-!
# One event for all subcritical Sobolev exponents and bounded intervals

Comparing two finite cutoff paths commutes with restriction in time and
lowering the Sobolev exponent. Countably many rational exponents and
integer intervals therefore suffice for the almost-sure Cauchy property.
-/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology
namespace IP

/-- The scalar Fourier cutoff limit, common to all Sobolev exponents and time intervals. -/
def fourierLimit (α : ℝ) (g : Frequency → ℂ) (n : ℕ) (t : ℝ) (k : Frequency) : ℂ :=
  limUnder atTop (fun N => fourierCoefficient α g N n k t)

theorem pathLimit_apply_eq_fourierLimit {α s T : ℝ} {g : Frequency → ℂ} {n : ℕ}
    {u : SobolevPath T} (hu : Tendsto (fun N => cutoffSobolevPath α s T g N n) atTop (𝓝 u))
    (t : Set.Icc (-T) T) (k : Frequency) :
    u t k = (sobolevWeight s k : ℂ) * fourierLimit α g n t k := by
  have hc : Continuous (fun v : SobolevPath T => v t k) :=
    ((continuous_apply k).comp lp.uniformContinuous_coe.continuous).comp (continuous_eval_const t)
  have h := (hc.continuousAt.tendsto.comp hu).const_mul (sobolevWeight s k : ℂ)⁻¹
  have hw : (sobolevWeight s k : ℂ) ≠ 0 := by exact_mod_cast (sobolevWeight_pos s k).ne'
  have hcoef : Tendsto (fun N => fourierCoefficient α g N n k t) atTop
      (𝓝 ((sobolevWeight s k : ℂ)⁻¹ * u t k)) := by
    simpa only [Function.comp_apply, cutoffSobolevPath_apply, inv_mul_cancel_left₀ hw] using h
  rw [fourierLimit, hcoef.limUnder_eq, mul_inv_cancel_left₀ hw]

theorem dist_cutoffSobolevPath_mono (α : ℝ) {s r T R : ℝ} (hs : s ≤ r) (hT : T ≤ R)
    (g : FourierSample) (M N n : ℕ) :
    dist (cutoffSobolevPath α s T g M n) (cutoffSobolevPath α s T g N n) ≤
      dist (cutoffSobolevPath α r R g M n) (cutoffSobolevPath α r R g N n) := by
  apply (ContinuousMap.dist_le dist_nonneg).mpr
  intro t
  let t' : Set.Icc (-R) R := ⟨t, (neg_le_neg hT).trans t.property.1, t.property.2.trans hT⟩
  apply le_trans _ (ContinuousMap.dist_apply_le_dist (f := cutoffSobolevPath α r R g M n)
    (g := cutoffSobolevPath α r R g N n) t')
  rw [dist_eq_norm, dist_eq_norm]
  apply lp.norm_le_of_forall_sum_le (p := 2) (by norm_num) (norm_nonneg _)
  intro S
  apply le_trans _ (lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) _ S)
  apply Finset.sum_le_sum
  intro k _
  have hw : sobolevWeight s k ≤ sobolevWeight r k := by
    apply Real.rpow_le_rpow_of_exponent_le _ (by linarith)
    unfold frequencySq
    nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
  simp only [lp.coeFn_sub, Pi.sub_apply, cutoffSobolevPath_apply, ← mul_sub,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sobolevWeight_pos _ _),
    ENNReal.toReal_ofNat, Real.rpow_two]
  exact pow_le_pow_left₀ (mul_nonneg (sobolevWeight_pos _ _).le (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hw (norm_nonneg _)) 2

/-- The coordinates of every limit on the common event are given by the
same scalar Fourier path, independently of the Sobolev exponent and interval. -/
theorem ae_all_fourierLimit_of_cauchy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (α : ℝ) (g : Ω → FourierSample) (n : ℕ)
    (h : ∀ (q : ℚ), (q : ℝ) < -α → ∀ J : ℕ, ∀ᵐ ω ∂μ,
      CauchySeq (fun N => cutoffSobolevPath α q J (g ω) N n)) :
    ∀ᵐ ω ∂μ, ∀ s : ℝ, s < -α → ∀ T : ℝ, 0 ≤ T →
      ∃ u : SobolevPath T, Tendsto (fun N => cutoffSobolevPath α s T (g ω) N n) atTop (𝓝 u) ∧
        ∀ (t : Set.Icc (-T) T) (k : Frequency),
          u t k = (sobolevWeight s k : ℂ) * fourierLimit α (g ω) n t k := by
  have hq : ∀ᵐ ω ∂μ, ∀ q : {q : ℚ // (q : ℝ) < -α}, ∀ J : ℕ,
      CauchySeq (fun N => cutoffSobolevPath α q.val J (g ω) N n) :=
    ae_all_iff.mpr fun q => ae_all_iff.mpr (h q.val q.property)
  filter_upwards [hq] with ω hω
  intro s hs T _
  obtain ⟨q, hsq, hqα⟩ := exists_rat_btwn hs
  obtain ⟨J, hTJ⟩ := exists_nat_ge T
  have hc : CauchySeq (fun N => cutoffSobolevPath α s T (g ω) N n) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨K,hK⟩ := Metric.cauchySeq_iff.mp (hω ⟨q,hqα⟩ J) ε hε
    exact ⟨K,fun M hM N hN => (dist_cutoffSobolevPath_mono α hsq.le hTJ _ _ _ _).trans_lt
      (hK M hM N hN)⟩
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨u,hu,pathLimit_apply_eq_fourierLimit hu⟩

end IP
