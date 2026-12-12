import IP.FreePath
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Bochner convergence of the free evolution

The free case of Theorem 1.4 in `IP.tex` follows from the pathwise Parseval
identity and Minkowski's inequality applied to the squared coordinate norms.
This argument requires only individual moment bounds on the amplitudes.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal

namespace IP

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p q : ℝ≥0∞}

theorem memLp_freeMode (T energy : ℝ) (k : ℤ × ℤ) {a : Ω → ℂ} (ha : MemLp a p μ) :
    MemLp (fun ω => freeMode T energy k (a ω)) p μ := by
  simp_rw [freeMode_eq_smul T energy k (a _)]
  apply ha.of_le_mul (c := ‖freeMode T energy k 1‖) (ha.1.smul_const _)
  exact ae_of_all μ fun ω =>
    (norm_smul_le (a ω) (freeMode T energy k 1)).trans_eq (mul_comm _ _)

def freeModeLp (T energy : ℝ) (k : ℤ × ℤ) {a : Ω → ℂ} (ha : MemLp a p μ) :
    Lp (SobolevPath T) p μ :=
  (memLp_freeMode T energy k ha).toLp _

theorem freeModeLp_sum_ae (T : ℝ) (energy : ℤ × ℤ → ℝ) {a : ℤ × ℤ → Ω → ℂ}
    (ha : ∀ k, MemLp (a k) p μ) (S : Finset (ℤ × ℤ)) :
    ⇑(∑ k ∈ S, freeModeLp T (energy k) k (ha k)) =ᵐ[μ]
      fun ω => ∑ k ∈ S, freeMode T (energy k) k (a k ω) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Lp.coeFn_zero (SobolevPath T) p μ)
  | @insert k S hk ih =>
    simp only [Finset.sum_insert hk]
    exact (Lp.coeFn_add _ _).trans ((memLp_freeMode T (energy k) k (ha k)).coeFn_toLp.add ih)

private theorem eLpNorm_sq_norm {E : Type*} [NormedAddCommGroup E] (f : Ω → E) :
    eLpNorm (fun ω => ‖f ω‖ ^ 2) q μ = (eLpNorm f (q * 2) μ) ^ 2 := by
  simpa using (eLpNorm_norm_rpow (μ := μ) (p := q) f (by norm_num : (0 : ℝ) < 2))

/-- Squaring the path norm permits summation of squared marginal norms, for
arbitrary dependence between the random amplitudes. -/
theorem eLpNorm_sq_freeMode_sum_le {T : ℝ} (hT : 0 ≤ T) (energy : ℤ × ℤ → ℝ)
    {a : ℤ × ℤ → Ω → ℂ} (ha : ∀ k, AEStronglyMeasurable (a k) μ) (hq : 1 ≤ q)
    (S : Finset (ℤ × ℤ)) :
    (eLpNorm (fun ω => ∑ k ∈ S, freeMode T (energy k) k (a k ω)) (q * 2) μ) ^ 2 ≤
      ∑ k ∈ S, (eLpNorm (a k) (q * 2) μ) ^ 2 := by
  rw [← eLpNorm_sq_norm]
  simp_rw [norm_sq_freeMode_sum hT]
  have h := eLpNorm_sum_le (s := S) (p := q) (μ := μ)
    (f := fun k ω => ‖a k ω‖ ^ 2) (fun k _ => (ha k).norm.pow 2) hq
  rw [show (fun ω => ∑ k ∈ S, ‖a k ω‖ ^ 2) = ∑ k ∈ S, (fun ω => ‖a k ω‖ ^ 2) by
    funext ω; simp only [Finset.sum_apply]]
  simpa only [eLpNorm_sq_norm] using h

/-- A square-summable sequence of marginal moment norms gives unconditional
summability in the Bochner space of continuous Sobolev paths. -/
theorem summable_freeModeLp [IsProbabilityMeasure μ] [Fact (1 ≤ p)]
    {T : ℝ} (hT : 0 ≤ T) (energy : ℤ × ℤ → ℝ) {a : ℤ × ℤ → Ω → ℂ}
    (hq : 1 ≤ q) (hpq : p ≤ q * 2) (ha : ∀ k, MemLp (a k) (q * 2) μ)
    (hs : Summable fun k => (eLpNorm (a k) (q * 2) μ).toReal ^ 2) :
    Summable fun k => freeModeLp T (energy k) k ((ha k).mono_exponent hpq) := by
  classical
  let v (k : ℤ × ℤ) := freeModeLp T (energy k) k ((ha k).mono_exponent hpq)
  change Summable v
  apply summable_iff_vanishing_norm.2
  intro ε hε
  obtain ⟨S, hS⟩ := summable_iff_vanishing_norm.1 hs (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨S, fun F hF => ?_⟩
  have htail := hS F hF
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at htail
  let f := fun ω => ∑ k ∈ F, freeMode T (energy k) k (a k ω)
  have hrep : ⇑(∑ k ∈ F, v k) =ᵐ[μ] f :=
    freeModeLp_sum_ae T energy (fun k => (ha k).mono_exponent hpq) F
  have hf : MemLp f (q * 2) μ :=
    memLp_finset_sum F fun k _ => memLp_freeMode T (energy k) k (ha k)
  have hpow := pow_le_pow_left' (eLpNorm_le_eLpNorm_of_exponent_le hpq hf.1) 2
  have hbound := hpow.trans (eLpNorm_sq_freeMode_sum_le hT energy (fun k => (ha k).1) hq F)
  have hne (k : ℤ × ℤ) : (eLpNorm (a k) (q * 2) μ) ^ 2 ≠ ∞ :=
    ENNReal.pow_ne_top (ha k).2.ne
  have hreal := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun k _ => hne k) hbound
  rw [ENNReal.toReal_sum (fun k _ => hne k)] at hreal
  simp only [ENNReal.toReal_pow] at hreal
  rw [Lp.norm_def, eLpNorm_congr_ae hrep]
  exact (sq_lt_sq₀ ENNReal.toReal_nonneg hε.le).mp (hreal.trans_lt htail)

/-- An almost-sure cutoff limit is also the Bochner limit of those cutoffs.
This identifies the same random path for each admissible exponent. -/
theorem tendsto_freeModeLp_of_ae [IsProbabilityMeasure μ] [Fact (1 ≤ p)]
    {T : ℝ} (hT : 0 ≤ T) (energy : ℤ × ℤ → ℝ) {a : ℤ × ℤ → Ω → ℂ}
    (hq : 1 ≤ q) (hpq : p ≤ q * 2) (ha : ∀ k, MemLp (a k) (q * 2) μ)
    (hs : Summable fun k => (eLpNorm (a k) (q * 2) μ).toReal ^ 2)
    (S : ℕ → Finset (ℤ × ℤ)) (hS : Tendsto S atTop atTop) {u : Ω → SobolevPath T}
    (hu : ∀ᵐ ω ∂μ, Tendsto (fun N => ∑ k ∈ S N, freeMode T (energy k) k (a k ω))
      atTop (𝓝 (u ω))) :
    ∃ hmem : MemLp u p μ, Tendsto
      (fun N => ∑ k ∈ S N, freeModeLp T (energy k) k ((ha k).mono_exponent hpq))
      atTop (𝓝 (hmem.toLp u)) := by
  let v k := freeModeLp T (energy k) k ((ha k).mono_exponent hpq)
  let vInf := ∑' k, v k
  let vN (n : ℕ) := ∑ k ∈ S n, v k
  have hlp : Tendsto vN atTop (𝓝 vInf) :=
    (summable_freeModeLp hT energy hq hpq ha hs).hasSum.comp hS
  have hrep : ∀ᵐ ω ∂μ, ∀ n, vN n ω = ∑ k ∈ S n, freeMode T (energy k) k (a k ω) :=
    ae_all_iff.mpr fun n => freeModeLp_sum_ae T energy (fun k => (ha k).mono_exponent hpq) (S n)
  have hprob : TendstoInMeasure μ (fun n ω => vN n ω) atTop u := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => Lp.aestronglyMeasurable (vN n))
    filter_upwards [hrep, hu] with ω hw hω
    simpa only [hw] using hω
  have heq : ⇑vInf =ᵐ[μ] u := tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_Lp hlp) hprob
  have hmem : MemLp u p μ := (Lp.memLp vInf).ae_eq heq
  refine ⟨hmem, ?_⟩
  rw [show hmem.toLp u = vInf from Lp.ext (hmem.coeFn_toLp.trans heq.symm)]
  exact hlp

end IP
