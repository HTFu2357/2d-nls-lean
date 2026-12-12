import IP.DyadicTail
import IP.FreePath
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Full-sequence almost-sure and Bochner limits from a comparable-cutoff
estimate at arbitrarily large moments, as in the proof of Theorem 1.4. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology
namespace IP

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω}

theorem dist_toLp_pow_eq_integral {q : ℕ} (hq : 0 < q) [Fact (1 ≤ (q:ℝ≥0∞))]
    {f g : Ω → E} (hf : MemLp f (q:ℝ≥0∞) μ) (hg : MemLp g (q:ℝ≥0∞) μ) :
    dist (hf.toLp f) (hg.toLp g)^q = ∫ ω, ‖f ω - g ω‖^q ∂μ := by
  have h₀ := integral_nonneg (μ := μ) (fun ω => pow_nonneg (norm_nonneg (f ω - g ω)) q)
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp,
    (hf.sub hg).eLpNorm_eq_integral_rpow_norm (by exact_mod_cast hq.ne') (by simp)]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast, Pi.sub_apply, one_div,
    ENNReal.toReal_ofReal (Real.rpow_nonneg h₀ _)]
  rw [← Real.rpow_mul_natCast h₀, inv_mul_cancel₀ hq', Real.rpow_one]

private theorem ae_tendsto_largeMoment {q : ℕ} (hq : 0 < q) [Fact (1 ≤ (q:ℝ≥0∞))]
    (f : ℕ → Ω → E) (hf : ∀ j, MemLp (f j) (q:ℝ≥0∞) μ) (U : Lp E (q:ℝ≥0∞) μ)
    {C δ : ℝ} (hδ : 1 < δ*(q:ℝ))
    (h : ∀ j : ℕ, 1 ≤ j → dist ((hf j).toLp _) U ≤ C*(j:ℝ)^(-δ)) :
    ∀ᵐ ω ∂μ, Tendsto (fun j => f j ω) atTop (𝓝 (U ω)) := by
  let e (j : ℕ) (ω : Ω) := ‖f j ω - U ω‖^q
  have hi (j : ℕ) : Integrable (e j) μ :=
    ((hf j).sub (Lp.memLp U)).integrable_norm_pow (p := q) (by simp [hq.ne'])
  have he (j : ℕ) : (∫ ω, e j ω ∂μ) = dist ((hf j).toLp _) U^q := by
    simpa [e] using (dist_toLp_pow_eq_integral hq (hf j) (Lp.memLp U)).symm
  have hs : Summable (fun j : ℕ => C^q * (j:ℝ)^(-(δ*(q:ℝ)))) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
  have hb (j : ℕ) (hj : 1 ≤ j) : (∫ ω, e j ω ∂μ) ≤ C^q*(j:ℝ)^(-(δ*(q:ℝ))) := by
    rw [he]
    apply (pow_le_pow_left₀ dist_nonneg (h j hj) q).trans_eq
    rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg j), neg_mul]
  have hs' : Summable fun j => ∫ ω, e j ω ∂μ := by
    apply (summable_nat_add_iff 1).mp
    exact Summable.of_nonneg_of_le (fun j => integral_nonneg (fun ω => pow_nonneg (norm_nonneg _) q))
      (fun j => hb (j+1) (by omega)) ((summable_nat_add_iff 1).mpr hs)
  filter_upwards [ae_summable_energy hi (fun j ω => pow_nonneg (norm_nonneg _) _) hs'] with ω hω
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hnorm : Tendsto (fun j => ‖f j ω-U ω‖^q) atTop (𝓝 0) := hω.tendsto_atTop_zero
  have ht := hnorm.rpow_const (Or.inr (inv_pos.mpr (Nat.cast_pos.mpr hq)).le)
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simpa only [← Real.rpow_natCast_mul (norm_nonneg _), mul_inv_cancel₀ hq', Real.rpow_one,
    Real.zero_rpow (inv_ne_zero hq')] using ht

variable [CompleteSpace E] [IsProbabilityMeasure μ]

/-- Arbitrarily high moments of comparable-cutoff differences with a
common power gain give a single limit along all positive integers. -/
theorem full_limit_of_block_moments (f : ℕ → Ω → E) {δ : ℝ} (hδ : 0 < δ)
    (hmem : ∀ n (p : ℝ≥0∞), p ≠ ∞ → MemLp (f n) p μ)
    (hblock : ∀ R : ℝ, ∃ q : ℕ, R < q ∧ 0 < q ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ n m : ℕ, 1 ≤ n → n ≤ m → m ≤ 2*n →
        (eLpNorm (f m - f n) (q:ℝ≥0∞) μ).toReal ≤ C*(n:ℝ)^(-δ)) :
    ∃ U : Ω → E, (∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 (U ω))) ∧
      ∀ p : ℝ≥0∞, ∀ hp : 1 ≤ p, p ≠ ∞ →
        letI : Fact (1 ≤ p) := ⟨hp⟩
        ∃ (hm : ∀ n, MemLp (f n) p μ) (hU : MemLp U p μ),
          Tendsto (fun n => (hm n).toLp _) atTop (𝓝 (hU.toLp _)) := by
  have for_p (p : ℝ≥0∞) (hp : 1 ≤ p) (hfin : p ≠ ∞) :
      letI : Fact (1 ≤ p) := ⟨hp⟩
      ∃ V : Ω → E, (∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 (V ω))) ∧
        ∃ hV : MemLp V p μ, Tendsto (fun n => (hmem n p hfin).toLp _) atTop (𝓝 (hV.toLp _)) := by
    letI : Fact (1 ≤ p) := ⟨hp⟩
    obtain ⟨q,hqR,hq,C,hC,hh⟩ := hblock (max p.toReal δ⁻¹)
    have hpq : p ≤ (q:ℝ≥0∞) := (ENNReal.toReal_le_toReal hfin (by simp)).mp
      (by simpa using (le_max_left p.toReal δ⁻¹).trans hqR.le)
    have hδq : 1 < δ*(q:ℝ) := by
      have h := (le_max_right p.toReal δ⁻¹).trans_lt hqR
      simpa [hδ.ne'] using mul_lt_mul_of_pos_left h hδ
    letI : Fact (1 ≤ (q:ℝ≥0∞)) := ⟨by exact_mod_cast hq⟩
    let hqmem := fun n => hmem n (q:ℝ≥0∞) (by simp)
    let L (n : ℕ) := (hqmem n).toLp (f n)
    have hb (n m : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) (hm : m ≤ 2*n) :
        dist (L n) (L m) ≤ C*(n:ℝ)^(-δ) := by
      rw [dist_comm]
      simpa only [L, dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp] using hh n m hn hnm hm
    obtain ⟨U,hU,hr⟩ := tendsto_of_dyadic_block L hC hδ hb
    have hae := ae_tendsto_largeMoment hq f hqmem U hδq hr
    have hmU := (Lp.memLp U).mono_exponent hpq
    refine ⟨U,hae,hmU,?_⟩
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f _ U hmU).mpr
    have hz := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hqmem U (Lp.memLp U)).mp
      (by simpa [L] using hU)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun _ => zero_le _)
      (fun n => eLpNorm_le_eLpNorm_of_exponent_le hpq ((hqmem n).sub (Lp.memLp U)).1)
  obtain ⟨U,hae,_⟩ := for_p 2 (by norm_num) (by simp)
  refine ⟨U,hae,fun p hp hfin => ?_⟩
  letI : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨V,hV,hmV,ht⟩ := for_p p hp hfin
  have he : V =ᵐ[μ] U := by
    filter_upwards [hV,hae] with ω hv hu
    exact tendsto_nhds_unique hv hu
  have hmU := hmV.ae_eq he
  refine ⟨fun n => hmem n p hfin,hmU,?_⟩
  rwa [← MemLp.toLp_congr hmV hmU he]

end IP
