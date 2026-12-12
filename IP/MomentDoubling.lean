import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Doubling a moment using rotations of two independent samples

If one of finitely many measure-preserving pairs controls the original
value by both members of the pair, independence bounds the doubled moment
by the square of the original moment. The choice of pair may depend on
both samples, including in a Banach-valued polynomial application.
-/

noncomputable section
open MeasureTheory
namespace IP

theorem integral_norm_pow_double_of_min {Ω E ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [SeminormedAddCommGroup E] [Fintype ι]
    (f : Ω → E) (q : ℕ)
    (hf : Integrable (fun x => ‖f x‖^q) μ)
    (hf₂ : Integrable (fun x => ‖f x‖^(q*2)) μ)
    (R : ι → Ω × Ω → Ω × Ω) (hR : ∀ i, MeasurePreserving (R i) (μ.prod μ) (μ.prod μ))
    {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x : Ω × Ω, ∃ i, ‖f x.1‖ ≤ K * min ‖f (R i x).1‖ ‖f (R i x).2‖) :
    (∫ x, ‖f x‖^(q*2) ∂μ) ≤ (Fintype.card ι : ℝ) * K^(q*2) * (∫ x, ‖f x‖^q ∂μ)^2 := by
  classical
  have hn (x : Ω) : 0 ≤ ‖f x‖ := norm_nonneg _
  let P := fun x : Ω × Ω => ‖f x.1‖^q * ‖f x.2‖^q
  have hP : Integrable P (μ.prod μ) := hf.mul_prod hf
  have hfst : Integrable (fun x : Ω × Ω => ‖f x.1‖^(q*2)) (μ.prod μ) := by
    simpa only [mul_one] using hf₂.mul_prod (integrable_const (μ := μ) (1 : ℝ))
  have hi (i : ι) : Integrable (fun x => P (R i x)) (μ.prod μ) :=
    ((hR i).integrable_comp hP.aestronglyMeasurable).mpr hP
  have he (i : ι) : (∫ x, P (R i x) ∂μ.prod μ) = (∫ x, ‖f x‖^q ∂μ)^2 := by
    have hm := integral_map (hR i).aemeasurable ((hR i).map_eq.symm ▸ hP.aestronglyMeasurable)
    rw [(hR i).map_eq] at hm
    refine hm.symm.trans ?_
    exact (integral_prod_mul (μ := μ) (ν := μ) (fun x : Ω => ‖f x‖^q)
      (fun x : Ω => ‖f x‖^q)).trans (sq _).symm
  have hpoint (x : Ω × Ω) : ‖f x.1‖^(q*2) ≤ K^(q*2) * ∑ i, P (R i x) := by
    obtain ⟨i,hi⟩ := h x
    have h₁ := pow_le_pow_left₀ (hn x.1)
      (hi.trans (mul_le_mul_of_nonneg_left (min_le_left ..) hK)) q
    have h₂ := pow_le_pow_left₀ (hn x.1)
      (hi.trans (mul_le_mul_of_nonneg_left (min_le_right ..) hK)) q
    calc
      _ = ‖f x.1‖^q * ‖f x.1‖^q := by rw [pow_mul, sq]
      _ ≤ _ := mul_le_mul h₁ h₂ (pow_nonneg (hn _) _) ((pow_nonneg (hn _) _).trans h₁)
      _ = K^(q*2) * P (R i x) := by simp only [P, mul_pow, pow_mul, sq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (f := fun j => P (R j x)) (fun j _ => mul_nonneg (pow_nonneg (hn _) _) (pow_nonneg (hn _) _))
        (Finset.mem_univ i)) (pow_nonneg hK _)
  calc
    _ = ∫ x : Ω × Ω, ‖f x.1‖^(q*2) ∂μ.prod μ := by
      simpa [Measure.real] using
        (integral_fun_fst (μ := μ) (ν := μ) (fun x => ‖f x‖^(q*2))).symm
    _ ≤ ∫ x, K^(q*2) * ∑ i, P (R i x) ∂μ.prod μ := integral_mono hfst
      ((integrable_finset_sum _ fun i _ => hi i).const_mul _) hpoint
    _ = _ := by
      rw [integral_const_mul, integral_finset_sum _ (fun i _ => hi i)]
      simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end IP
