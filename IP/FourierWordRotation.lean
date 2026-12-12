import IP.FourierWord
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Restricting a Gaussian Fourier monomial to a real two-dimensional plane
preserves its total degree, including for conjugated factors. -/

namespace IP.FourierWord

private theorem linearFactors_expand (l : List (ℂ × ℂ)) :
    ∃ c : Fin (l.length+1) → ℂ, ∀ a b : ℂ,
      (l.map (fun u => a*u.1 + b*u.2)).prod =
        ∑ i, a^(l.length-i.val) * b^i.val * c i := by
  induction l with
  | nil => exact ⟨fun _ => 1, by simp⟩
  | cons u l ih =>
    obtain ⟨c, hc⟩ := ih
    let x : Fin (l.length+1+1) → ℂ := Fin.snoc (fun i => u.1 * c i) 0
    let y : Fin (l.length+1+1) → ℂ := Fin.cons 0 (fun i => u.2 * c i)
    refine ⟨fun i => x i + y i, fun a b => ?_⟩
    simp only [List.map_cons, List.prod_cons, List.length_cons, hc, mul_add,
      Finset.sum_add_distrib]
    rw [Fin.sum_univ_castSucc (f := fun i => a^(l.length+1-i.val) * b^i.val * x i),
      Fin.sum_univ_succ (f := fun i => a^(l.length+1-i.val) * b^i.val * y i)]
    simp only [x, y, Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero, Fin.cons_succ,
      Fin.coe_castSucc, Fin.val_succ, mul_zero, add_zero, zero_add, add_mul,
      Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [show l.length+1-i.val = (l.length-i.val)+1 by omega, pow_succ]
      ring
    · apply Finset.sum_congr rfl
      intro i _
      rw [show l.length+1-(i.val+1) = l.length-i.val by omega, pow_succ]
      ring

/-- Every real two-plane restriction of a word of length `m` has coefficients
in the homogeneous monomial basis of degree `m`. -/
theorem rotationPolynomial (w : FourierWord) (g h : FrequencyLabel → ℂ) (m : ℕ)
    (hm : w.positive.length + w.negative.length = m) :
    ∃ c : Fin (m+1) → ℂ, ∀ a b : ℝ,
      w.eval (a • g + b • h) = ∑ i, (a^(m-i.val) * b^i.val) • c i := by
  let l := w.positive.map (fun k => (g k, h k)) ++
    w.negative.map (fun k => (star (g k), star (h k)))
  have hl : l.length = m := by simpa [l] using hm
  obtain ⟨c, hc⟩ := linearFactors_expand l
  rw [← hl]
  refine ⟨c, fun a b => ?_⟩
  simpa [l, eval, List.prod_append, List.map_append, List.map_map, Function.comp_def,
    Complex.real_smul, star_add, star_mul', Complex.star_def] using hc a b

end IP.FourierWord
