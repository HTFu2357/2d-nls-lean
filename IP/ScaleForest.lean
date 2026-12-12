import IP.ScaleForestRank
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-! The fixed-scale conserved-flow count of Appendix `app:flow-count`. -/

namespace IP.ScaleGraph

/-- Number of planar lattice points in a disk of dyadic radius. -/
theorem card_le_of_dyadic_disk (n : ℕ) (A : Finset (ℤ × ℤ))
    (hA : ∀ k ∈ A, k.1^2 + k.2^2 ≤ (2^(n+1) : ℤ)^2) :
    A.card ≤ 25 * 2^(2*n) := by
  let R : ℕ := 2^(n+1)
  let axis := Finset.Icc (-(R : ℤ)) (R : ℤ)
  have haxis : axis.card = 2*R+1 := by
    dsimp only [axis]
    rw [Int.card_Icc]
    omega
  have hsub : A ⊆ axis ×ˢ axis := by
    intro k hk
    have hR : k.1^2 + k.2^2 ≤ (R : ℤ)^2 := by
      simpa only [R, Nat.cast_pow, Nat.cast_ofNat] using hA k hk
    have h₁ := abs_le_of_sq_le_sq' (show k.1^2 ≤ (R : ℤ)^2 by linarith [sq_nonneg k.2])
      (Int.natCast_nonneg R)
    have h₂ := abs_le_of_sq_le_sq' (show k.2^2 ≤ (R : ℤ)^2 by linarith [sq_nonneg k.1])
      (Int.natCast_nonneg R)
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr h₁, Finset.mem_Icc.mpr h₂⟩
  calc
    _ ≤ (axis ×ˢ axis).card := Finset.card_le_card hsub
    _ = (2*R+1)^2 := by rw [Finset.card_product, haxis, pow_two]
    _ ≤ (5 * 2^n)^2 := by
      apply Nat.pow_le_pow_left
      dsimp [R]
      rw [pow_succ]
      have := Nat.two_pow_pos n
      omega
    _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm n 2]; norm_num

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem incidence_sum_zero (tail head : E → V) (x : E → ℤ × ℤ)
    (hx : ∀ v, (∑ e, if tail e = v then x e else 0) = ∑ e, if head e = v then x e else 0)
    (p : (ℤ × ℤ) →+ ℚ) : ∑ e, p (x e) • incidenceCol tail head e = 0 := by
  funext v
  have hv := congrArg p (hx v)
  simp only [map_sum, apply_ite p, map_zero] at hv
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, incidenceCol, mul_sub, mul_ite,
    mul_one, mul_zero, Finset.sum_sub_distrib, Pi.zero_apply, sub_eq_zero] using hv

omit [Fintype V] in
private theorem forest_determines_labels (tail head : E → V) (T : Finset E)
    (hi : LinearIndepOn ℚ (incidenceCol tail head) (T : Set E))
    (x y : E → ℤ × ℤ)
    (hx : ∀ v, (∑ e, if tail e = v then x e else 0) = ∑ e, if head e = v then x e else 0)
    (hy : ∀ v, (∑ e, if tail e = v then y e else 0) = ∑ e, if head e = v then y e else 0)
    (hxy : ∀ e ∉ T, x e = y e) : x = y := by
  classical
  have hcoord (p : (ℤ × ℤ) →+ ℚ) (e : T) : p (x e) = p (y e) := by
    let c (a : E) := p (x a) - p (y a)
    have hs : ∑ a, c a • incidenceCol tail head a = 0 := by
      simp only [c, sub_smul, Finset.sum_sub_distrib, incidence_sum_zero tail head x hx p,
        incidence_sum_zero tail head y hy p, sub_zero]
    have hrestrict : (∑ a : T, c a • incidenceCol tail head a) = 0 := by
      rw [Finset.sum_coe_sort T (fun a => c a • incidenceCol tail head a)]
      refine Eq.trans (Finset.sum_subset T.subset_univ ?_) hs
      intro a _ ha
      simp [c, hxy a ha]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hi (fun a => c a) hrestrict e)
  funext e
  by_cases he : e ∈ T
  · apply Prod.ext
    · have h := hcoord ((Int.castAddHom ℚ).comp (AddMonoidHom.fst ℤ ℤ)) ⟨e, he⟩
      change ((x e).1 : ℚ) = ((y e).1 : ℚ) at h
      exact_mod_cast h
    · have h := hcoord ((Int.castAddHom ℚ).comp (AddMonoidHom.snd ℤ ℤ)) ⟨e, he⟩
      change ((x e).2 : ℚ) = ((y e).2 : ℚ) at h
      exact_mod_cast h
  exact hxy e he

omit [Fintype E] in
/-- Summing the number of active chords over levels counts their total scale. -/
private theorem sum_levels (C : Finset E) (n : E → ℕ) (J : ℕ) (hJ : ∀ e, n e ≤ J) :
    (∑ e ∈ C, n e) = ∑ j ∈ Finset.range J, (superlevel C n (j+1)).card := by
  classical
  have hscale (e : E) : n e = ∑ j ∈ Finset.range J, if j+1 ≤ n e then 1 else 0 := by
    rw [← Finset.sum_filter]
    have heq : (Finset.range J).filter (fun j => j+1 ≤ n e) = Finset.range (n e) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      have := hJ e
      omega
    simp [heq]
  calc
    (∑ e ∈ C, n e) = ∑ e ∈ C, ∑ j ∈ Finset.range J, if j+1 ≤ n e then 1 else 0 :=
      Finset.sum_congr rfl (fun e _ => hscale e)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      exact (Finset.card_filter _ _).symm

/-- A dyadic assignment costs two lattice dimensions for each independent
cycle at every occupied level. The edge identifiers may have equal endpoints. -/
theorem card_flow_family_le_dyadic (tail head : E → V) (F : Finset (E → ℤ × ℤ))
    (n : E → ℕ) (J : ℕ) (hJ : ∀ e, n e ≤ J)
    (hcons : ∀ k ∈ F, ∀ v, (∑ e, if tail e = v then k e else 0) =
      ∑ e, if head e = v then k e else 0)
    (hdisk : ∀ k ∈ F, ∀ e, (k e).1^2 + (k e).2^2 ≤ (2^(n e+1) : ℤ)^2) :
    F.card ≤ 25 ^ Fintype.card E *
      2 ^ (2 * ∑ j ∈ Finset.range J, cycleRank tail head (superlevel Finset.univ n (j+1))) := by
  classical
  obtain ⟨T, _, hi, hcount⟩ := exists_scale_forest tail head Finset.univ n
  let C := Finset.univ \ T
  let A (e : E) := F.image (fun k => k e)
  let proj (k : F) (e : C) : A e := ⟨k.val e, Finset.mem_image_of_mem _ k.property⟩
  have hinj : Function.Injective proj := by
    intro x y hxy
    apply Subtype.ext
    apply forest_determines_labels tail head T hi x.val y.val (hcons _ x.property) (hcons _ y.property)
    intro e he
    exact congrArg Subtype.val (congrFun hxy ⟨e, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, he⟩⟩)
  have hc : F.card ≤ ∏ e ∈ C, (A e).card := by
    rw [← Finset.prod_coe_sort C (fun e => (A e).card)]
    simpa only [Fintype.card_coe, Fintype.card_pi] using
      (Fintype.card_le_of_injective proj hinj)
  have hA (e : E) : (A e).card ≤ 25 * 2^(2*n e) := by
    apply card_le_of_dyadic_disk
    rintro k hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    exact hdisk x hx e
  have hcj (j : ℕ) : (superlevel C n j).card =
      cycleRank tail head (superlevel Finset.univ n j) := by
    rw [← hcount j]
    congr 1
    ext e
    simp [C, superlevel, and_left_comm, and_comm]
    tauto
  calc
    F.card ≤ ∏ e ∈ C, (25 * 2^(2*n e)) :=
      hc.trans (Finset.prod_le_prod' fun e _ => hA e)
    _ = 25 ^ C.card * 2 ^ (2 * ∑ e ∈ C, n e) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.mul_sum, Finset.prod_pow_eq_pow_sum]
    _ ≤ 25 ^ Fintype.card E * 2 ^ (2 * ∑ e ∈ C, n e) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Finset.card_le_univ C))
    _ = _ := by simp_rw [sum_levels C n J hJ, hcj]

end IP.ScaleGraph
