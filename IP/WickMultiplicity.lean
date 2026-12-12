import IP.WickPairing
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting permutations matching repeated frequency labels

A compatible Wick pairing consists of one bijection between the two position
fibers at each frequency. The multiplicity is the product of factorials if
the fiber sizes agree, and vanishes as soon as one size differs.
-/

noncomputable section

namespace IP

private def pairingFibers {ι K : Type*} (a b : ι → K) :
    {e : Equiv.Perm ι // ∀ i, a i = b (e i)} ≃
      (∀ k, {i // a i = k} ≃ {i // b i = k}) where
  toFun e k :=
    { toFun := fun i => ⟨e.1 i, (e.property i.val).symm.trans i.property⟩
      invFun := fun j => ⟨e.1.symm j, (e.property (e.1.symm j.val)).trans (by simpa using j.property)⟩
      left_inv := fun i => Subtype.ext (e.1.symm_apply_apply i.val)
      right_inv := fun j => Subtype.ext (e.1.apply_symm_apply j.val) }
  invFun f := ⟨Equiv.ofFiberEquiv f, fun i => (Equiv.ofFiberEquiv_map f i).symm⟩
  left_inv _ := Subtype.ext (Equiv.ext fun _ => rfl)
  right_inv f := by
    funext k
    apply Equiv.ext
    rintro ⟨i, rfl⟩
    rfl

private theorem card_equiv_if (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    Fintype.card (A ≃ B) = if Fintype.card A = Fintype.card B then (Fintype.card A).factorial else 0 := by
  split_ifs with h
  · exact Fintype.card_equiv (Fintype.equivOfCardEq h)
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun e => h (Fintype.card_congr e)⟩

/-- Explicit factorial product for the count in `IP.WickPairing`. Any finite
set containing both lists of frequency labels gives the same formula. -/
theorem wickPairingCount_eq_prod_factorial (r : ℕ) (a b : Fin r → FrequencyLabel)
    (S : Finset FrequencyLabel) (ha : ∀ i, a i ∈ S) (hb : ∀ i, b i ∈ S) :
    wickPairingCount r a b = ∏ k ∈ S,
      let m := (Finset.univ.filter fun i => a i = k).card
      let n := (Finset.univ.filter fun i => b i = k).card
      if m = n then m.factorial else 0 := by
  classical
  let A (i : Fin r) : S := ⟨a i, ha i⟩
  let B (i : Fin r) : S := ⟨b i, hb i⟩
  let e : CompatiblePairing r a b ≃ {e : Equiv.Perm (Fin r) // ∀ i, A i = B (e i)} :=
    Equiv.subtypeEquivRight fun e => forall_congr' fun i => by simp only [A, B, Subtype.mk.injEq]
  rw [wickPairingCount, Fintype.card_congr (e.trans (pairingFibers A B)), Fintype.card_pi]
  rw [← Finset.prod_attach S]
  apply Finset.prod_congr rfl
  rintro ⟨k, hk⟩ _
  simp only [card_equiv_if, Fintype.card_subtype, A, B, Subtype.mk.injEq]

end IP
