import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm

/-!
# Finite Wick-pairing combinatorics

For fixed trees, the Gaussian calculation reduces to a finite sum over
permutations matching positive leaf positions with negative leaf positions.
This file records that finite object independently of the analytic Gaussian
moment theorem.
-/

namespace IP

open scoped BigOperators

abbrev FrequencyLabel := ℤ × ℤ

def CompatiblePairing (r : ℕ) (positive negative : Fin r → FrequencyLabel) :=
  {σ : Equiv.Perm (Fin r) // ∀ j, positive j = negative (σ j)}

noncomputable instance compatiblePairingFintype
    (r : ℕ) (positive negative : Fin r → FrequencyLabel) :
    Fintype (CompatiblePairing r positive negative) := by
  classical
  let s : Finset (Equiv.Perm (Fin r)) :=
    Finset.univ.filter (fun σ => ∀ j, positive j = negative (σ j))
  exact Fintype.subtype s (by intro σ; simp [s])

noncomputable def wickPairingCount (r : ℕ) (positive negative : Fin r → FrequencyLabel) : ℕ :=
  by
    classical
    exact Fintype.card (CompatiblePairing r positive negative)

end IP
