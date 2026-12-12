import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Relation

namespace IP.ScaleGraph

variable {E V : Type*}

/-- Connected components after retaining the labelled edges in `S`, including isolated vertices. -/
def componentSetoid (tail head : E → V) (S : Finset E) : Setoid V :=
  Relation.EqvGen.setoid (fun v w => ∃ e ∈ S, tail e = v ∧ head e = w)

def componentMap (tail head : E → V) (S : Finset E) : V → Quotient (componentSetoid tail head S) :=
  Quotient.mk _

theorem componentMap_edge (tail head : E → V) {S : Finset E} {e : E} (he : e ∈ S) :
    componentMap tail head S (tail e) = componentMap tail head S (head e) :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨e, he, rfl, rfl⟩)

/-- Cycle rank computed using all vertices, also when `S` has isolated vertices. -/
noncomputable def cycleRank [Fintype V] (tail head : E → V) (S : Finset E) : ℕ :=
  S.card + Nat.card (Quotient (componentSetoid tail head S)) - Fintype.card V

/-- A property invariant at endpoints is invariant throughout each component. -/
theorem iff_of_componentMap_eq (tail head : E → V) {S : Finset E} {P : V → Prop}
    (hP : ∀ e ∈ S, P (tail e) ↔ P (head e)) {v w : V}
    (h : componentMap tail head S v = componentMap tail head S w) : P v ↔ P w := by
  have hr : Relation.EqvGen (fun v w => ∃ e ∈ S, tail e = v ∧ head e = w) v w :=
    Quotient.exact h
  clear h
  induction hr with
  | rel x y he => obtain ⟨e, he, rfl, rfl⟩ := he; exact hP e he
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end IP.ScaleGraph
