import IP.ScaleForestGreedy
import IP.ScaleComponents
import Mathlib.Data.Matrix.Rank

/-! Incidence rank and the cycle count for labelled multigraphs. -/

namespace IP.ScaleGraph

variable {E V : Type*} [Fintype V] [DecidableEq V]

/-- The signed incidence column for one oriented edge. -/
def incidenceCol (tail head : E → V) (e : E) (v : V) : ℚ :=
  (if tail e = v then 1 else 0) - (if head e = v then 1 else 0)

private def incMatrix (tail head : E → V) (S : Finset E) : Matrix V S ℚ :=
  fun v e => incidenceCol tail head e v

private theorem transpose_apply (tail head : E → V) (S : Finset E) (x : V → ℚ) (e : S) :
    (incMatrix tail head S).transpose.mulVecLin x e = x (tail e) - x (head e) := by
  classical
  change (∑ v, incidenceCol tail head e v * x v) = _
  simp [incidenceCol, sub_mul, Finset.sum_sub_distrib, ite_mul]

private theorem rank_add_components (tail head : E → V) (S : Finset E) :
    (incMatrix tail head S).rank + Nat.card (Quotient (componentSetoid tail head S)) =
      Fintype.card V := by
  classical
  let Q := Quotient (componentSetoid tail head S)
  letI : Fintype Q := Fintype.ofFinite _
  let L := (incMatrix tail head S).transpose.mulVecLin
  let lift : (Q → ℚ) →ₗ[ℚ] LinearMap.ker L :=
    { toFun := fun f => ⟨fun v => f (componentMap tail head S v), by
        apply LinearMap.mem_ker.mpr
        funext e
        change (incMatrix tail head S).transpose.mulVecLin _ e = 0
        rw [transpose_apply, componentMap_edge tail head e.property, sub_self]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective lift := by
    intro f g h
    funext q
    induction q using Quotient.inductionOn with
    | _ v => exact congrFun (congrArg Subtype.val h) v
  have hsurj : Function.Surjective lift := by
    intro x
    have hx (e : S) : x.val (tail e) = x.val (head e) := by
      apply sub_eq_zero.mp
      rw [← transpose_apply tail head S]
      exact congrFun (LinearMap.mem_ker.mp x.property) e
    refine ⟨Quotient.lift x.val ?_, ?_⟩
    · intro v w hvw
      change Relation.EqvGen _ v w at hvw
      induction hvw with
      | rel a b hab => obtain ⟨e, he, rfl, rfl⟩ := hab; exact hx ⟨e, he⟩
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    · rfl
  have hdim := (LinearEquiv.ofBijective lift ⟨hinj, hsurj⟩).finrank_eq
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  have hr := L.finrank_range_add_finrank_ker
  change (incMatrix tail head S).transpose.rank + Module.finrank ℚ (LinearMap.ker L) = _ at hr
  rw [Matrix.rank_transpose, ← hdim, Module.finrank_fintype_fun_eq_card] at hr
  simpa only [Nat.card_eq_fintype_card] using hr

private theorem incidence_rank_add_components (tail head : E → V) (S : Finset E) :
    Module.finrank ℚ (Submodule.span ℚ (incidenceCol tail head '' (S : Set E))) +
      Nat.card (Quotient (componentSetoid tail head S)) = Fintype.card V := by
  have h := rank_add_components tail head S
  rw [Matrix.rank_eq_finrank_span_cols] at h
  have himg : Set.range (incMatrix tail head S).col = incidenceCol tail head '' (S : Set E) := by
    ext x
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨e, e.property, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨⟨e, he⟩, rfl⟩
  rwa [himg] at h

/-- A spanning forest adapted to all scales. At each level its omitted
edges are counted by the cycle rank, with isolated vertices included. -/
theorem exists_scale_forest [DecidableEq E] (tail head : E → V) (S : Finset E) (n : E → ℕ) :
    ∃ T ⊆ S, LinearIndepOn ℚ (incidenceCol tail head) (T : Set E) ∧ ∀ j,
      ((superlevel S n j) \ (superlevel T n j)).card =
        cycleRank tail head (superlevel S n j) := by
  classical
  obtain ⟨T, hT, hind, hcard⟩ := exists_scale_basis (incidenceCol tail head) n S
  refine ⟨T, hT, hind, fun j => ?_⟩
  have hsub : superlevel T n j ⊆ superlevel S n j := by
    intro e he
    obtain ⟨heT, hje⟩ := mem_superlevel.1 he
    exact mem_superlevel.2 ⟨hT heT, hje⟩
  rw [Finset.card_sdiff hsub, cycleRank]
  have hr := incidence_rank_add_components tail head (superlevel S n j)
  rw [← hcard j] at hr
  omega

/-- Adding edges can only increase cycle rank. -/
theorem cycleRank_mono (tail head : E → V) {S U : Finset E} (hSU : S ⊆ U) :
    cycleRank tail head S ≤ cycleRank tail head U := by
  classical
  let n (e : E) := if e ∈ S then 1 else 0
  obtain ⟨T, _, _, hcount⟩ := exists_scale_forest tail head U n
  have h₁ : superlevel U n 1 = S := by
    ext e
    by_cases he : e ∈ S
    · simp [superlevel, n, he, hSU he]
    · simp [superlevel, n, he]
  have h₀ (A : Finset E) : superlevel A n 0 = A := by simp [superlevel]
  have hc₁ := hcount 1
  have hc₀ := hcount 0
  rw [h₁] at hc₁
  simp only [h₀] at hc₀
  rw [← hc₁, ← hc₀]
  apply Finset.card_le_card
  intro e he
  obtain ⟨heS, heT⟩ := Finset.mem_sdiff.mp he
  refine Finset.mem_sdiff.mpr ⟨hSU heS, fun h => heT (mem_superlevel.2 ⟨h, ?_⟩)⟩
  simp [n, heS]

end IP.ScaleGraph
