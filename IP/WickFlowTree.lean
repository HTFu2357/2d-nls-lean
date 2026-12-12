import IP.WickInternalTree
import IP.WickFlowStructure
import IP.GraphTail

/-! Deleting the Wick data edges leaves the two internal trees glued at their roots. -/

namespace IP.WickFlow.Shapes

open Finset ScaleGraph Classical

variable (S : Shapes) (σ : Pairing S.left S.right)

@[simp] theorem output_not_data : S.output ∉ S.dataEdges := by simp [dataEdges, output, data]
@[simp] theorem internal_not_data (i : S.Internal) : S.internal i ∉ S.dataEdges := by
  simp [dataEdges, internal, data]

theorem dataEdges_card : S.dataEdges.card = Fintype.card S.Data := by
  have hinj : Function.Injective S.data := fun _ _ h => Sum.inr.inj (Sum.inr.inj h)
  exact (card_image_of_injective univ hinj).trans card_univ

/-- Every vertex is connected to the shared root edge using only internal and root edges. -/
theorem connected_of_contains_tree {U : Finset S.Edge} (hU : S.dataEdgesᶜ ⊆ U) :
    ∀ v w, componentMap (S.tail σ) (S.head σ) U v = componentMap (S.tail σ) (S.head σ) U w := by
  let q := componentMap (S.tail σ) (S.head σ) U
  let g (e : S.Edge) := q (S.tail σ e)
  have eqPort (v : S.Vertex) (p : Option Bool) (h : S.incident σ v p ∈ U) :
      g (S.incident σ v p) = q v := by
    obtain ht | hh := (S.incident_iff σ v _).2 ⟨p, rfl⟩
    · exact congrArg q ht
    · exact (componentMap_edge (S.tail σ) (S.head σ) h).trans (congrArg q hh)
  have hL (v : S.left.Vertex) : S.parentLeft v ∈ U := by
    apply hU
    rcases v with u | i
    · cases u; exact mem_compl.mpr S.output_not_data
    · exact mem_compl.mpr (S.internal_not_data _)
  have hR (v : S.right.Vertex) : S.parentRight v ∈ U := by
    apply hU
    rcases v with u | i
    · cases u; exact mem_compl.mpr S.output_not_data
    · exact mem_compl.mpr (S.internal_not_data _)
  have hall (v : S.Vertex) : q v = g S.output := by
    rcases v with v | v
    · refine (eqPort (.inl v) none (hL v)).symm.trans ?_
      exact S.left.internal_values_constant _ (S.leafLeft σ) g (· ∈ U) hL
        (fun v b hb => (eqPort (.inl v) (some b) hb).trans (eqPort (.inl v) none (hL v)).symm) v
    · refine (eqPort (.inr v) none (hR v)).symm.trans ?_
      exact S.right.internal_values_constant _ (S.leafRight σ) g (· ∈ U) hR
        (fun v b hb => (eqPort (.inr v) (some b) hb).trans (eqPort (.inr v) none (hR v)).symm) v
  exact fun v w => (hall v).trans (hall w).symm

theorem data_complement_rank : cycleRank (S.tail σ) (S.head σ) S.dataEdgesᶜ = 0 := by
  have hc := component_card_of_connected (S.tail σ) (S.head σ) (S.tail σ S.output)
    (S.connected_of_contains_tree σ (U := S.dataEdgesᶜ) (fun _ h => h))
  rw [cycleRank, hc, card_compl, S.dataEdges_card]
  change Fintype.card (Unit ⊕ (S.Internal ⊕ S.Data)) - Fintype.card S.Data + 1 -
    Fintype.card ((Unit ⊕ (S.a.Vertex ⊕ S.b.Vertex)) ⊕ (Unit ⊕ (S.c.Vertex ⊕ S.d.Vertex))) = 0
  simp only [Internal, Fintype.card_sum, Fintype.card_unique]
  omega

theorem two_data (σ : Pairing S.left S.right) : 2 ≤ S.dataEdges.card := by
  rw [S.dataEdges_card]
  have hc := Fintype.card_congr (occurrenceEquiv S.left S.right)
  have hm := Fintype.card_congr σ
  change 2 ≤ Fintype.card (End S.left S.right true)
  simp only [Leaf, Fintype.card_sum, BinaryTree.card_leaf] at hc
  have two (a b : BinaryTree) : 2 ≤ (BinaryTree.node a b).leafCount := by
    rw [BinaryTree.leafCount_node, a.leafCount_eq_internalCount_add_one, b.leafCount_eq_internalCount_add_one]
    omega
  have hl : 2 ≤ S.left.leafCount := two _ _
  have hr : 2 ≤ S.right.leafCount := two _ _
  omega

theorem momentGraph : MomentGraph (S.tail σ) (S.head σ) S.black S.dataEdges where
  toIsCubicBipartite := S.cubicBipartite σ
  connected := S.connected_of_contains_tree σ (subset_univ _)
  two_data := S.two_data σ
  forest _ hU := Nat.eq_zero_of_le_zero ((cycleRank_mono (S.tail σ) (S.head σ) hU).trans_eq
    (S.data_complement_rank σ))

/-- The weighted frequency sum of Lemma `l:graph-tail`, for the graph of an
actual complete Wick pairing, uniformly over the data-frequency cutoff. -/
theorem weighted_graph_tail {α s : ℝ} (hα : 0 ≤ α) (hα' : α < 1) (hs : s < -α) :
    Summable (fun k : {k // IsConserved (S.tail σ) (S.head σ) k} =>
      graphWeight (S.tail σ) (S.head σ) S.dataEdges S.output (gamma α) s k.val) ∧
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      (∑' k : {k // IsConserved (S.tail σ) (S.head σ) k ∧
        ∃ e ∈ S.dataEdges, (N:ℝ)^2 < frequencySq (k e)},
        graphWeight (S.tail σ) (S.head σ) S.dataEdges S.output (gamma α) s k.val) ≤
        C * (N:ℝ)^(-(3*tailExponent α/4)) :=
  ScaleGraph.weighted_graph_tail (S.momentGraph σ) S.output hα hα' hs

end IP.WickFlow.Shapes
