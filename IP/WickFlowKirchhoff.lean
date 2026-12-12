import IP.WickFlowStructure
import IP.GraphTail

/-! # Oriented Kirchhoff law for a complete Wick matching -/

noncomputable section
open scoped Classical
namespace IP.WickFlow.Shapes

/-- On a bipartite trivalent Wick graph all three signed incidences at a
vertex have the same sign. Thus the local tree equations agree with the
oriented multigraph conservation law in the weighted tail estimate. -/
theorem isConserved_iff (S : Shapes) (σ : Pairing S.left S.right) (k : S.Edge → Frequency) :
    ScaleGraph.IsConserved (S.tail σ) (S.head σ) k ↔ S.Conserved σ k := by
  unfold ScaleGraph.IsConserved Conserved tail head
  apply forall_congr'
  intro v
  rw [S.sum_endpoint σ true, S.sum_endpoint σ false]
  cases h : S.black v <;> simp [h, eq_comm]

theorem flow_isConserved (S : Shapes) (σ : Pairing S.left S.right) (a : S.Data → Frequency) :
    ScaleGraph.IsConserved (S.tail σ) (S.head σ) (S.flow σ a) :=
  (S.isConserved_iff σ _).2 (S.flow_conserved σ a)

end IP.WickFlow.Shapes
