import IP.WickShapeMoment
import IP.WickFlowTree
import IP.WickFlowKirchhoff

/-! Step 1 of Theorem 1.4 in `IP.tex` for every positive order: a fixed-time
mean-square cutoff tail in the full Sobolev space, uniformly on [-T,T]. -/

noncomputable section
open MeasureTheory
open scoped BigOperators Classical
namespace IP
open WickFlow ScaleGraph

theorem allOrder_fixedTime_meanSquare {α s T : ℝ} (hα : 0 ≤ α) (hα' : α < 1)
    (hs : s < -α) {n : ℕ} (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N M : ℕ, 1 ≤ N → N ≤ M → ∀ t : Set.Icc (-T) T,
      (∫ g, ‖cutoffSobolevPath α s T g M n t - cutoffSobolevPath α s T g N n t‖^2
        ∂fourierProductLaw circularGaussian) ≤ C*(N:ℝ)^(-(3*tailExponent α/4)) := by
  let C := ∑ q ∈ shapePairs n, shapeConstant α T q
  refine ⟨max 0 C, le_max_left .., ?_⟩
  intro N M hN hNM t
  let R := (N:ℝ)^(-(3*tailExponent α/4))
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 0 C) (Real.rpow_nonneg (by positivity) _))
  change _ ≤ (∑ q ∈ shapePairs n, shapeConstant α T q)*R
  rw [Finset.sum_mul]
  apply fixed_time_bound_of_slices α s T hNM t
  rintro ⟨l,r⟩ hq
  obtain ⟨hl,hr⟩ := Finset.mem_product.mp hq
  have hl' := (BinaryTree.mem_shapes_iff ..).mp hl
  have hr' := (BinaryTree.mem_shapes_iff ..).mp hr
  cases l with
  | leaf => simp [BinaryTree.internalCount] at hl'; omega
  | node a b =>
    cases r with
    | leaf => simp [BinaryTree.internalCount] at hr'; omega
    | node c d =>
      let S : Shapes := ⟨a,b,c,d⟩
      apply sum_slice_le_of_flow S hα hα' hs (abs_le.mpr t.property) hN
      intro σ
      exact ⟨S.tail σ, S.head σ, S.black, S.momentGraph σ, S.incident_iff σ, S.flow_isConserved σ⟩

end IP
