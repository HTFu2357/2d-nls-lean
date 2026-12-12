import IP.DecoratedExpansion
import IP.GraphDyadicWeight

/-! Each tree kernel gives one inverse maximum incident bracket per
vertex in the complete Wick moment graph, as in `IP.tex`. -/

noncomputable section
namespace IP.DecoratedTree
open ScaleGraph

def maxIncidentBracket (k p q : Frequency) : ℝ :=
  max (bracket k) (max (bracket p) (bracket q))

theorem vertexBracket_eq_maxIncident {E V : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (k : E → Frequency) (v : V) (p q r : E)
    (h : ∀ e, (tail e = v ∨ head e = v) ↔ e = p ∨ e = q ∨ e = r) :
    vertexBracket tail head k v = maxIncidentBracket (k p) (k q) (k r) := by
  classical
  let A := (incidentEdges tail head v).image (fun e => bracket (k e)) ∪ {1}
  have hmem (e : E) (he : e = p ∨ e = q ∨ e = r) : bracket (k e) ∈ A :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (h e).mpr he⟩))
  have hp : bracket (k p) ≤ vertexBracket tail head k v :=
    Finset.le_max' A _ (hmem p (Or.inl rfl))
  have hq : bracket (k q) ≤ vertexBracket tail head k v :=
    Finset.le_max' A _ (hmem q (Or.inr (Or.inl rfl)))
  have hr : bracket (k r) ≤ vertexBracket tail head k v :=
    Finset.le_max' A _ (hmem r (Or.inr (Or.inr rfl)))
  apply le_antisymm _ (max_le hp (max_le hq hr))
  apply Finset.max'_le
  intro b hb
  rcases Finset.mem_union.mp hb with hb | hb
  · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hb
    rcases (h e).mp (Finset.mem_filter.mp he).2 with rfl | rfl | rfl
    · exact le_max_left .. 
    · exact (le_max_left ..).trans (le_max_right ..)
    · exact (le_max_right ..).trans (le_max_right ..)
  · rw [Finset.mem_singleton.mp hb]
    exact (one_le_bracket _).trans (le_max_left ..)

def inverseVertexProduct : DecoratedTree → ℝ
  | .leaf _ => 1
  | .node k l r => (maxIncidentBracket k l.rootFrequency r.rootFrequency)⁻¹ *
      l.inverseVertexProduct * r.inverseVertexProduct

theorem inverseVertexProduct_pos (u : DecoratedTree) : 0 < u.inverseVertexProduct := by
  induction u with
  | leaf => exact zero_lt_one
  | node k l r hl hr =>
    exact mul_pos (mul_pos (inv_pos.mpr ((zero_lt_one.trans_le (one_le_bracket k)).trans_le
      (le_max_left ..))) hl) hr

private theorem maxIncidentBracket_sq (k p q : Frequency) :
    (maxIncidentBracket k p q)^2 = vertexMaxSq k p q := by
  have hm : Monotone Real.sqrt := fun _ _ => Real.sqrt_le_sqrt
  have he : maxIncidentBracket k p q = Real.sqrt (vertexMaxSq k p q) := by
    simp [vertexMaxSq, maxIncidentBracket, bracket, hm.map_max]
  rw [he]
  exact Real.sq_sqrt ((by unfold frequencySq; positivity : 0 ≤ 1 + frequencySq k).trans (le_max_left ..))

theorem inverseVertexProduct_sq (u : DecoratedTree) :
    u.inverseVertexProduct^2 = u.inverseMaxWeightSq := by
  induction u with
  | leaf => simp [inverseMaxWeightSq, inverseVertexProduct]
  | node k l r hl hr =>
    simp only [inverseVertexProduct, inverseMaxWeightSq, mul_pow, inv_pow,
      maxIncidentBracket_sq, hl, hr]

theorem dataWeight_pos (α : ℝ) (u : DecoratedTree) : 0 < u.dataWeight α := by
  induction u with
  | leaf k => exact sobolevWeight_pos _ _
  | node k l r hl hr => exact mul_pos hl hr

theorem norm_coefficient_le_vertexProduct (α : ℝ) (k : Frequency) (u : DecoratedTree)
    {t T : ℝ} (ht : |t| ≤ T) :
    ‖coefficient α k t u‖ ≤ kernelTimeConstant T ^ u.shape.internalCount *
      u.inverseVertexProduct * u.dataWeight α := by
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  have hC : 0 ≤ kernelTimeConstant T := by unfold kernelTimeConstant; positivity
  have hright : 0 ≤ kernelTimeConstant T ^ u.shape.internalCount *
      u.inverseVertexProduct * u.dataWeight α :=
    mul_nonneg (mul_nonneg (pow_nonneg hC _) u.inverseVertexProduct_pos.le) (u.dataWeight_pos α).le
  apply le_of_sq_le_sq _ hright
  rw [mul_pow, mul_pow, u.inverseVertexProduct_sq]
  exact (norm_coefficient_sq_le α k u ht).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u.phaseWeight_le_inverseMaxWeightSq
      (sq_nonneg _)) (sq_nonneg _))

end IP.DecoratedTree
