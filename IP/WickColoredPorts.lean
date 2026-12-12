import IP.WickFlowIncidence

/-! Bipartite endpoint incidences of complete Wick graphs (Section 6 of `IP.tex`). -/

noncomputable section

namespace IP.BinaryTree

/-- Vertex colors alternate with depth, starting with `b` at the root. -/
def vertexColor : (t : BinaryTree) → Bool → t.Vertex → Bool
  | .leaf, _, v => Empty.elim v
  | .node _ _, b, .inl _ => b
  | .node l _, b, .inr (.inl v) => l.vertexColor (!b) v
  | .node _ r, b, .inr (.inr v) => r.vertexColor (!b) v

/-- On one color class, internal edges occur once. Leaf edges are indexed by the
corresponding signed word. The extra root term accounts for the open parent slot. -/
theorem sum_colored_ports {E : Type*} (t : BinaryTree) (p : t.Vertex → E) (c : t.Leaf → E)
    (w : E → ℕ) (b target : Bool) :
    (∑ v, if t.vertexColor b v = target then
      w (p v) + w (t.inputEdge p c v false) + w (t.inputEdge p c v true) else 0) +
      (if b = target then 0 else w (t.rootEdge p c)) =
      (∑ v, w (p v)) + ((t.signs (b != target)).map (w ∘ c)).sum := by
  induction t generalizing b with
  | leaf => cases b <;> cases target <;> simp [Vertex, vertexFintype, signs, rootEdge, Function.comp]
  | node l r hl hr =>
    have hL := hl (fun v => p (.inr (.inl v))) (c ∘ Sum.inl) (!b)
    have hR := hr (fun v => p (.inr (.inr v))) (c ∘ Sum.inr) (!b)
    have hroot : w (p (.inl PUnit.unit)) = w (p (.inl ())) := rfl
    change (∑ v : Unit ⊕ (l.Vertex ⊕ r.Vertex), _) + _ =
      (∑ v : Unit ⊕ (l.Vertex ⊕ r.Vertex), _) + _
    cases b <;> cases target <;>
      simp [Fintype.sum_sum_type, vertexColor, inputEdge, rootEdge, signs, List.map_map,
        Function.comp_def] at hL hR ⊢ <;> omega

end IP.BinaryTree

namespace IP.WickFlow.Shapes

variable (S : Shapes) (σ : Pairing S.left S.right)

/-- Left and right root colors are opposite. -/
def black : S.Vertex → Bool := Sum.elim (S.left.vertexColor false) (S.right.vertexColor true)

private theorem sum_end_weights (w : S.Edge → ℕ) (b : Bool) :
    (((ends S.left S.right b).map (fun i => w (S.data (dataEdge σ i))))).sum =
      ∑ i : S.Data, w (S.data i) := by
  rw [← Fin.sum_univ_fun_getElem]
  cases b
  · change (∑ i : End S.left S.right false, w (S.data (dataEdge σ ((ends S.left S.right false).get i)))) = _
    simp only [dataEdge_negative]
    exact σ.symm.sum_comp (fun i => w (S.data i))
  · change (∑ i : End S.left S.right true, w (S.data (dataEdge σ ((ends S.left S.right true).get i)))) = _
    simp only [dataEdge_positive]

private theorem sum_parents (w : S.Edge → ℕ) :
    (∑ v : S.left.Vertex, w (S.parentLeft v)) + (∑ v : S.right.Vertex, w (S.parentRight v)) =
      w S.output + w S.output + ∑ i : S.Internal, w (S.internal i) := by
  change (∑ v : Unit ⊕ (S.a.Vertex ⊕ S.b.Vertex), _) + (∑ v : Unit ⊕ (S.c.Vertex ⊕ S.d.Vertex), _) = _
  simp [Internal, Fintype.sum_sum_type, parentLeft, parentRight]
  omega

/-- Counting the incidences on either color counts every edge exactly once. -/
theorem sum_colored_incident (w : S.Edge → ℕ) (b : Bool) :
    (∑ v, if S.black v = b then w (S.incident σ v none) + w (S.incident σ v (some false)) +
      w (S.incident σ v (some true)) else 0) = ∑ e, w e := by
  have hl := S.left.sum_colored_ports S.parentLeft (S.leafLeft σ) w false b
  have hr := S.right.sum_colored_ports S.parentRight (S.leafRight σ) w true b
  have hp := S.sum_parents w
  have hd := S.sum_end_weights σ w b
  have he : (∑ e, w e) = w S.output + ((∑ i : S.Internal, w (S.internal i)) + ∑ i : S.Data, w (S.data i)) := by
    change (∑ e : Unit ⊕ (S.Internal ⊕ S.Data), w e) = _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [output, internal, data]
  change (∑ v : S.left.Vertex ⊕ S.right.Vertex, _) = _
  rw [Fintype.sum_sum_type, he]
  simp only [black, Sum.elim_inl, Sum.elim_inr, incident]
  change _ + (if false = b then 0 else w S.output) = _ at hl
  change _ + (if true = b then 0 else w S.output) = _ at hr
  cases b <;> simp [ends, List.map_map, leafLeft, leafRight, Function.comp_def] at hl hr hd hp ⊢ <;> omega

end IP.WickFlow.Shapes
