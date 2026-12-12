import IP.WickFlowStructure
import IP.WickKernelWeight
import IP.Parameters

/-! The product of the two deterministic tree bounds uses the three
incident edge labels at each vertex of a complete Wick graph. -/

noncomputable section
open scoped BigOperators Classical
namespace IP.BinaryTree
open DecoratedTree ScaleGraph

private theorem rootEdge_frequency {E : Type*} (t : BinaryTree) (p : t.Vertex → E)
    (a : t.Leaf → E) (k : E → Frequency)
    (hp : ∀ v, k (p v) = t.vertexFrequency (k ∘ a) v) :
    k (t.rootEdge p a) = (t.decorate (k ∘ a)).rootFrequency := by
  cases t with
  | leaf => rfl
  | node l r => exact hp (.inl ())

theorem inverseVertexProduct_decorate {E : Type*} (t : BinaryTree) (p : t.Vertex → E)
    (a : t.Leaf → E) (k : E → Frequency)
    (hp : ∀ v, k (p v) = t.vertexFrequency (k ∘ a) v) :
    (t.decorate (k ∘ a)).inverseVertexProduct =
      ∏ v : t.Vertex, (maxIncidentBracket (k (p v))
        (k (t.inputEdge p a v false)) (k (t.inputEdge p a v true)))⁻¹ := by
  induction t with
  | leaf => simp [decorate, inverseVertexProduct, Vertex]
  | node l r hl hr =>
    let pL (v : l.Vertex) := p (.inr (.inl v))
    let pR (v : r.Vertex) := p (.inr (.inr v))
    have hL (v : l.Vertex) : k (pL v) = l.vertexFrequency (k ∘ (a ∘ Sum.inl)) v := hp (.inr (.inl v))
    have hR (v : r.Vertex) : k (pR v) = r.vertexFrequency (k ∘ (a ∘ Sum.inr)) v := hp (.inr (.inr v))
    have hroot : k (p (.inl default)) = -(l.decorate (k ∘ a ∘ Sum.inl)).rootFrequency -
        (r.decorate (k ∘ a ∘ Sum.inr)).rootFrequency := hp (.inl ())
    change _ = ∏ v : Unit ⊕ (l.Vertex ⊕ r.Vertex), _
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [Fintype.prod_unique, decorate, inverseVertexProduct, inputEdge, Function.comp_assoc]
    rw [hroot, rootEdge_frequency l pL (a ∘ Sum.inl) k hL, rootEdge_frequency r pR (a ∘ Sum.inr) k hR,
      hl pL (a ∘ Sum.inl) hL, hr pR (a ∘ Sum.inr) hR, mul_assoc]

end IP.BinaryTree

namespace IP.WickFlow.Shapes
open BinaryTree DecoratedTree ScaleGraph
variable (S : Shapes) (σ : Pairing S.left S.right) (a : S.Data → Frequency)

theorem paired_vertexProduct :
    (S.left.decorate (S.leftLabels σ a)).inverseVertexProduct *
    (S.right.decorate (S.rightLabels σ a)).inverseVertexProduct =
      ∏ v : S.Vertex, (maxIncidentBracket (S.flow σ a (S.incident σ v none))
        (S.flow σ a (S.incident σ v (some false))) (S.flow σ a (S.incident σ v (some true))))⁻¹ := by
  let k := S.flow σ a
  have hl (v : S.left.Vertex) :
      k (S.parentLeft v) = S.left.vertexFrequency (k ∘ S.leafLeft σ) v := by
    rcases v with ⟨⟩ | v <;> rfl
  have hr (v : S.right.Vertex) :
      k (S.parentRight v) = S.right.vertexFrequency (k ∘ S.leafRight σ) v := by
    rcases v with ⟨⟩ | v
    · exact S.roots_eq σ a
    · rfl
  rw [Fintype.prod_sum_type]
  exact congrArg₂ (·*·) (S.left.inverseVertexProduct_decorate S.parentLeft (S.leafLeft σ) k hl)
    (S.right.inverseVertexProduct_decorate S.parentRight (S.leafRight σ) k hr)

theorem paired_graphWeight (tail head : S.Edge → S.Vertex)
    (hi : ∀ v e, (tail e = v ∨ head e = v) ↔ ∃ b, S.incident σ v b = e) (α s : ℝ) :
    let u := S.left.decorate (S.leftLabels σ a)
    let v := S.right.decorate (S.rightLabels σ a)
    graphWeight tail head S.dataEdges S.output (gamma α) s (S.flow σ a) =
      (sobolevWeight s u.rootFrequency)^2 * (u.dataWeight α * v.dataWeight α) *
        (u.inverseVertexProduct * v.inverseVertexProduct) := by
  classical
  intro u v
  let k := S.flow σ a
  have hbr (x : Frequency) (b : ℝ) : (bracket x)^(2*b) = (sobolevWeight b x)^2 := by
    rw [mul_comm (2:ℝ), ← bracket_rpow, ← Real.rpow_mul_natCast (zero_le_one.trans (one_le_bracket _))]
    norm_num
  have hV (w : S.Vertex) : vertexBracket tail head k w =
      maxIncidentBracket (k (S.incident σ w none)) (k (S.incident σ w (some false)))
        (k (S.incident σ w (some true))) := by
    apply vertexBracket_eq_maxIncident
    intro e
    rw [hi]
    constructor
    · rintro ⟨b,rfl⟩
      cases b with
      | none => exact Or.inl rfl
      | some b =>
        cases b
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    · rintro (rfl|rfl|rfl)
      · exact ⟨none,rfl⟩
      · exact ⟨some false,rfl⟩
      · exact ⟨some true,rfl⟩
  have hD : (∏ e ∈ S.dataEdges, (bracket (k e))^(-gamma α)) = u.dataWeight α * v.dataWeight α := by
    rw [S.dataWeight_eq_prod σ a α, dataEdges, Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro e _
      rw [show -gamma α = 2*(α-1) by unfold gamma; ring, hbr]
      rfl
    · intro i _ j _ he
      exact Sum.inr.inj (Sum.inr.inj he)
  unfold graphWeight
  change (bracket (k S.output))^(2*s) * _ * (∏ w, (vertexBracket tail head k w)⁻¹) = _
  rw [hbr, hD, S.paired_vertexProduct σ a]
  simp_rw [hV]
  rfl

end IP.WickFlow.Shapes
