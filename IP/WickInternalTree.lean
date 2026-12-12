import IP.WickFlowIncidence

namespace IP.BinaryTree

/-- A value attached to each vertex agrees throughout the tree if the parent slots
and the internal child slots agree. Boundary leaf slots impose no condition. -/
theorem internal_values_constant {E Q : Type*} (t : BinaryTree) (p : t.Vertex → E)
    (c : t.Leaf → E) (g : E → Q) (P : E → Prop) (hp : ∀ v, P (p v))
    (hi : ∀ v b, P (t.inputEdge p c v b) → g (t.inputEdge p c v b) = g (p v)) :
    ∀ v, g (p v) = g (t.rootEdge p c) := by
  induction t with
  | leaf => intro v; exact Empty.elim v
  | node l r hl hr =>
    rintro (u | (v | v))
    · cases u; rfl
    · have hsub := hl (fun v => p (.inr (.inl v))) (c ∘ Sum.inl) (fun v => hp (.inr (.inl v)))
        (fun v b => hi (.inr (.inl v)) b) v
      apply hsub.trans
      apply hi (.inl ()) false
      cases l with
      | leaf => exact Empty.elim v
      | node a b => exact hp (.inr (.inl (.inl ())))
    · have hsub := hr (fun v => p (.inr (.inr v))) (c ∘ Sum.inr) (fun v => hp (.inr (.inr v)))
        (fun v b => hi (.inr (.inr v)) b) v
      apply hsub.trans
      apply hi (.inl ()) true
      cases r with
      | leaf => exact Empty.elim v
      | node a b => exact hp (.inr (.inr (.inl ())))

end IP.BinaryTree

