import IP.WickFlow

/-!
# Incidences of a complete Wick graph

The edge leaving a tree node is its parent slot. Its two child slots use the
edge leaving each child. Gluing the two root slots and each matched pair of
leaf slots gives the graph in Section 6 of `IP.tex`.
-/

noncomputable section
namespace IP.BinaryTree

/-- The name of the root edge of a tree with named vertex and leaf outputs. -/
def rootEdge {E : Type*} : (t : BinaryTree) → (t.Vertex → E) → (t.Leaf → E) → E
  | .leaf, _, c => c ()
  | .node _ _, p, _ => p (.inl ())

/-- Edge on the left (`false`) or right (`true`) input of an internal vertex. -/
def inputEdge {E : Type*} : (t : BinaryTree) → (t.Vertex → E) → (t.Leaf → E) →
    t.Vertex → Bool → E
  | .leaf, _, _, v, _ => Empty.elim v
  | .node l _, p, c, .inl _, false =>
    l.rootEdge (fun v => p (.inr (.inl v))) (c ∘ Sum.inl)
  | .node _ r, p, c, .inl _, true =>
    r.rootEdge (fun v => p (.inr (.inr v))) (c ∘ Sum.inr)
  | .node l _, p, c, .inr (.inl v), b =>
    l.inputEdge (fun v => p (.inr (.inl v))) (c ∘ Sum.inl) v b
  | .node _ r, p, c, .inr (.inr v), b =>
    r.inputEdge (fun v => p (.inr (.inr v))) (c ∘ Sum.inr) v b

/-- Frequency at each internal vertex of a tree decorated from its leaves. -/
def vertexFrequency : (t : BinaryTree) → (t.Leaf → Frequency) → t.Vertex → Frequency
  | .leaf, _, v => Empty.elim v
  | .node l r, a, .inl _ => ((node l r).decorate a).rootFrequency
  | .node l _, a, .inr (.inl v) => l.vertexFrequency (a ∘ Sum.inl) v
  | .node _ r, a, .inr (.inr v) => r.vertexFrequency (a ∘ Sum.inr) v

private theorem label_root {E : Type*} (t : BinaryTree) (p : t.Vertex → E) (c : t.Leaf → E)
    (k : E → Frequency) (h : ∀ v, k (p v) = t.vertexFrequency (k ∘ c) v) :
    k (t.rootEdge p c) = (t.decorate (k ∘ c)).rootFrequency := by
  cases t with
  | leaf => rfl
  | node l r => exact h (.inl ())

/-- Kirchhoff's sum at every trivalent vertex, for any naming of the tree
edges and any assignment whose internal edge labels are the tree frequencies. -/
theorem incident_sum_zero {E : Type*} (t : BinaryTree) (p : t.Vertex → E) (c : t.Leaf → E)
    (k : E → Frequency) (h : ∀ v, k (p v) = t.vertexFrequency (k ∘ c) v) (v : t.Vertex) :
    k (p v) + k (t.inputEdge p c v false) + k (t.inputEdge p c v true) = 0 := by
  induction t with
  | leaf => exact Empty.elim v
  | node l r hl hr =>
    have hL (v : l.Vertex) := h (.inr (.inl v))
    have hR (v : r.Vertex) := h (.inr (.inr v))
    cases v with
    | inl u =>
      cases u
      rw [h]
      simp only [inputEdge, vertexFrequency, decorate, DecoratedTree.rootFrequency]
      rw [label_root l (fun v => p (.inr (.inl v))) (c ∘ Sum.inl) k hL,
        label_root r (fun v => p (.inr (.inr v))) (c ∘ Sum.inr) k hR]
      let x := (l.decorate (k ∘ c ∘ Sum.inl)).rootFrequency
      let y := (r.decorate (k ∘ c ∘ Sum.inr)).rootFrequency
      change -x-y+x+y=0
      abel
    | inr v =>
      cases v with
      | inl v => exact hl _ _ hL v
      | inr v => exact hr _ _ hR v

theorem vertexFrequency_of_conserved {E : Type*} (t : BinaryTree)
    (p : t.Vertex → E) (c : t.Leaf → E) (k : E → Frequency)
    (h : ∀ v, k (p v) + k (t.inputEdge p c v false) + k (t.inputEdge p c v true) = 0)
    (v : t.Vertex) : k (p v) = t.vertexFrequency (k ∘ c) v := by
  induction t with
  | leaf => exact Empty.elim v
  | node l r hl hr =>
    have hL (u : l.Vertex) := h (.inr (.inl u))
    have hR (u : r.Vertex) := h (.inr (.inr u))
    cases v with
    | inl u =>
      cases u
      have hh := h (.inl ())
      simp only [inputEdge] at hh
      rw [label_root l _ _ k (hl _ _ hL), label_root r _ _ k (hr _ _ hR)] at hh
      simp only [vertexFrequency, decorate, DecoratedTree.rootFrequency]
      rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero]
      exact (by simpa only [add_right_comm (k (p (.inl ())))] using hh)
    | inr v =>
      cases v with
      | inl v => exact hl _ _ hL v
      | inr v => exact hr _ _ hR v

end IP.BinaryTree

namespace IP.WickFlow

/-- The four branches of the two nontrivial ordered trees. -/
structure Shapes where
  a : BinaryTree
  b : BinaryTree
  c : BinaryTree
  d : BinaryTree

namespace Shapes
variable (S : Shapes)

abbrev left := BinaryTree.node S.a S.b
abbrev right := BinaryTree.node S.c S.d
abbrev Vertex := S.left.Vertex ⊕ S.right.Vertex
abbrev Internal := (S.a.Vertex ⊕ S.b.Vertex) ⊕ (S.c.Vertex ⊕ S.d.Vertex)
abbrev Data := End S.left S.right true
/-- One distinguished edge, one per non-root internal vertex, and one per
positive leaf occurrence. In particular parallel edges retain their names. -/
abbrev Edge := Unit ⊕ (S.Internal ⊕ S.Data)

def output : S.Edge := .inl ()
def internal (e : S.Internal) : S.Edge := .inr (.inl e)
def data (e : S.Data) : S.Edge := .inr (.inr e)

def parentLeft : S.left.Vertex → S.Edge :=
  Sum.elim (fun _ => S.output) (fun v => S.internal (.inl v))

def parentRight : S.right.Vertex → S.Edge :=
  Sum.elim (fun _ => S.output) (fun v => S.internal (.inr v))

variable (σ : Pairing S.left S.right)

def leafLeft (i : S.left.Leaf) : S.Edge := S.data (dataEdge σ (.inl i))
def leafRight (i : S.right.Leaf) : S.Edge := S.data (dataEdge σ (.inr i))

/-- The ordered data of the three half-edges at a vertex. `none` is the
parent and the two booleans select the left and right children. -/
def incident : S.Vertex → Option Bool → S.Edge
  | .inl v, none => S.parentLeft v
  | .inl v, some b => S.left.inputEdge S.parentLeft (S.leafLeft σ) v b
  | .inr v, none => S.parentRight v
  | .inr v, some b => S.right.inputEdge S.parentRight (S.leafRight σ) v b

def leftLabels (a : S.Data → Frequency) : S.left.Leaf → Frequency :=
  fun i => a (dataEdge σ (.inl i))

def rightLabels (a : S.Data → Frequency) : S.right.Leaf → Frequency :=
  fun i => a (dataEdge σ (.inr i))

/-- Recover the frequency on each edge from the free data-edge frequencies. -/
def flow (a : S.Data → Frequency) : S.Edge → Frequency
  | .inl _ => (S.left.decorate (S.leftLabels σ a)).rootFrequency
  | .inr (.inl (.inl v)) => S.left.vertexFrequency (S.leftLabels σ a) (.inr v)
  | .inr (.inl (.inr v)) => S.right.vertexFrequency (S.rightLabels σ a) (.inr v)
  | .inr (.inr i) => a i

def Conserved (k : S.Edge → Frequency) : Prop :=
  ∀ v, k (S.incident σ v none) + k (S.incident σ v (some false)) +
    k (S.incident σ v (some true)) = 0

theorem roots_eq (a : S.Data → Frequency) :
    (S.left.decorate (S.leftLabels σ a)).rootFrequency =
    (S.right.decorate (S.rightLabels σ a)).rootFrequency := by
  let f := (dataEquiv σ) a
  have m := matchingEquiv f.val ⟨σ,f.property⟩
  rw [word_eq] at m
  exact DecoratedTree.root_eq_of_matching m
    (S.left.localConservation_decorate _) (S.right.localConservation_decorate _)

/-- A Wick matching gives Kirchhoff conservation at both roots and all other
internal vertices, including pairings that contract leaves of the same tree. -/
theorem flow_conserved (a : S.Data → Frequency) : S.Conserved σ (S.flow σ a) := by
  intro v
  cases v with
  | inl v =>
    apply S.left.incident_sum_zero S.parentLeft (S.leafLeft σ)
    rintro (u|u)
    · cases u; rfl
    · rfl
  | inr v =>
    apply S.right.incident_sum_zero S.parentRight (S.leafRight σ)
    rintro (u|u)
    · cases u; exact S.roots_eq σ a
    · rfl

/-- Restricting a conserved flow to the data edges loses no information. -/
theorem flow_restrict {k : S.Edge → Frequency} (h : S.Conserved σ k) :
    S.flow σ (k ∘ S.data) = k := by
  have hL := S.left.vertexFrequency_of_conserved S.parentLeft (S.leafLeft σ) k
    (fun v => h (.inl v))
  have hR := S.right.vertexFrequency_of_conserved S.parentRight (S.leafRight σ) k
    (fun v => h (.inr v))
  funext e
  rcases e with u | ((v | v) | i)
  · cases u; exact (hL (.inl ())).symm
  · exact (hL (.inr v)).symm
  · exact (hR (.inr v)).symm
  · rfl

/-- All conserved flows of the complete Wick graph, with no restriction
on the magnitude of the edge labels. -/
def flowEquiv : (S.Data → Frequency) ≃ {k : S.Edge → Frequency // S.Conserved σ k} where
  toFun a := ⟨S.flow σ a, S.flow_conserved σ a⟩
  invFun k := k.val ∘ S.data
  left_inv _ := rfl
  right_inv k := Subtype.ext (S.flow_restrict σ k.property)

theorem cutoff_iff (a : S.Data → Frequency) (N : ℕ) :
    ((S.left.decorate (S.leftLabels σ a)).leavesIn (frequencyBall N) ∧
     (S.right.decorate (S.rightLabels σ a)).leavesIn (frequencyBall N)) ↔
      ∀ i, a i ∈ frequencyBall N := by
  rw [BinaryTree.leavesIn_decorate, BinaryTree.leavesIn_decorate,
    ← all_leaves_iff σ a (fun k => k ∈ frequencyBall N)]
  exact ⟨fun ⟨hl,hr⟩ => Sum.rec hl hr, fun h => ⟨fun i => h (.inl i),fun i => h (.inr i)⟩⟩

/-- In a cutoff difference a high leaf gives a high data edge. -/
theorem exists_high_data {a : S.Data → Frequency} {N : ℕ}
    (h : ¬ (S.left.decorate (S.leftLabels σ a)).leavesIn (frequencyBall N)) :
    ∃ i, a i ∉ frequencyBall N := by
  by_contra! h'
  exact h ((S.cutoff_iff σ a N).mpr h').1

/-- The deterministic data factor of the paired Fourier summands is the
product of the squared Sobolev weights of the independently labelled edges. -/
theorem dataWeight_eq_prod (a : S.Data → Frequency) (α : ℝ) :
    (S.left.decorate (S.leftLabels σ a)).dataWeight α *
    (S.right.decorate (S.rightLabels σ a)).dataWeight α =
      ∏ i, (sobolevWeight (α-1) (a i))^2 := by
  let f := (dataEquiv σ) a
  have m := matchingEquiv f.val ⟨σ,f.property⟩
  have hw := word_eq f.val
  rw [hw] at m
  change (S.left.decorate (f.val ∘ Sum.inl)).dataWeight α *
    (S.right.decorate (f.val ∘ Sum.inr)).dataWeight α = _
  rw [DecoratedTree.dataWeight_mul_of_matching m, ← hw]
  let F (k : Frequency) := (sobolevWeight (α-1) k)^2
  change (∏ i : Fin ((ends S.left S.right true).map f.val).length,
    F (((ends S.left S.right true).map f.val)[i.val])) = _
  rw [Fin.prod_univ_fun_getElem, List.map_map, ← Fin.prod_univ_fun_getElem]
  apply Finset.prod_congr rfl
  intro i _
  exact congrArg (F ∘ a) (dataEdge_positive σ i)

end Shapes
end IP.WickFlow
