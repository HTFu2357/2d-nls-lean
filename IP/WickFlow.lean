import IP.DecoratedExpansion

/-!
# Leaf occurrences and flow coordinates for a Wick contraction

Each leaf occurrence has its own address, including when two frequencies
coincide. Internal frequencies are determined by the three-term conservation
law at each vertex of an ordered tree (Section 6 of `IP.tex`).
-/

noncomputable section
open scoped BigOperators
namespace IP.BinaryTree

/-- Left and right copies of a repeated subtree have distinct leaves. -/
def Leaf : BinaryTree → Type
  | .leaf => Unit
  | .node l r => l.Leaf ⊕ r.Leaf

/-- Internal vertices, including the root of each nontrivial subtree. -/
def Vertex : BinaryTree → Type
  | .leaf => Empty
  | .node l r => Unit ⊕ (l.Vertex ⊕ r.Vertex)

def leafFintype : (t : BinaryTree) → Fintype t.Leaf
  | .leaf => inferInstanceAs (Fintype Unit)
  | .node l r => by
    letI := l.leafFintype
    letI := r.leafFintype
    exact inferInstanceAs (Fintype (l.Leaf ⊕ r.Leaf))
attribute [instance] leafFintype

def vertexFintype : (t : BinaryTree) → Fintype t.Vertex
  | .leaf => inferInstanceAs (Fintype Empty)
  | .node l r => by
    letI := l.vertexFintype
    letI := r.vertexFintype
    exact inferInstanceAs (Fintype (Unit ⊕ (l.Vertex ⊕ r.Vertex)))
attribute [instance] vertexFintype

@[simp] theorem card_leaf (t : BinaryTree) : Fintype.card t.Leaf = t.leafCount := by
  induction t with
  | leaf => exact Fintype.card_unique (α := Unit)
  | node l r hl hr =>
    change Fintype.card (l.Leaf ⊕ r.Leaf) = _
    simp [hl, hr]

@[simp] theorem card_vertex (t : BinaryTree) : Fintype.card t.Vertex = t.internalCount := by
  induction t with
  | leaf => exact Fintype.card_eq_zero (α := Empty)
  | node l r hl hr =>
    change Fintype.card (Unit ⊕ (l.Vertex ⊕ r.Vertex)) = _
    simp [hl, hr, Nat.add_comm]

/-- Fill the leaves, solving for the parent frequency at every vertex. -/
def decorate : (t : BinaryTree) → (t.Leaf → Frequency) → DecoratedTree
  | .leaf, f => .leaf (f ())
  | .node l r, f =>
    let u := l.decorate (f ∘ Sum.inl)
    let v := r.decorate (f ∘ Sum.inr)
    .node (-u.rootFrequency-v.rootFrequency) u v

@[simp] theorem shape_decorate (t : BinaryTree) (f : t.Leaf → Frequency) :
    (t.decorate f).shape = t := by
  induction t with
  | leaf => rfl
  | node l r hl hr => simp [decorate, DecoratedTree.shape, hl, hr]

@[simp] theorem localConservation_decorate (t : BinaryTree) (f : t.Leaf → Frequency) :
    (t.decorate f).localConservation := by
  induction t with
  | leaf => trivial
  | node l r hl hr => exact ⟨hl _, hr _, rfl⟩

theorem decorate_injective (t : BinaryTree) : Function.Injective t.decorate := by
  induction t with
  | leaf => intro a b h; funext i; cases i; exact DecoratedTree.leaf.inj h
  | node l r hl hr =>
    intro a b h
    obtain ⟨_,hl',hr'⟩ := DecoratedTree.node.inj h
    funext i
    cases i with
    | inl i => exact congrFun (hl hl') i
    | inr i => exact congrFun (hr hr') i

theorem exists_decorate (u : DecoratedTree) (hc : u.localConservation) :
    ∃ f : u.shape.Leaf → Frequency, u.shape.decorate f = u := by
  induction u with
  | leaf k => exact ⟨fun _ => k, rfl⟩
  | node k u v hu hv =>
    obtain ⟨hu',hv',hk⟩ := hc
    obtain ⟨a,ha⟩ := hu hu'
    obtain ⟨b,hb⟩ := hv hv'
    refine ⟨Sum.elim a b, ?_⟩
    change DecoratedTree.node (-(u.shape.decorate a).rootFrequency-(v.shape.decorate b).rootFrequency)
      (u.shape.decorate a) (v.shape.decorate b) = _
    rw [ha, hb]
    exact congrArg (fun k => DecoratedTree.node k u v) hk.symm

/-- The two signed lists enumerate leaf *positions*, before any frequencies
are chosen. The order agrees with the Gaussian word in the Fourier expansion. -/
def signs : (t : BinaryTree) → Bool → List t.Leaf
  | .leaf, true => [()]
  | .leaf, false => []
  | .node l r, b => (l.signs (!b)).map Sum.inl ++ (r.signs (!b)).map Sum.inr

private theorem signs_length_sum (t : BinaryTree) :
    (t.signs true).length + (t.signs false).length = t.leafCount := by
  induction t with
  | leaf => rfl
  | node l r hl hr =>
    simp only [signs, Bool.not_true, Bool.not_false, List.length_append, List.length_map, leafCount]
    omega

theorem mem_signs (t : BinaryTree) (i : t.Leaf) :
    i ∈ t.signs true ∨ i ∈ t.signs false := by
  induction t with
  | leaf => left; cases i; simp [signs]
  | node l r hl hr =>
    cases i with
    | inl i =>
      rcases hl i with h | h
      · exact Or.inr (List.mem_append_left _ (List.mem_map_of_mem h))
      · exact Or.inl (List.mem_append_left _ (List.mem_map_of_mem h))
    | inr i =>
      rcases hr i with h | h
      · exact Or.inr (List.mem_append_right _ (List.mem_map_of_mem h))
      · exact Or.inl (List.mem_append_right _ (List.mem_map_of_mem h))

theorem leafWord_decorate (t : BinaryTree) (f : t.Leaf → Frequency) (b : Bool) :
    (t.signs b).map f =
      (if b then (t.decorate f).leafWord.positive else (t.decorate f).leafWord.negative) := by
  induction t generalizing b with
  | leaf => cases b <;> rfl
  | node l r hl hr =>
    cases b <;> simp [signs, decorate, DecoratedTree.leafWord, FourierWord.conj, FourierWord.mul,
      List.map_map, hl, hr]

theorem leavesIn_decorate (t : BinaryTree) (f : t.Leaf → Frequency) (S : Finset Frequency) :
    (t.decorate f).leavesIn S ↔ ∀ i, f i ∈ S := by
  induction t with
  | leaf => exact ⟨fun h i => by cases i; exact h, fun h => h ()⟩
  | node l r hl hr =>
    change (_ ∧ _) ↔ _
    rw [hl, hr]
    exact ⟨fun ⟨a,b⟩ => Sum.rec a b, fun h => ⟨fun i => h (.inl i), fun i => h (.inr i)⟩⟩

/-- Reindex the actual finite Fourier expansion by leaf frequencies. -/
def cutoffEquiv (t : BinaryTree) (N : ℕ) :
    (t.Leaf → ↥(frequencyBall N)) ≃ ↥(DecoratedTree.cutoffDecorations N t) :=
  Equiv.ofBijective (fun a => ⟨t.decorate (fun i => (a i).val),
    DecoratedTree.mem_cutoffDecorations.mpr ⟨t.shape_decorate _, t.localConservation_decorate _,
      (t.leavesIn_decorate _ _).mpr (fun i => (a i).property)⟩⟩) (by
    constructor
    · intro a b h
      have he := t.decorate_injective (congrArg Subtype.val h)
      exact funext fun i => Subtype.ext (congrFun he i)
    · rintro ⟨u,hu⟩
      obtain ⟨hs,hc,hf⟩ := DecoratedTree.mem_cutoffDecorations.mp hu
      subst t
      obtain ⟨a,ha⟩ := exists_decorate u hc
      rw [← ha] at hf
      exact ⟨fun i => ⟨a i,(leavesIn_decorate _ _ _).mp hf i⟩,Subtype.ext ha⟩)

end IP.BinaryTree

namespace IP.WickFlow

open BinaryTree

abbrev Leaf (l r : BinaryTree) := l.Leaf ⊕ r.Leaf

/-- Positive and negative ends of all data edges of the product of two trees. -/
def ends (l r : BinaryTree) (b : Bool) : List (Leaf l r) :=
  (l.signs b).map Sum.inl ++ (r.signs (!b)).map Sum.inr

abbrev End (l r : BinaryTree) (b : Bool) := Fin (ends l r b).length

def occurrence (l r : BinaryTree) : End l r true ⊕ End l r false → Leaf l r :=
  Sum.elim (ends l r true).get (ends l r false).get

theorem occurrence_bijective (l r : BinaryTree) : Function.Bijective (occurrence l r) := by
  apply (Fintype.bijective_iff_surjective_and_card _).2
  constructor
  · intro i
    have hi : i ∈ ends l r true ∨ i ∈ ends l r false := by
      cases i with
      | inl i => simpa [ends] using l.mem_signs i
      | inr i => simpa [ends] using (r.mem_signs i).symm
    rcases hi with h | h
    · obtain ⟨j,hj⟩ := List.get_of_mem h
      exact ⟨.inl j,hj⟩
    · obtain ⟨j,hj⟩ := List.get_of_mem h
      exact ⟨.inr j,hj⟩
  · simp [End, ends, Leaf]
    have := l.signs_length_sum
    have := r.signs_length_sum
    omega

def occurrenceEquiv (l r : BinaryTree) : End l r true ⊕ End l r false ≃ Leaf l r :=
  Equiv.ofBijective _ (occurrence_bijective l r)

abbrev Pairing (l r : BinaryTree) := End l r true ≃ End l r false

def Compatible {l r : BinaryTree} (σ : Pairing l r) (f : Leaf l r → Frequency) : Prop :=
  ∀ i, f ((ends l r true).get i) = f ((ends l r false).get (σ i))

/-- The coordinate of the unique data edge containing a given leaf.
The matching may contract two leaves of either tree. -/
def dataEdge {l r : BinaryTree} (σ : Pairing l r) (i : Leaf l r) : End l r true :=
  Sum.elim id σ.symm ((occurrenceEquiv l r).symm i)

@[simp] theorem dataEdge_positive {l r : BinaryTree} (σ : Pairing l r) (i : End l r true) :
    dataEdge σ ((ends l r true).get i) = i := by
  change Sum.elim _ _ ((occurrenceEquiv l r).symm ((occurrenceEquiv l r) (.inl i))) = _
  simp

@[simp] theorem dataEdge_negative {l r : BinaryTree} (σ : Pairing l r) (i : End l r false) :
    dataEdge σ ((ends l r false).get i) = σ.symm i := by
  change Sum.elim _ _ ((occurrenceEquiv l r).symm ((occurrenceEquiv l r) (.inr i))) = _
  simp

/-- Choosing one frequency on each data edge is equivalent to choosing all
leaf frequencies satisfying the Wick equalities. This uses the two separate
occurrences of each edge, even for equal values or parallel contractions. -/
def dataEquiv {l r : BinaryTree} (σ : Pairing l r) :
    (End l r true → Frequency) ≃ {f : Leaf l r → Frequency // Compatible σ f} where
  toFun a := ⟨a ∘ dataEdge σ, fun i => by
    simp only [Function.comp_apply, dataEdge_positive, dataEdge_negative, Equiv.symm_apply_apply]⟩
  invFun f i := f.1 ((ends l r true).get i)
  left_inv a := by funext i; exact congrArg a (dataEdge_positive σ i)
  right_inv f := by
    apply Subtype.ext
    funext i
    obtain ⟨p,rfl⟩ := (occurrenceEquiv l r).surjective i
    cases p with
    | inl i =>
      change f.1 ((ends l r true).get (dataEdge σ ((ends l r true).get i))) =
        f.1 ((ends l r true).get i)
      rw [dataEdge_positive]
    | inr i =>
      change f.1 ((ends l r true).get (dataEdge σ ((ends l r false).get i))) =
        f.1 ((ends l r false).get i)
      rw [dataEdge_negative]
      simpa only [Equiv.apply_symm_apply] using f.property (σ.symm i)

theorem all_leaves_iff {l r : BinaryTree} (σ : Pairing l r)
    (a : End l r true → Frequency) (P : Frequency → Prop) :
    (∀ i, P (a (dataEdge σ i))) ↔ ∀ e, P (a e) :=
  ⟨fun h i => by simpa only [dataEdge_positive] using h ((ends l r true).get i), fun h i => h _⟩

end IP.WickFlow

namespace IP.DecoratedTree

/-- The signed word gives the frequency on the distinguished output edge. -/
theorem root_eq_word_sum (u : DecoratedTree) (h : u.localConservation) :
    u.rootFrequency = u.leafWord.positive.sum - u.leafWord.negative.sum := by
  induction u with
  | leaf => simp [rootFrequency, leafWord]
  | node k u v hu hv =>
    obtain ⟨hu',hv',hk⟩ := h
    simp only [rootFrequency, leafWord, FourierWord.mul, FourierWord.conj, List.sum_append]
    rw [hk, hu hu', hv hv']
    abel

private theorem weight_word (α : ℝ) (u : DecoratedTree) :
    u.dataWeight α = (u.leafWord.positive.map (sobolevWeight (α-1))).prod *
      (u.leafWord.negative.map (sobolevWeight (α-1))).prod := by
  induction u with
  | leaf => simp [leafWord, dataWeight]
  | node k l r hl hr =>
    simp only [leafWord, dataWeight, FourierWord.conj, FourierWord.mul,
      List.map_append, List.prod_append, hl, hr]
    ring

end IP.DecoratedTree

namespace IP.WickFlow

/-- Labelling the signed ends gives exactly the two lists in the product
appearing in the decorated second-moment expansion. -/
def word {l r : BinaryTree} (f : Leaf l r → Frequency) : FourierWord :=
  ⟨(ends l r true).map f, (ends l r false).map f⟩

theorem word_eq {l r : BinaryTree} (f : Leaf l r → Frequency) :
    word f = (l.decorate (f ∘ Sum.inl)).leafWord.mul
      (r.decorate (f ∘ Sum.inr)).leafWord.conj := by
  simp [word, ends, FourierWord.mul, FourierWord.conj, List.map_map,
    BinaryTree.leafWord_decorate]

end IP.WickFlow

namespace IP.FourierWord

/-- A positional matching in the exact order used by `pairingWeight`.
There is no restriction on the tree to which the two endpoints belong. -/
abbrev Matching (w : FourierWord) :=
  {σ : Fin w.positive.length ≃ Fin w.negative.length //
    ∀ i, w.positive.get i = w.negative.get (σ i)}

noncomputable instance (w : FourierWord) : Fintype w.Matching := Fintype.ofFinite _

theorem pairingWeight_eq_card_matching (w : FourierWord) :
    w.pairingWeight = Fintype.card w.Matching := by
  classical
  unfold pairingWeight
  split_ifs with h
  · apply Fintype.card_congr
    let e := finCongr h
    exact
      { toFun := fun σ => ⟨σ.val.trans e, σ.property⟩
        invFun := fun σ => ⟨σ.val.trans e.symm, fun i => by simpa [e] using σ.property i⟩
        left_inv := fun σ => Subtype.ext (Equiv.ext (fun _ => rfl))
        right_inv := fun σ => Subtype.ext (Equiv.ext (fun _ => rfl)) }
  · symm
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun σ => h (by simpa using Fintype.card_congr σ.val)⟩

theorem Matching.sum_eq {w : FourierWord} (σ : w.Matching) : w.positive.sum = w.negative.sum := by
  simpa [Fin.sum_univ_getElem] using σ.val.sum_comp (fun j => w.negative.get j) |>.symm.trans
    (show (∑ i, w.negative.get (σ.val i)) = ∑ i, w.positive.get i from
      Finset.sum_congr rfl fun i _ => (σ.property i).symm) |>.symm

theorem Matching.prod_eq {w : FourierWord} (σ : w.Matching) (f : Frequency → ℝ) :
    (w.positive.map f).prod = (w.negative.map f).prod := by
  rw [← Fin.prod_univ_fun_getElem w.positive f, ← Fin.prod_univ_fun_getElem w.negative f]
  change (∏ i, f (w.positive.get i)) = ∏ j, f (w.negative.get j)
  rw [← σ.val.prod_comp (fun j => f (w.negative.get j))]
  exact Finset.prod_congr rfl (fun i _ => congrArg f (σ.property i))

end IP.FourierWord

namespace IP.WickFlow

private def indexEquiv {l r : BinaryTree} (f : Leaf l r → Frequency) (b : Bool) :
    Fin ((ends l r b).map f).length ≃ End l r b := finCongr (List.length_map _)

/-- Shape-only pairings surviving the frequency constraints are exactly the
terms counted by the Gaussian moment formula. -/
def matchingEquiv {l r : BinaryTree} (f : Leaf l r → Frequency) :
    {σ : Pairing l r // Compatible σ f} ≃ (word f).Matching where
  toFun σ := ⟨((indexEquiv f true).trans σ.val).trans (indexEquiv f false).symm, fun i => by
    simpa [word, indexEquiv] using σ.property ((indexEquiv f true) i)⟩
  invFun σ := ⟨((indexEquiv f true).symm.trans σ.val).trans (indexEquiv f false), fun i => by
    simpa [word, indexEquiv] using σ.property ((indexEquiv f true).symm i)⟩
  left_inv _ := Subtype.ext (Equiv.ext fun _ => rfl)
  right_inv _ := Subtype.ext (Equiv.ext fun _ => rfl)

theorem pairingWeight_eq_shape_count {l r : BinaryTree} (f : Leaf l r → Frequency) :
    ((l.decorate (f ∘ Sum.inl)).leafWord.mul (r.decorate (f ∘ Sum.inr)).leafWord.conj).pairingWeight =
      Nat.card {σ : Pairing l r // Compatible σ f} := by
  rw [← word_eq, FourierWord.pairingWeight_eq_card_matching, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (matchingEquiv f).symm

end IP.WickFlow

namespace IP.DecoratedTree

/-- The matching identifies the two output labels by conservation. -/
theorem root_eq_of_matching {u v : DecoratedTree}
    (σ : (u.leafWord.mul v.leafWord.conj).Matching) (hu : u.localConservation)
    (hv : v.localConservation) : u.rootFrequency = v.rootFrequency := by
  have h := σ.sum_eq
  simp only [FourierWord.mul, FourierWord.conj, List.sum_append] at h
  rw [root_eq_word_sum u hu, root_eq_word_sum v hv]
  exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm v.leafWord.positive.sum] using h)

/-- The two copies of the leaf weights give one squared weight per matched
data edge. Repeated frequencies still index separate factors. -/
theorem dataWeight_mul_of_matching {u v : DecoratedTree}
    (σ : (u.leafWord.mul v.leafWord.conj).Matching) (α : ℝ) :
    u.dataWeight α * v.dataWeight α =
      ∏ i : Fin (u.leafWord.mul v.leafWord.conj).positive.length,
        sobolevWeight (α-1) ((u.leafWord.mul v.leafWord.conj).positive.get i)^2 := by
  let w := u.leafWord.mul v.leafWord.conj
  let f := sobolevWeight (α-1)
  change _ = ∏ i, (f (w.positive.get i))^2
  rw [Finset.prod_pow]
  change _ = (∏ i : Fin w.positive.length, f w.positive[i.val])^2
  rw [Fin.prod_univ_fun_getElem w.positive f, pow_two, σ.prod_eq f]
  have h := σ.prod_eq f
  simp only [w, FourierWord.mul, FourierWord.conj, List.map_append, List.prod_append] at h ⊢
  rw [weight_word, weight_word]
  dsimp only [f] at *
  linear_combination
    ((u.leafWord.negative.map (sobolevWeight (α-1))).prod *
     (v.leafWord.positive.map (sobolevWeight (α-1))).prod) * h

end IP.DecoratedTree
