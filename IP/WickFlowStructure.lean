import IP.WickColoredPorts
import IP.GraphLevel

noncomputable section
namespace IP.WickFlow.Shapes

variable (S : Shapes) (σ : Pairing S.left S.right)

abbrev Slot (b : Bool) := {v : S.Vertex // S.black v = b} × Option Bool

theorem sum_slots (b : Bool) (w : S.Edge → ℕ) :
    (∑ x : S.Slot b, w (S.incident σ x.1.1 x.2)) = ∑ e, w e := by
  classical
  let F (v : S.Vertex) := ∑ p : Option Bool, w (S.incident σ v p)
  rw [Fintype.sum_prod_type]
  change (∑ v : {v : S.Vertex // S.black v = b}, F v.val) = _
  let T := Finset.univ.filter (fun v => S.black v = b)
  have hT (v : S.Vertex) : v ∈ T ↔ S.black v = b := by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
  have hf (v : S.Vertex) : F v = w (S.incident σ v none) + w (S.incident σ v (some false)) +
      w (S.incident σ v (some true)) := by
    dsimp only [F]
    rw [Fintype.sum_option, Fintype.sum_bool]
    omega
  calc
    _ = ∑ v ∈ T, F v := (Finset.sum_subtype T hT F).symm
    _ = _ := by rw [Finset.sum_filter]; simp_rw [hf]; exact S.sum_colored_incident σ w b

/-- The port at the unique endpoint of color `b` of an edge. -/
def slotEquiv (b : Bool) : S.Slot b ≃ S.Edge := by
  classical
  apply Equiv.ofBijective (fun x => S.incident σ x.1.1 x.2)
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro e
    by_contra! h
    have hz := S.sum_slots σ b (fun e' => if e' = e then 1 else 0)
    simp [h] at hz
  · simpa using S.sum_slots σ b (fun _ => 1)

def endpoint (b : Bool) (e : S.Edge) : S.Vertex := ((S.slotEquiv σ b).symm e).1.1
def tail := S.endpoint σ true
def head := S.endpoint σ false

@[simp] theorem black_endpoint (b : Bool) (e : S.Edge) : S.black (S.endpoint σ b e) = b :=
  ((S.slotEquiv σ b).symm e).1.property

theorem endpoint_incident (v : S.Vertex) (p : Option Bool) :
    S.endpoint σ (S.black v) (S.incident σ v p) = v := by
  let x : S.Slot (S.black v) := (⟨v, rfl⟩, p)
  exact congrArg (fun y : S.Slot (S.black v) => y.1.1) ((S.slotEquiv σ _).symm_apply_apply x)

theorem incident_iff (v : S.Vertex) (e : S.Edge) :
    S.tail σ e = v ∨ S.head σ e = v ↔ ∃ b : Option Bool, S.incident σ v b = e := by
  have h (b : Bool) : ∃ p, S.incident σ (S.endpoint σ b e) p = e :=
    ⟨((S.slotEquiv σ b).symm e).2, (S.slotEquiv σ b).apply_symm_apply e⟩
  constructor
  · rintro (rfl | rfl)
    · exact h true
    · exact h false
  · rintro ⟨p, rfl⟩
    have he := S.endpoint_incident σ v p
    cases hc : S.black v
    · rw [hc] at he; exact Or.inr he
    · rw [hc] at he; exact Or.inl he

open Classical in
/-- The subset left free by deleting the root and all internal edges. -/
def dataEdges : Finset S.Edge := Finset.univ.image S.data

open Classical in
/-- Summing the labels incident to an endpoint reduces to its three slots. -/
theorem sum_endpoint {A : Type*} [AddCommMonoid A] (b : Bool) (v : S.Vertex) (f : S.Edge → A) :
    (∑ e, if S.endpoint σ b e = v then f e else 0) = if S.black v = b then
      f (S.incident σ v none) + f (S.incident σ v (some false)) + f (S.incident σ v (some true)) else 0 := by
  classical
  let d := S.slotEquiv σ b
  trans ∑ x : S.Slot b, if x.1.val = v then f (S.incident σ x.1.val x.2) else 0
  · rw [← d.sum_comp (fun e => if S.endpoint σ b e = v then f e else 0)]
    apply Finset.sum_congr rfl
    intro x _
    change (if (d.symm (d x)).1.val = v then f (d x) else 0) = _
    rw [d.symm_apply_apply]; rfl
  rw [Fintype.sum_prod_type]
  by_cases hc : S.black v = b
  · rw [if_pos hc]
    let u : {v : S.Vertex // S.black v = b} := ⟨v, hc⟩
    rw [Finset.sum_eq_single u]
    · simp only [u, if_true, Fintype.sum_option, Fintype.sum_bool, add_assoc]
      exact congrArg (fun z => f (S.incident σ v none) + z) (add_comm _ _)
    · intro u' _ h'
      have hne : u'.val ≠ v := fun h => h' (Subtype.ext h)
      simp only [hne, if_false, Finset.sum_const_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  · rw [if_neg hc]
    apply Finset.sum_eq_zero
    intro u _
    have hne : u.val ≠ v := fun h => hc (h ▸ u.property)
    simp only [hne, if_false, Finset.sum_const_zero]

open Classical in
theorem cubicBipartite : ScaleGraph.IsCubicBipartite (S.tail σ) (S.head σ) S.black where
  tail_black := S.black_endpoint σ true
  head_white := S.black_endpoint σ false
  cubic v := by
    classical
    have count (b : Bool) : (Finset.univ.filter (fun e => S.endpoint σ b e = v)).card =
        if S.black v = b then 3 else 0 := by
      have h := S.sum_endpoint σ b v (fun _ => (1 : ℕ))
      simpa only [Finset.sum_boole, Nat.cast_id] using h
    change (Finset.univ.filter (fun e => S.endpoint σ true e = v)).card +
      (Finset.univ.filter (fun e => S.endpoint σ false e = v)).card = 3
    rw [count, count]
    cases S.black v <;> rfl

end IP.WickFlow.Shapes
