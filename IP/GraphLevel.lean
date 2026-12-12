import IP.ScaleComponents
import Mathlib.Tactic

/-! The component boundary and exponent estimates in Appendix `app:flow-count` of `IP.tex`. -/

namespace IP.ScaleGraph

open Finset

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]

/-- Incidences count edge identifiers, so parallel edges contribute separately. -/
structure IsCubicBipartite (tail head : E → V) (black : V → Bool) : Prop where
  tail_black : ∀ e, black (tail e) = true
  head_white : ∀ e, black (head e) = false
  cubic : ∀ v, (univ.filter (fun e => tail e = v)).card +
    (univ.filter (fun e => head e = v)).card = 3

def activeVertices (tail head : E → V) (S : Finset E) : Finset V := S.image tail ∪ S.image head

omit [Fintype V] [DecidableEq E] in
private theorem count_endpoints (f : E → V) (U : Finset V) (P : V → Prop) [DecidablePred P]
    (hf : ∀ v, (univ.filter (fun e => f e = v)).card = if P v then 3 else 0) :
    (univ.filter (fun e => f e ∈ U)).card = 3 * (U.filter P).card := by
  rw [← sum_card_fiberwise_eq_card_filter]
  simp_rw [hf]
  rw [← sum_filter]
  simp [Nat.mul_comm]

open Classical in
omit [DecidableEq E] in
theorem proper_component_bound {tail head : E → V} {black : V → Bool}
    (G : IsCubicBipartite tail head black)
    (connected : ∀ v w, componentMap tail head univ v = componentMap tail head univ w)
    {S : Finset E} (hproper : S ≠ univ) (c : Quotient (componentSetoid tail head S)) :
    let q := componentMap tail head S
    let W := univ.filter (fun v => q v = c)
    let A := S.filter (fun e => q (tail e) = c)
    2 * A.card + 2 ≤ 3 * W.card := by
  classical
  dsimp only
  let q := componentMap tail head S
  let W := univ.filter (fun v => q v = c)
  let A := S.filter (fun e => q (tail e) = c)
  let B := univ.filter (fun e => tail e ∈ W)
  let H := univ.filter (fun e => head e ∈ W)
  change 2 * A.card + 2 ≤ 3 * W.card
  have hB : B.card = 3 * (W.filter (fun v => black v = true)).card := by
    apply count_endpoints
    intro v
    cases hv : black v with
    | false =>
      have h : univ.filter (fun e => tail e = v) = ∅ := filter_eq_empty_iff.mpr fun e _ he =>
        Bool.noConfusion ((G.tail_black e).symm.trans (he ▸ hv))
      simp [h]
    | true =>
      have h : univ.filter (fun e => head e = v) = ∅ := filter_eq_empty_iff.mpr fun e _ he =>
        Bool.noConfusion ((G.head_white e).symm.trans (he ▸ hv))
      simpa [h] using G.cubic v
  have hH : H.card = 3 * (W.filter (fun v => black v ≠ true)).card := by
    apply count_endpoints
    intro v
    cases hv : black v with
    | false =>
      have h : univ.filter (fun e => tail e = v) = ∅ := filter_eq_empty_iff.mpr fun e _ he =>
        Bool.noConfusion ((G.tail_black e).symm.trans (he ▸ hv))
      simpa [h] using G.cubic v
    | true =>
      have h : univ.filter (fun e => head e = v) = ∅ := filter_eq_empty_iff.mpr fun e _ he =>
        Bool.noConfusion ((G.head_white e).symm.trans (he ▸ hv))
      simp [h]
  have memW (v : V) : v ∈ W ↔ q v = c := by simp [W]
  have ab : A ⊆ B := by
    intro e he
    simpa [B, memW] using (mem_filter.mp he).2
  have ah : A ⊆ H := by
    intro e he
    obtain ⟨heS, hq⟩ := mem_filter.mp he
    simpa [H, memW] using (componentMap_edge tail head heS).symm.trans hq
  have proper : ¬ (A = B ∧ A = H) := by
    rintro ⟨hab, hah⟩
    have closed (e : E) : tail e ∈ W ↔ head e ∈ W := by
      have h : e ∈ B ↔ e ∈ H := by rw [← hab, ← hah]
      simpa [B, H] using h
    obtain ⟨v, hv⟩ := Quotient.exists_rep c
    have allW (w : V) : w ∈ W :=
      (iff_of_componentMap_eq tail head (fun e _ => closed e) (connected v w)).mp ((memW v).mpr hv)
    apply hproper
    apply eq_univ_of_forall
    intro e
    have he : e ∈ B := by simpa [B] using allW (tail e)
    exact (mem_filter.mp (hab ▸ he : e ∈ A)).1
  have hab := card_le_card ab
  have hah := card_le_card ah
  have hlt : A.card < B.card ∨ A.card < H.card := by
    by_contra! hn
    exact proper ⟨eq_of_subset_of_card_le ab hn.1, eq_of_subset_of_card_le ah hn.2⟩
  have hpartition := filter_card_add_filter_neg_card_eq_card (s := W) (fun v => black v = true)
  have hwhite : W.filter (fun v => ¬black v = true) = W.filter (fun v => black v ≠ true) := by
    ext v; simp
  rw [hwhite] at hpartition
  omega

omit [Fintype E] [Fintype V] [DecidableEq E] in
private theorem isolated_component {tail head : E → V} {S : Finset E} {v w : V}
    (hv : v ∉ activeVertices tail head S)
    (h : componentMap tail head S v = componentMap tail head S w) : v = w := by
  apply (iff_of_componentMap_eq tail head (P := fun u => v = u) ?_ h).mp rfl
  intro e he
  have ht : v ≠ tail e := fun hv' => hv (hv' ▸ mem_union_left _ (mem_image_of_mem tail he))
  have hh : v ≠ head e := fun hv' => hv (hv' ▸ mem_union_right _ (mem_image_of_mem head he))
  simp [ht, hh]

private theorem sum_fibres {X C : Type*} [Fintype C] [DecidableEq C]
    (s : Finset X) (f : X → C) : ∑ c, (s.filter (fun x => f x = c)).card = s.card := by
  simpa using sum_card_fiberwise_eq_card_filter s univ f

omit [DecidableEq E] in
/-- Proper edge subsets in a connected cubic bipartite multigraph have at most one
independent cycle for every two active vertices. -/
theorem twice_cycleRank_le_active {tail head : E → V} {black : V → Bool}
    (G : IsCubicBipartite tail head black)
    (connected : ∀ v w, componentMap tail head univ v = componentMap tail head univ w)
    {S : Finset E} (hproper : S ≠ univ) :
    2 * cycleRank tail head S ≤ (activeVertices tail head S).card := by
  classical
  let C := Quotient (componentSetoid tail head S)
  letI : Fintype C := Fintype.ofFinite C
  let q : V → C := componentMap tail head S
  let active := activeVertices tail head S
  let W := fun c : C => univ.filter (fun v => q v = c)
  let A := fun c : C => S.filter (fun e => q (tail e) = c)
  let I := fun c : C => active.filter (fun v => q v = c)
  have localBound (c : C) : 2 * (A c).card + 2 ≤ 2 * (W c).card + (I c).card := by
    by_cases h : W c ⊆ active
    · have hi : I c = W c := by
        ext v
        simp only [I, W, mem_filter, mem_univ, true_and]
        exact ⟨And.right, fun hv => ⟨h (by simpa [W] using hv), hv⟩⟩
      rw [hi]
      have hb : 2 * (A c).card + 2 ≤ 3 * (W c).card := proper_component_bound G connected hproper c
      omega
    · obtain ⟨v, hvW, hv⟩ := not_subset.mp h
      have hq : q v = c := (mem_filter.mp hvW).2
      have hw : W c = {v} := by
        ext w
        simp only [W, mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun h' => (isolated_component hv (hq.trans h'.symm)).symm, fun h' => h' ▸ hq⟩
      have ha : A c = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro e he h'
        have ht := isolated_component hv (hq.trans h'.symm)
        exact hv (ht ▸ mem_union_left _ (mem_image_of_mem tail he))
      simp [ha, hw]
  have hall := sum_le_sum (s := (univ : Finset C)) (fun c _ => localBound c)
  simp only [sum_add_distrib, ← mul_sum] at hall
  have ea : ∑ c, (A c).card = S.card := sum_fibres S (fun e => q (tail e))
  have vi : ∑ c, (I c).card = active.card := sum_fibres active q
  have vw : ∑ c, (W c).card = Fintype.card V := sum_fibres univ q
  rw [ea, vi, vw] at hall
  simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at hall
  change 2 * (S.card + Nat.card C - Fintype.card V) ≤ active.card
  rw [Nat.card_eq_fintype_card]
  omega

omit [DecidableEq E] in
theorem twice_card_edges_eq {tail head : E → V} {black : V → Bool}
    (G : IsCubicBipartite tail head black) : 2 * Fintype.card E = 3 * Fintype.card V := by
  classical
  have h := Finset.sum_congr (rfl : (univ : Finset V) = univ) (fun v _ => G.cubic v)
  rw [sum_add_distrib, sum_fibres, sum_fibres] at h
  simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at h
  omega

omit [DecidableEq E] in
theorem activeVertices_univ {tail head : E → V} {black : V → Bool}
    (G : IsCubicBipartite tail head black) : activeVertices tail head univ = univ := by
  classical
  apply eq_univ_of_forall
  intro v
  by_contra h
  have ht : univ.filter (fun e => tail e = v) = ∅ := filter_eq_empty_iff.mpr fun e he hv =>
    h (mem_union_left _ (mem_image.mpr ⟨e, he, hv⟩))
  have hh : univ.filter (fun e => head e = v) = ∅ := filter_eq_empty_iff.mpr fun e he hv =>
    h (mem_union_right _ (mem_image.mpr ⟨e, he, hv⟩))
  simpa [ht, hh] using G.cubic v

omit [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V] in
theorem component_card_of_connected (tail head : E → V) {S : Finset E} (v₀ : V)
    (connected : ∀ v w, componentMap tail head S v = componentMap tail head S w) :
    Nat.card (Quotient (componentSetoid tail head S)) = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨componentMap tail head S v₀, ?_⟩
  intro c
  exact Quotient.inductionOn c (fun w => connected w v₀)

/-- The appendix exponent of every nonempty edge level is at most `-min 1 γ`.
`forest` is the acyclicity of the complement of the data edges. -/
theorem level_exponent_le {tail head : E → V} {black : V → Bool}
    (G : IsCubicBipartite tail head black)
    (connected : ∀ v w, componentMap tail head univ v = componentMap tail head univ w)
    (D : Finset E) (e₀ : E) (two_data : 2 ≤ D.card)
    (forest : ∀ S ⊆ Dᶜ, cycleRank tail head S = 0)
    {γ s : ℝ} (hg : 0 < γ) (hs : s ≤ 0) (hsg : 2 + 2*s < γ)
    {S : Finset E} (hne : S.Nonempty) :
    2 * (cycleRank tail head S : ℝ) - (activeVertices tail head S).card -
      γ * (S ∩ D).card + (if e₀ ∈ S then 2*s else 0) ≤ -min 1 γ := by
  classical
  have hmin₁ : min (1 : ℝ) γ ≤ 1 := min_le_left ..
  have hminγ : min (1 : ℝ) γ ≤ γ := min_le_right ..
  by_cases hfull : S = univ
  · subst S
    have hcomp := component_card_of_connected tail head (tail e₀) connected
    have hve := twice_card_edges_eq G
    have hle : 2 * cycleRank tail head univ ≤ Fintype.card V + 2 := by
      simp only [cycleRank, card_univ, hcomp]
      omega
    have hle' : 2 * (cycleRank tail head univ : ℝ) ≤ Fintype.card V + 2 := by exact_mod_cast hle
    have hd : (2 : ℝ) ≤ D.card := by exact_mod_cast two_data
    simp only [activeVertices_univ G, card_univ, univ_inter, mem_univ, if_true]
    nlinarith [mul_nonneg hg.le (sub_nonneg.mpr hd)]
  · have hroot : (if e₀ ∈ S then 2*s else 0) ≤ 0 := by split <;> linarith
    by_cases hd : (S ∩ D).Nonempty
    · have hbound : 2 * (cycleRank tail head S : ℝ) ≤ (activeVertices tail head S).card := by
        exact_mod_cast twice_cycleRank_le_active G connected hfull
      have hd' : (1 : ℝ) ≤ (S ∩ D).card := by
        exact_mod_cast (Nat.succ_le_of_lt (card_pos.mpr hd))
      nlinarith [mul_nonneg hg.le (sub_nonneg.mpr hd')]
    · have hsub : S ⊆ Dᶜ := fun e he => mem_compl.mpr fun hed => hd ⟨e, mem_inter.mpr ⟨he, hed⟩⟩
      obtain ⟨e, he⟩ := hne
      have hv : (activeVertices tail head S).Nonempty := ⟨tail e, mem_union_left _ (mem_image_of_mem tail he)⟩
      have hv' : (1 : ℝ) ≤ (activeVertices tail head S).card := by
        exact_mod_cast (Nat.succ_le_of_lt (card_pos.mpr hv))
      rw [forest S hsub, not_nonempty_iff_eq_empty.mp hd]
      simp only [card_empty, Nat.cast_zero, mul_zero, zero_sub, sub_zero]
      linarith

end IP.ScaleGraph
