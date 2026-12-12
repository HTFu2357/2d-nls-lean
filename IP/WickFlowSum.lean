import IP.WickFlow

/-! Reindex a finite Wick sum at two fixed tree shapes by a matching
and one lattice frequency on each matched data edge. -/

noncomputable section
open scoped BigOperators Classical
namespace IP.WickFlow
variable {l r : BinaryTree}

def readData (f : Leaf l r → Frequency) (i : End l r true) : Frequency :=
  f ((ends l r true).get i)

/-- The data assignments that occur in a finite family of joint leaf
decorations for a given pairing. The family may impose both cutoff masks. -/
def matchedData (F : Finset (Leaf l r → Frequency)) (σ : Pairing l r) :
    Finset (End l r true → Frequency) :=
  (F.filter (Compatible σ)).image readData

theorem mem_matchedData (F : Finset (Leaf l r → Frequency)) (σ : Pairing l r)
    (a : End l r true → Frequency) :
    a ∈ matchedData F σ ↔ (a ∘ dataEdge σ) ∈ F := by
  constructor
  · intro h
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hf, hc⟩ := Finset.mem_filter.mp hf
    have he : readData f ∘ dataEdge σ = f :=
      congrArg Subtype.val ((dataEquiv σ).apply_symm_apply ⟨f,hc⟩)
    rwa [he]
  · intro hf
    exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨hf, ((dataEquiv σ) a).property⟩,
      (dataEquiv σ).symm_apply_apply a⟩

theorem sum_pairingWeight_eq_sum_data (F : Finset (Leaf l r → Frequency))
    (w : (Leaf l r → Frequency) → ℝ) :
    ∑ f ∈ F, w f * (((l.decorate (f ∘ Sum.inl)).leafWord.mul
      (r.decorate (f ∘ Sum.inr)).leafWord.conj).pairingWeight : ℝ) =
      ∑ σ : Pairing l r, ∑ a ∈ matchedData F σ, w (a ∘ dataEdge σ) := by
  classical
  calc
    _ = ∑ f ∈ F, ∑ σ : Pairing l r, if Compatible σ f then w f else 0 := by
      apply Finset.sum_congr rfl
      intro f _
      rw [pairingWeight_eq_shape_count, ← Finset.sum_filter]
      simp [Nat.card_eq_fintype_card, Fintype.card_subtype, mul_comm]
    _ = ∑ σ : Pairing l r, ∑ f ∈ F.filter (Compatible σ), w f := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro σ _
      symm
      rw [matchedData, Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro f hf
        exact congrArg w (congrArg Subtype.val
          ((dataEquiv σ).apply_symm_apply ⟨f,(Finset.mem_filter.mp hf).2⟩))
      · intro f hf g hg h
        have hf' := (Finset.mem_filter.mp hf).2
        have hg' := (Finset.mem_filter.mp hg).2
        exact congrArg Subtype.val ((dataEquiv σ).symm.injective
          (show (dataEquiv σ).symm ⟨f,hf'⟩ = (dataEquiv σ).symm ⟨g,hg'⟩ from h))

end IP.WickFlow
