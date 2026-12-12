import IP.WickFlowSum
import IP.WickKernelWeight

/-! Regroup the cutoff-difference moment in `IP.tex` by pairs of tree
shapes and by the data assignments belonging to each complete pairing. -/

noncomputable section
open MeasureTheory
open scoped BigOperators Classical
namespace IP.WickFlow
open DecoratedTree

/-- Remove the output-frequency restriction after summing the finite set
of Sobolev coordinates. The same pairing weight counts all contractions
even if several leaves carry equal frequencies. -/
theorem sum_integral_modes_le (α s : ℝ) {M N : ℕ} (hNM : N ≤ M) (n : ℕ)
    (K : Finset Frequency) (t : ℝ) :
    let S := orderDecorations M n \ orderDecorations N n
    ∑ k ∈ K, (sobolevWeight s k)^2 *
      (∫ g, ‖fourierCoefficient α g M n k t - fourierCoefficient α g N n k t‖^2
        ∂fourierProductLaw circularGaussian) ≤
      ∑ u ∈ S, ∑ v ∈ S, (sobolevWeight s u.rootFrequency)^2 *
        ‖coefficient α u.rootFrequency t u‖ * ‖coefficient α u.rootFrequency t v‖ *
        ((u.leafWord.mul v.leafWord.conj).pairingWeight:ℝ) := by
  classical
  intro S
  let b (u v : DecoratedTree) := (sobolevWeight s u.rootFrequency)^2 *
    ‖coefficient α u.rootFrequency t u‖ * ‖coefficient α u.rootFrequency t v‖ *
    ((u.leafWord.mul v.leafWord.conj).pairingWeight:ℝ)
  have hb (u v : DecoratedTree) : 0 ≤ b u v := by dsimp [b]; positivity
  let z (k : Frequency) (u v : DecoratedTree) :=
    coefficient α k t u * star (coefficient α k t v) *
      ((u.leafWord.mul v.leafWord.conj).pairingWeight:ℂ)
  have h (k : Frequency) (u v : DecoratedTree) :
      (sobolevWeight s k)^2 * (z k u v).re ≤ if u.rootFrequency = k then b u v else 0 := by
    by_cases hk : u.rootFrequency = k
    · subst k
      rw [if_pos rfl]
      apply (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (sq_nonneg _)).trans_eq
      simp [z, b, norm_mul, mul_assoc]
    · simp [hk, z, coefficient]
  calc
    _ = ∑ k ∈ K, ∑ u ∈ S, ∑ v ∈ S, (sobolevWeight s k)^2 * (z k u v).re := by
      apply Finset.sum_congr rfl
      intro k _
      rw [integral_fourierCoefficient_sub_sq_eq_decoratedPairings α hNM n k t]
      simp [S, z, Complex.re_sum, Finset.mul_sum]
    _ ≤ ∑ k ∈ K, ∑ u ∈ S, ∑ v ∈ S, if u.rootFrequency = k then b u v else 0 :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => h k u v
    _ ≤ _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro u _
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro v _
      simp only [Finset.sum_ite_eq]
      split_ifs <;> first | exact le_rfl | exact hb u v

private def labels (l : BinaryTree) (u : DecoratedTree) : l.Leaf → Frequency :=
  if h : ∃ f, l.decorate f = u then Classical.choose h else 0

private theorem decorate_labels (l : BinaryTree) (u : DecoratedTree)
    (hs : u.shape = l) (hc : u.localConservation) : l.decorate (labels l u) = u := by
  subst l
  have h := BinaryTree.exists_decorate u hc
  simpa only [labels, dif_pos h] using Classical.choose_spec h

private def pairLabels (l r : BinaryTree) (p : DecoratedTree × DecoratedTree) :
    Leaf l r → Frequency := Sum.elim (labels l p.1) (labels r p.2)

def treePair {l r : BinaryTree} (f : Leaf l r → Frequency) : DecoratedTree × DecoratedTree :=
  (l.decorate (f ∘ Sum.inl), r.decorate (f ∘ Sum.inr))

def leafFamily (l r : BinaryTree) (A : Finset (DecoratedTree × DecoratedTree)) :
    Finset (Leaf l r → Frequency) := A.image (pairLabels l r)

theorem treePair_pairLabels_mem {l r : BinaryTree} {A : Finset (DecoratedTree × DecoratedTree)}
    (hA : ∀ p ∈ A, p.1.shape = l ∧ p.2.shape = r ∧ p.1.localConservation ∧ p.2.localConservation)
    {f : Leaf l r → Frequency} (hf : f ∈ leafFamily l r A) : treePair f ∈ A := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨hl,hr,hc,hd⟩ := hA p hp
  change (l.decorate (labels l p.1), r.decorate (labels r p.2)) ∈ A
  simpa only [decorate_labels _ _ hl hc, decorate_labels _ _ hr hd] using hp

theorem sum_at_shapes_eq_sum_matchedData (l r : BinaryTree) (A : Finset (DecoratedTree × DecoratedTree))
    (hA : ∀ p ∈ A, p.1.shape = l ∧ p.2.shape = r ∧ p.1.localConservation ∧ p.2.localConservation)
    (b : DecoratedTree × DecoratedTree → ℝ) :
    ∑ p ∈ A, b p * ((p.1.leafWord.mul p.2.leafWord.conj).pairingWeight : ℝ) =
      ∑ σ : Pairing l r, ∑ a ∈ matchedData (leafFamily l r A) σ,
        b (treePair (a ∘ dataEdge σ)) := by
  classical
  rw [← sum_pairingWeight_eq_sum_data (leafFamily l r A) (fun f => b (treePair f))]
  have hinv (p) (hp : p ∈ A) : treePair (pairLabels l r p) = p := by
    obtain ⟨hl,hr,hc,hd⟩ := hA p hp
    exact Prod.ext (decorate_labels _ _ hl hc) (decorate_labels _ _ hr hd)
  rw [leafFamily, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro p hp
    change _ = b (treePair (pairLabels l r p)) * (((treePair (pairLabels l r p)).1.leafWord.mul
      (treePair (pairLabels l r p)).2.leafWord.conj).pairingWeight : ℝ)
    rw [hinv p hp]
  · intro p hp q hq he
    exact (hinv p hp).symm.trans ((congrArg treePair he).trans (hinv q hq))

end IP.WickFlow
