import IP.WickPairTail

/-! Summing over all ordered tree shapes of an arbitrary positive order.
The constant may depend on the order, while the exponent depends only on α. -/

noncomputable section
open MeasureTheory
open scoped BigOperators Classical
namespace IP.WickFlow
open DecoratedTree ScaleGraph

def shapePairs (n : ℕ) := BinaryTree.shapes n ×ˢ BinaryTree.shapes n

def slice (F : Finset DecoratedTree) (l r : BinaryTree) :=
  (F ×ˢ F).filter (fun p => (p.1.shape,p.2.shape) = (l,r))

def shapeConstant (α T : ℝ) : BinaryTree × BinaryTree → ℝ
  | (.node a b, .node c d) =>
      let S : Shapes := ⟨a,b,c,d⟩
      (Fintype.card (Pairing S.left S.right):ℝ) * S.graphTailConstant α T
  | _ => 0

theorem sum_slice_le_of_flow (S : Shapes) {α s T t : ℝ} (hα : 0 ≤ α) (hα' : α < 1)
    (hs : s < -α) (ht : |t| ≤ T) {N M n : ℕ} (hN : 1 ≤ N)
    (hgraph : ∀ σ : Pairing S.left S.right,
      ∃ (tail head : S.Edge → S.Vertex) (black : S.Vertex → Bool),
      MomentGraph tail head black S.dataEdges ∧
      (∀ v e, (tail e = v ∨ head e = v) ↔ ∃ b, S.incident σ v b = e) ∧
      (∀ a, IsConserved tail head (S.flow σ a))) :
    let F := orderDecorations M n \ orderDecorations N n
    let A := slice F S.left S.right
    ∑ p ∈ A, pairAmplitude α s t p * ((p.1.leafWord.mul p.2.leafWord.conj).pairingWeight : ℝ) ≤
      shapeConstant α T (S.left,S.right) * (N:ℝ)^(-(3*tailExponent α/4)) := by
  classical
  intro F A
  have hF (u : DecoratedTree) (hu : u ∈ F) :=
    mem_orderDecorations.mp (Finset.mem_sdiff.mp hu).1
  have hA (p) (hp : p ∈ A) :
      p.1.shape = S.left ∧ p.2.shape = S.right ∧ p.1.localConservation ∧ p.2.localConservation := by
    obtain ⟨hpF, hsh⟩ := Finset.mem_filter.mp hp
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp hpF
    exact ⟨congrArg Prod.fst hsh, congrArg Prod.snd hsh, (hF _ hl).2.1, (hF _ hr).2.1⟩
  rw [sum_at_shapes_eq_sum_matchedData _ _ _ hA]
  calc
    _ ≤ ∑ _σ : Pairing S.left S.right,
        S.graphTailConstant α T * (N:ℝ)^(-(3*tailExponent α/4)) := by
      apply Finset.sum_le_sum
      intro σ _
      obtain ⟨tail,head,black,G,hi,hcons⟩ := hgraph σ
      apply S.data_shell_sum_le σ tail head black G hi hcons hα hα' hs ht hN
      intro a ha
      have hp := treePair_pairLabels_mem hA ((mem_matchedData _ _ _).mp ha)
      have hl := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      apply S.exists_high_data σ
      intro hin
      exact (Finset.mem_sdiff.mp hl).2 (mem_orderDecorations.mpr
        ⟨(hF _ hl).1, (hF _ hl).2.1,hin⟩)
    _ = _ := by simp [shapeConstant, mul_assoc]

/-- Finite Fourier Parseval for the second moment of a cutoff difference. -/
private theorem integral_cutoffDifference_norm_sq (α s T : ℝ) (N M n : ℕ)
    (t : Set.Icc (-T) T) :
    (∫ g, ‖cutoffSobolevPath α s T g M n t - cutoffSobolevPath α s T g N n t‖^2
      ∂fourierProductLaw circularGaussian) =
      ∑ k ∈ frequencyBall ((n+1)*M) ∪ frequencyBall ((n+1)*N), (sobolevWeight s k)^2 *
        ∫ g, ‖fourierCoefficient α g M n k t - fourierCoefficient α g N n k t‖^2
          ∂fourierProductLaw circularGaussian := by
  classical
  let S := frequencyBall ((n+1)*M) ∪ frequencyBall ((n+1)*N)
  let f (g : FourierSample) (k : Frequency) :=
    fourierCoefficient α g M n k t - fourierCoefficient α g N n k t
  have hParseval (g : FourierSample) :
      ‖cutoffSobolevPath α s T g M n t - cutoffSobolevPath α s T g N n t‖^2 =
        ∑ k ∈ S, (sobolevWeight s k)^2 * ‖f g k‖^2 := by
    let u := cutoffSobolevPath α s T g M n t - cutoffSobolevPath α s T g N n t
    have he (k : Frequency) : u k = (sobolevWeight s k : ℂ) * f g k := by
      simp only [u, f, lp.coeFn_sub, Pi.sub_apply, cutoffSobolevPath_apply, mul_sub]
    have hz (K : ℕ) (k : Frequency) (hk : k ∉ frequencyBall ((n+1)*K)) :
        fourierCoefficient α g K n k t = 0 := by
      have h : k ∉ (interactionCoefficient α g K n).support :=
        fun h' => hk (support_interactionCoefficient α g K n h')
      simp [fourierCoefficient, Finsupp.not_mem_support_iff.mp h]
    calc
      ‖u‖ ^ 2 = ∑' k, (sobolevWeight s k)^2 * ‖f g k‖^2 := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two, he, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (sobolevWeight_pos _ _)] using
            (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u)
      _ = _ := by
        apply tsum_eq_sum
        intro k hk
        have h : k ∉ frequencyBall ((n+1)*M) ∧ k ∉ frequencyBall ((n+1)*N) := by
          simpa only [S, Finset.mem_union, not_or] using hk
        simp [f, hz _ _ h.1, hz _ _ h.2]
  simp_rw [hParseval]
  have hi (k : Frequency) : Integrable (fun g => ‖f g k‖^2) (fourierProductLaw circularGaussian) :=
    ((memLp_fourierCoefficient α M n k t 2 (by norm_num)).sub
      (memLp_fourierCoefficient α N n k t 2 (by norm_num))).integrable_norm_pow (p := 2) (by decide)
  rw [integral_finset_sum _ (fun k _ => (hi k).const_mul _)]
  simp only [integral_const_mul, S, f]

/-- The Parseval identity and the exact Wick expansion reduce the fixed-time
Sobolev estimate to the graph bound summed over pairs of shapes. -/
theorem fixed_time_bound_of_slices (α s T : ℝ) {M N n : ℕ} (hNM : N ≤ M)
    (t : Set.Icc (-T) T) (B : BinaryTree × BinaryTree → ℝ)
    (hb : ∀ q ∈ shapePairs n,
      ∑ p ∈ slice (orderDecorations M n \ orderDecorations N n) q.1 q.2,
        pairAmplitude α s t p * ((p.1.leafWord.mul p.2.leafWord.conj).pairingWeight : ℝ) ≤ B q) :
    (∫ g, ‖cutoffSobolevPath α s T g M n t - cutoffSobolevPath α s T g N n t‖^2
      ∂fourierProductLaw circularGaussian) ≤ ∑ q ∈ shapePairs n, B q := by
  classical
  let F := orderDecorations M n \ orderDecorations N n
  let K := frequencyBall ((n+1)*M) ∪ frequencyBall ((n+1)*N)
  rw [integral_cutoffDifference_norm_sq]
  apply (sum_integral_modes_le α s hNM n K t).trans
  rw [← Finset.sum_product']
  let w := fun p : DecoratedTree × DecoratedTree =>
    pairAmplitude α s t p * ((p.1.leafWord.mul p.2.leafWord.conj).pairingWeight : ℝ)
  change ∑ p ∈ F ×ˢ F, w p ≤ _
  have hm (u : DecoratedTree) (hu : u ∈ F) : u.shape ∈ BinaryTree.shapes n :=
    (BinaryTree.mem_shapes_iff ..).2 (mem_orderDecorations.mp (Finset.mem_sdiff.mp hu).1).1
  have hp (p) (hp : p ∈ F ×ˢ F) : (p.1.shape,p.2.shape) ∈ shapePairs n :=
    Finset.mem_product.mpr ⟨hm _ (Finset.mem_product.mp hp).1,hm _ (Finset.mem_product.mp hp).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hp w]
  exact Finset.sum_le_sum hb

end IP.WickFlow
