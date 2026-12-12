import IP.GraphTail
import IP.WickVertexProduct
import IP.WickSecondMomentGraph

/-! The graph-tail estimate applied to the Fourier coefficients of one
pair of nontrivial trees in the second moment of a cutoff difference. -/

noncomputable section
open scoped Classical BigOperators
namespace IP.WickFlow
open DecoratedTree ScaleGraph

def pairAmplitude (α s t : ℝ) (p : DecoratedTree × DecoratedTree) : ℝ :=
  (sobolevWeight s p.1.rootFrequency)^2 * ‖coefficient α p.1.rootFrequency t p.1‖ *
    ‖coefficient α p.1.rootFrequency t p.2‖

namespace Shapes
variable (S : Shapes) (σ : Pairing S.left S.right)

def timeFactor (T : ℝ) : ℝ :=
  kernelTimeConstant T^S.left.internalCount * kernelTimeConstant T^S.right.internalCount

theorem timeFactor_nonneg {T : ℝ} (hT : 0 ≤ T) : 0 ≤ S.timeFactor T := by
  unfold timeFactor kernelTimeConstant
  positivity

theorem pairAmplitude_le (tail head : S.Edge → S.Vertex)
    (hi : ∀ v e, (tail e = v ∨ head e = v) ↔ ∃ b, S.incident σ v b = e)
    (α s : ℝ) {t T : ℝ} (ht : |t| ≤ T) (a : S.Data → Frequency) :
    pairAmplitude α s t (treePair (a ∘ dataEdge σ)) ≤ S.timeFactor T *
      graphWeight tail head S.dataEdges S.output (gamma α) s (S.flow σ a) := by
  let u := S.left.decorate (S.leftLabels σ a)
  let v := S.right.decorate (S.rightLabels σ a)
  have hu := norm_coefficient_le_vertexProduct α u.rootFrequency u ht
  have hv := norm_coefficient_le_vertexProduct α u.rootFrequency v ht
  rw [S.paired_graphWeight σ a tail head hi]
  unfold pairAmplitude
  change (sobolevWeight s u.rootFrequency)^2 * _ * _ ≤ S.timeFactor T *
    ((sobolevWeight s u.rootFrequency)^2 * (u.dataWeight α * v.dataWeight α) *
      (u.inverseVertexProduct * v.inverseVertexProduct))
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu))
    (sq_nonneg _)).trans_eq
  have hul : u.shape = S.left := BinaryTree.shape_decorate .. 
  have hvr : v.shape = S.right := BinaryTree.shape_decorate ..
  rw [hul, hvr, timeFactor]
  ring

def graphTailConstant (α T : ℝ) : ℝ :=
  S.timeFactor T * ((2:ℝ)^(3*tailExponent α/4) * (25:ℝ)^Fintype.card S.Edge *
    shellConstant (Fintype.card S.Edge) (tailExponent α))

theorem data_shell_sum_le (tail head : S.Edge → S.Vertex) (black : S.Vertex → Bool)
    (G : MomentGraph tail head black S.dataEdges)
    (hi : ∀ v e, (tail e = v ∨ head e = v) ↔ ∃ b, S.incident σ v b = e)
    (hcons : ∀ a, IsConserved tail head (S.flow σ a))
    {α s t T : ℝ} (hα : 0 ≤ α) (hα' : α < 1) (hs : s < -α) (ht : |t| ≤ T)
    {N : ℕ} (hN : 1 ≤ N) (A : Finset (S.Data → Frequency))
    (hh : ∀ a ∈ A, ∃ i, a i ∉ frequencyBall N) :
    ∑ a ∈ A, pairAmplitude α s t (treePair (a ∘ dataEdge σ)) ≤
      S.graphTailConstant α T * (N:ℝ)^(-(3*tailExponent α/4)) := by
  classical
  let F := A.image (S.flow σ)
  have hP (k) (hk : k ∈ F) : IsConserved tail head k := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hk
    exact hcons a
  have hh' (k) (hk : k ∈ F) : ∃ e ∈ S.dataEdges, (N:ℝ)^2 < frequencySq (k e) := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨i,hi⟩ := hh a ha
    exact ⟨S.data i, Finset.mem_image_of_mem _ (Finset.mem_univ _), lt_of_not_ge
      (fun h => hi (mem_frequencyBall.mpr h))⟩
  have hg := gamma_pos hα hα'
  have hs' : s ≤ 0 := by linarith
  have hsg : 2+2*s < gamma α := by unfold gamma; linarith
  have h := (G.dyadicFlowBound S.output hg hs' hsg).sum_tail_le hg.le hs'
    (tailExponent_pos hα hα') hN F hP hh'
  calc
    _ ≤ ∑ a ∈ A, S.timeFactor T * graphWeight tail head S.dataEdges S.output (gamma α) s (S.flow σ a) :=
      Finset.sum_le_sum fun a _ => S.pairAmplitude_le σ tail head hi α s ht a
    _ = S.timeFactor T * ∑ k ∈ F, graphWeight tail head S.dataEdges S.output (gamma α) s k := by
      rw [← Finset.mul_sum, Finset.sum_image]
      intro a _ b _ h
      exact funext fun i => congrFun h (S.data i)
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (S.timeFactor_nonneg ((abs_nonneg t).trans ht))).trans_eq
      (by unfold graphTailConstant tailExponent; ring)

end Shapes
end IP.WickFlow
