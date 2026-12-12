import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interpolation of homogeneous polynomials at rotated Gaussian samples

For degree `m`, one of `m+1` orthogonal pairs controls the value at the
first sample by the smaller of its two evaluations. The constant depends
only on the degree.
-/

noncomputable section
namespace IP.HomogeneousRotation

variable {m : ℕ}

def rotationSlope (i : Fin (m+1)) : ℝ := (i.val : ℝ) + 1
def rotationA (i : Fin (m+1)) : ℝ := (Real.sqrt (1 + rotationSlope i ^ 2))⁻¹
def rotationB (i : Fin (m+1)) : ℝ := rotationSlope i * rotationA i

private theorem slope_pos (i : Fin (m+1)) : 0 < rotationSlope i := by
  unfold rotationSlope
  positivity

private theorem rotationA_pos (i : Fin (m+1)) : 0 < rotationA i := by
  unfold rotationA
  positivity

theorem rotation_unit (i : Fin (m+1)) : rotationA i ^ 2 + rotationB i ^ 2 = 1 := by
  have h : 0 < 1 + rotationSlope i ^ 2 := by positivity
  calc
    _ = (1 + rotationSlope i ^ 2) * rotationA i ^ 2 := by
      unfold rotationB
      ring
    _ = 1 := by rw [rotationA, inv_pow, Real.sq_sqrt h.le, mul_inv_cancel₀ h.ne']

private def selectedNode (d : Fin (m+1) → Bool) (i : Fin (m+1)) : ℝ :=
  if d i then rotationSlope i else -(rotationSlope i)⁻¹

private def selectedFirst (d : Fin (m+1) → Bool) (i : Fin (m+1)) : ℝ :=
  if d i then rotationA i else -rotationB i

private def selectedSecond (d : Fin (m+1) → Bool) (i : Fin (m+1)) : ℝ :=
  if d i then rotationB i else rotationA i

private theorem selectedNode_injective (d : Fin (m+1) → Bool) : Function.Injective (selectedNode d) := by
  have hs : Function.Injective (@rotationSlope m) := by
    intro i j h
    apply Fin.ext
    exact_mod_cast add_right_cancel (show (i.val : ℝ) + 1 = j.val + 1 from h)
  intro i j h
  cases hi : d i <;> cases hj : d j <;> simp [selectedNode, hi, hj] at h
  · exact hs h
  · linarith [slope_pos j, inv_pos.mpr (slope_pos i)]
  · linarith [slope_pos i, inv_pos.mpr (slope_pos j)]
  · exact hs h

private theorem selectedFirst_ne (d : Fin (m+1) → Bool) (i : Fin (m+1)) : selectedFirst d i ≠ 0 := by
  cases h : d i <;>
    simp [selectedFirst, h, rotationB, (slope_pos i).ne', (rotationA_pos i).ne']

private theorem selectedSecond_eq (d : Fin (m+1) → Bool) (i : Fin (m+1)) :
    selectedSecond d i = selectedFirst d i * selectedNode d i := by
  cases h : d i <;> simp [selectedSecond, selectedFirst, selectedNode, rotationB, h,
    mul_comm, mul_left_comm, (slope_pos i).ne']

private def rotationMatrix (d : Fin (m+1) → Bool) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
  Matrix.diagonal (fun i => selectedFirst d i ^ m) * Matrix.vandermonde (selectedNode d)

private theorem rotationMatrix_apply (d : Fin (m+1) → Bool) (i j : Fin (m+1)) :
    rotationMatrix d i j = selectedFirst d i ^ (m-j.val) * selectedSecond d i ^ j.val := by
  rw [rotationMatrix, Matrix.diagonal_mul, Matrix.vandermonde_apply, selectedSecond_eq,
    mul_pow, ← mul_assoc, ← pow_add]
  have hj : m-j.val+j.val = m := by omega
  rw [hj]

private theorem rotationMatrix_det (d : Fin (m+1) → Bool) : IsUnit (rotationMatrix d).det := by
  rw [isUnit_iff_ne_zero, rotationMatrix, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (selectedFirst_ne d i))
    (Matrix.det_vandermonde_ne_zero_iff.mpr (selectedNode_injective d))

private def rotationCoeff (d : Fin (m+1) → Bool) (i : Fin (m+1)) : ℝ := (rotationMatrix d)⁻¹ 0 i

private theorem rotation_weights (d : Fin (m+1) → Bool) (j : Fin (m+1)) :
    ∑ i, rotationCoeff d i * rotationMatrix d i j = if 0 = j then 1 else 0 := by
  simpa only [rotationCoeff, Matrix.mul_apply, Matrix.one_apply] using
    congrArg (fun (M : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) => M 0 j)
      (Matrix.nonsing_inv_mul (rotationMatrix d) (rotationMatrix_det d))

def rotationConstant (m : ℕ) : ℝ := 1 + ∑ d : Fin (m+1) → Bool, ∑ i, |rotationCoeff d i|

theorem rotationConstant_pos : 0 < rotationConstant m := by
  unfold rotationConstant
  positivity

private theorem rotationCoeff_sum_le (d : Fin (m+1) → Bool) :
    ∑ i, |rotationCoeff d i| ≤ rotationConstant m := by
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun d : Fin (m+1) → Bool =>
    ∑ i, |rotationCoeff d i|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.mem_univ d)
  unfold rotationConstant
  linarith

theorem exists_rotation_min_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ → ℝ → E) (v : Fin (m+1) → E)
    (hp : ∀ a b : ℝ, p a b = ∑ j : Fin (m+1), (a ^ (m-j.val) * b ^ j.val) • v j) :
    ∃ i : Fin (m+1), ‖p 1 0‖ ≤ rotationConstant m *
      min ‖p (rotationA i) (rotationB i)‖ ‖p (-rotationB i) (rotationA i)‖ := by
  classical
  let f := fun i : Fin (m+1) => ‖p (rotationA i) (rotationB i)‖
  let g := fun i : Fin (m+1) => ‖p (-rotationB i) (rotationA i)‖
  let d : Fin (m+1) → Bool := fun i => decide (f i ≤ g i)
  have hnorm (i : Fin (m+1)) : ‖p (selectedFirst d i) (selectedSecond d i)‖ = min (f i) (g i) := by
    by_cases h : f i ≤ g i
    · simp [selectedFirst, selectedSecond, d, h, min_eq_left h, f]
    · simp [selectedFirst, selectedSecond, d, h, min_eq_right (le_of_not_ge h), g]
  have hzero : p 1 0 = v 0 := by
    rw [hp, Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      have hj' : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [zero_pow hj']
    · simp
  have hinterp : (∑ i, rotationCoeff d i • p (selectedFirst d i) (selectedSecond d i)) =
      p 1 0 := by
    simp_rw [hp (selectedFirst d _) (selectedSecond d _), ← rotationMatrix_apply d,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, hzero]
    simp_rw [← Finset.sum_smul, rotation_weights]
    simp [ite_smul]
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => min (f i) (g i))
    Finset.univ_nonempty
  refine ⟨i, ?_⟩
  change ‖p 1 0‖ ≤ rotationConstant m * min (f i) (g i)
  calc
    ‖p 1 0‖ = ‖∑ j, rotationCoeff d j • p (selectedFirst d j) (selectedSecond d j)‖ := by
      rw [hinterp]
    _ ≤ ∑ j, ‖rotationCoeff d j • p (selectedFirst d j) (selectedSecond d j)‖ := norm_sum_le _ _
    _ ≤ ∑ j, |rotationCoeff d j| * min (f i) (g i) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, Real.norm_eq_abs, hnorm]
      exact mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ _)) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (rotationCoeff_sum_le d) (le_min (norm_nonneg _) (norm_nonneg _))

end IP.HomogeneousRotation
