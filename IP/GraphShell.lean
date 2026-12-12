import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! Summation over the dyadic edge scales in the spanning-tree proof of Lemma
`l:graph-tail` in `IP.tex`. All constants are independent of the cutoff. -/

noncomputable section
open scoped BigOperators
namespace IP.ScaleGraph

variable {E X : Type*} [Fintype E]

def maxScale (σ : E → ℕ) : ℕ := Finset.univ.sup σ

theorem le_maxScale (σ : E → ℕ) (e : E) : σ e ≤ maxScale σ :=
  Finset.le_sup (Finset.mem_univ e)

theorem card_maxScale_filter_le (A : Finset (E → ℕ)) (J : ℕ) :
    (A.filter (fun σ => maxScale σ = J)).card ≤ (J+1) ^ Fintype.card E := by
  classical
  calc
    _ ≤ (Fintype.piFinset (fun _ : E => Finset.range (J+1))).card := by
      apply Finset.card_le_card
      intro σ hσ
      apply Fintype.mem_piFinset.mpr
      intro e
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((le_maxScale σ e).trans_eq (Finset.mem_filter.mp hσ).2))
    _ = _ := by simp

private theorem summable_shell_majorant (d : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun j : ℕ => ((j+1 : ℕ) : ℝ)^d * (2:ℝ)^((-c/4)*(j:ℝ))) := by
  let r : ℝ := (2:ℝ)^(-c/4)
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr0.le]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h := (summable_nat_add_iff 1).mpr (summable_pow_mul_geometric_of_norm_lt_one d hr)
  convert h.mul_right r⁻¹ using 1
  funext j
  dsimp
  rw [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), pow_succ]
  change _ * r^j = _ * (r^j * r) * r⁻¹
  field_simp
  ring

def shellConstant (d : ℕ) (c : ℝ) : ℝ :=
  ∑' j : ℕ, ((j+1 : ℕ) : ℝ)^d * (2:ℝ)^((-c/4)*(j:ℝ))

/-- A gain of c per occupied level pays for all choices of edge scales,
while retaining a moment of order 3c/4 of the largest dyadic radius. -/
theorem sum_weight_mul_scale_le [DecidableEq E] (F : Finset X) (scale : X → E → ℕ)
    (w : X → ℝ) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (h : ∀ σ ∈ F.image scale, ∑ x ∈ F.filter (fun x => scale x = σ), w x ≤
      C * (2:ℝ)^(-c*(maxScale σ : ℝ))) :
    ∑ x ∈ F, w x * (2:ℝ)^((3*c/4)*(maxScale (scale x) : ℝ)) ≤
      C * shellConstant (Fintype.card E) c := by
  classical
  let A := F.image scale
  let B := A.image maxScale
  let g (j : ℕ) := (2:ℝ)^((-c/4)*(j:ℝ))
  have hσ (σ) (hσ : σ ∈ A) :
      ∑ x ∈ F.filter (fun x => scale x = σ), w x * (2:ℝ)^((3*c/4)*(maxScale (scale x) : ℝ))
      ≤ C * g (maxScale σ) := by
    calc
      _ = (∑ x ∈ F.filter (fun x => scale x = σ), w x) * (2:ℝ)^((3*c/4)*(maxScale σ : ℝ)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
      _ ≤ _ := (mul_le_mul_of_nonneg_right (h σ hσ) (by positivity)).trans_eq (by
        rw [mul_assoc, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
        dsimp [g]
        congr 2
        ring)
  calc
    _ = ∑ σ ∈ A, ∑ x ∈ F.filter (fun x => scale x = σ),
          w x * (2:ℝ)^((3*c/4)*(maxScale (scale x) : ℝ)) :=
        (Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem scale hx) _).symm
    _ ≤ ∑ σ ∈ A, C * g (maxScale σ) := Finset.sum_le_sum hσ
    _ = C * ∑ j ∈ B, ((A.filter (fun σ => maxScale σ = j)).card : ℝ) * g j := by
      rw [← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_fiberwise_of_maps_to' (fun σ (hσ : σ ∈ A) =>
        Finset.mem_image_of_mem maxScale hσ) g]
      simp [B]
    _ ≤ C * shellConstant (Fintype.card E) c := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply (Finset.sum_le_sum (g := fun j => ((j+1 : ℕ) : ℝ) ^ Fintype.card E * g j) ?_).trans
      · exact (summable_shell_majorant (Fintype.card E) hc).sum_le_tsum _ (fun _ _ => by positivity)
      · intro j _
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by norm_num) _)
        exact_mod_cast card_maxScale_filter_le A j

/-- Transfer the retained dyadic moment to a tail at a physical radius N.
The input only needs a large edge in each of the flows being summed. -/
theorem sum_high_weight_le [DecidableEq E] (F : Finset X) (scale : X → E → ℕ)
    (w : X → ℝ) {C c N : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hN : 0 < N)
    (hw : ∀ x ∈ F, 0 ≤ w x)
    (hhigh : ∀ x ∈ F, N ≤ (2:ℝ)^(maxScale (scale x)+1))
    (h : ∀ σ ∈ F.image scale, ∑ x ∈ F.filter (fun x => scale x = σ), w x ≤
      C * (2:ℝ)^(-c*(maxScale σ : ℝ))) :
    ∑ x ∈ F, w x ≤
      ((2:ℝ)^(3*c/4) * C * shellConstant (Fintype.card E) c) * N^(-(3*c/4)) := by
  let η := 3*c/4
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hmoment := sum_weight_mul_scale_le F scale w hC hc h
  rw [Real.rpow_neg hN.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hN _)]
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ x ∈ F, w x * ((2:ℝ)^η * (2:ℝ)^(η*(maxScale (scale x) : ℝ))) := by
      apply Finset.sum_le_sum
      intro x hx
      apply mul_le_mul_of_nonneg_left _ (hw x hx)
      calc
        _ ≤ ((2:ℝ)^(maxScale (scale x)+1))^η := Real.rpow_le_rpow hN.le (hhigh x hx) hη
        _ = _ := by
          rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
            ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
          push_cast
          congr 1
          ring
    _ = (2:ℝ)^η * ∑ x ∈ F, w x * (2:ℝ)^(η*(maxScale (scale x) : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hmoment (Real.rpow_nonneg (by norm_num) η)).trans_eq
      (by dsimp [η]; ring)

end IP.ScaleGraph
