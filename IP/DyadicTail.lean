import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic

/-!
# From dyadic blocks to all cutoff radii

Step 4 in the proof of `t:conv` in `IP.tex` uses a power bound on each block
`N ≤ M ≤ 2N`. Chaining the blocks costs the factor `1 / (1 - 2 ^ (-θ))`.
-/

namespace IP

open Filter
open scoped Topology

variable {E : Type*} [PseudoMetricSpace E]

/-- A block estimate starting at each positive integer bounds arbitrary pairs
of positive cutoffs by the sum of the geometric series. -/
theorem dist_le_of_dyadic_block (u : ℕ → E) {C θ : ℝ} (hC : 0 ≤ C) (hθ : 0 < θ)
    (hblock : ∀ N M : ℕ, 1 ≤ N → N ≤ M → M ≤ 2 * N →
      dist (u N) (u M) ≤ C * (N : ℝ) ^ (-θ)) {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    dist (u N) (u M) ≤ C / (1 - (2 : ℝ) ^ (-θ)) * (N : ℝ) ^ (-θ) := by
  let r := (2 : ℝ) ^ (-θ)
  let K := C / (1 - r)
  have hr : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hθ)
  have hK : 0 ≤ K := div_nonneg hC (sub_nonneg.mpr hr1.le)
  have heq : K * (1 - r) = C := div_mul_cancel₀ C (sub_ne_zero.mpr hr1.ne')
  have hsum : C + K * r = K := by linarith
  have hCK : C ≤ K := by linarith [mul_nonneg hK hr]
  have aux (j : ℕ) : ∀ A B : ℕ, 1 ≤ A → A ≤ B → B ≤ 2 ^ j * A →
      dist (u A) (u B) ≤ K * (A : ℝ) ^ (-θ) := by
    induction j with
    | zero =>
      intro A B _ hAB hBA
      have he : A = B := le_antisymm hAB (by simpa using hBA)
      rw [he, dist_self]
      exact mul_nonneg hK (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    | succ j ih =>
      intro A B hA hAB hBA
      by_cases hlast : B ≤ 2 * A
      · exact (hblock A B hA hAB hlast).trans
          (mul_le_mul_of_nonneg_right hCK (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      have hmid := hblock A (2 * A) hA (by omega) le_rfl
      have hrest := ih (2 * A) B (by omega) (by omega)
        (by simpa only [pow_succ, Nat.mul_assoc] using hBA)
      calc
        dist (u A) (u B) ≤ dist (u A) (u (2 * A)) + dist (u (2 * A)) (u B) :=
          dist_triangle _ _ _
        _ ≤ C * (A : ℝ) ^ (-θ) + K * ((2 * A : ℕ) : ℝ) ^ (-θ) := add_le_add hmid hrest
        _ = (C + K * r) * (A : ℝ) ^ (-θ) := by
          simp only [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
            (Nat.cast_nonneg A), r]
          ring
        _ = K * (A : ℝ) ^ (-θ) := by rw [hsum]
  have hm : M < 2 ^ M := Nat.lt_two_pow_self
  exact aux M N M hN hNM (hm.le.trans
    (by simpa using Nat.mul_le_mul_left (2 ^ M) hN))

/-- All positive cutoffs converge, and the two-cutoff rate persists at the limit. -/
theorem tendsto_of_dyadic_block [CompleteSpace E] (u : ℕ → E) {C θ : ℝ}
    (hC : 0 ≤ C) (hθ : 0 < θ)
    (hblock : ∀ N M : ℕ, 1 ≤ N → N ≤ M → M ≤ 2 * N →
      dist (u N) (u M) ≤ C * (N : ℝ) ^ (-θ)) :
    ∃ v : E, Tendsto u atTop (𝓝 v) ∧ ∀ N : ℕ, 1 ≤ N →
      dist (u N) v ≤ C / (1 - (2 : ℝ) ^ (-θ)) * (N : ℝ) ^ (-θ) := by
  let K := C / (1 - (2 : ℝ) ^ (-θ))
  have htail (N M : ℕ) (hN : 1 ≤ N) (hNM : N ≤ M) :=
    dist_le_of_dyadic_block u hC hθ hblock hN hNM
  have hz : Tendsto (fun n : ℕ => K * (n : ℝ) ^ (-θ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_rpow_neg_atTop hθ).comp tendsto_natCast_atTop_atTop).const_mul K
  have hc : CauchySeq (fun n : ℕ => u (n + 1)) :=
    cauchySeq_of_le_tendsto_0' (fun n : ℕ => K * ((n + 1 : ℕ) : ℝ) ^ (-θ))
      (fun n m hnm => htail (n + 1) (m + 1) (by omega) (by omega))
      (hz.comp (tendsto_add_atTop_nat 1))
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  have hlim : Tendsto u atTop (𝓝 v) := (tendsto_add_atTop_iff_nat 1).mp hv
  refine ⟨v, hlim, fun N hN => ?_⟩
  exact le_of_tendsto (tendsto_const_nhds.dist hlim)
    ((eventually_ge_atTop N).mono fun M hM => htail N M hN hM)

end IP
