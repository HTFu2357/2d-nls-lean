import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Linarith

/-!
# Summable Sobolev weights on the Fourier lattice

For the linear coefficient in Theorem 1.4 of `IP.tex`, the expected squared
Sobolev norm is a sum over `ℤ × ℤ`. We compare its Euclidean weight with a
product of two convergent one-dimensional series.
-/

namespace IP

private theorem shifted_abs_pos (n : ℤ) : 0 < |(n : ℝ) + 1 / 2| := by
  apply abs_pos.mpr
  by_cases hn : 0 ≤ n
  · have h : (0 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  · have h : n ≤ -1 := by omega
    have h' : (n : ℝ) ≤ -1 := by exact_mod_cast h
    linarith

private theorem shifted_product_le (x y : ℝ) :
    |x + 1 / 2| * |y + 1 / 2| ≤ 1 + x ^ 2 + y ^ 2 := by
  have h := sq_nonneg (|x + 1 / 2| - |y + 1 / 2|)
  rw [sub_sq, sq_abs, sq_abs] at h
  nlinarith [sq_nonneg (x - 1 / 2), sq_nonneg (y - 1 / 2)]

/-- The variance sum of the free random Fourier series is finite for `s < -α`. -/
theorem summable_sobolev_variance {α s : ℝ} (hs : s < -α) :
    Summable (fun k : ℤ × ℤ =>
      (1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ (s - (1 - α))) := by
  let p := 1 - α - s
  have hp : 1 < p := by dsimp [p]; linarith
  let f := fun n : ℤ => 1 / |(n : ℝ) + 1 / 2| ^ p
  have hf : Summable f := (Real.summable_one_div_int_add_rpow (1 / 2) p).2 hp
  have hf₀ : 0 ≤ f := fun n => by dsimp [f]; positivity
  refine Summable.of_nonneg_of_le (fun k => by positivity) ?_ (hf.mul_of_nonneg hf hf₀ hf₀)
  rintro ⟨x, y⟩
  have he : s - (1 - α) = -p := by dsimp [p]; ring
  change (1 + (x : ℝ)^2 + (y : ℝ)^2) ^ (s - (1 - α)) ≤ _ * _
  rw [he]
  calc
    _ ≤ (|(x : ℝ) + 1/2| * |(y : ℝ) + 1/2|) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos
        (mul_pos (shifted_abs_pos x) (shifted_abs_pos y)) (shifted_product_le _ _) (by linarith)
    _ = f x * f y := by
      simp only [f, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
        Real.rpow_neg (abs_nonneg _), one_div]

end IP
