import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Parameters used by the graph-tail estimate

The manuscript fixes `0 ≤ α < 1`, sets `γ = 2 - 2α`, and uses
`c = min 1 γ`.  These elementary inequalities are separated from the
probabilistic and lattice-sum arguments so that later modules can use them
without repeating the parameter bookkeeping.
-/

namespace IP

def gamma (alpha : ℝ) : ℝ := 2 - 2 * alpha

def tailExponent (alpha : ℝ) : ℝ := min 1 (gamma alpha)

theorem gamma_pos {alpha : ℝ} (_hα₀ : 0 ≤ alpha) (hα₁ : alpha < 1) :
    0 < gamma alpha := by
  dsimp [gamma]
  linarith

theorem tailExponent_pos {alpha : ℝ} (hα₀ : 0 ≤ alpha) (hα₁ : alpha < 1) :
    0 < tailExponent alpha := by
  dsimp [tailExponent]
  exact lt_min (by norm_num) (gamma_pos hα₀ hα₁)

theorem tailExponent_le_one {alpha : ℝ} : tailExponent alpha ≤ 1 := by
  exact min_le_left _ _

end IP
