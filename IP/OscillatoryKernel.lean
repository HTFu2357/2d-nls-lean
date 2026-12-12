import IP.FourierCoefficients
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Linarith

/-!
# Oscillatory time slices

This is the one-dimensional interval estimate used for
`e:parity-slice` in `IP.tex`. The time integral is oriented, so either time
direction is allowed and the signed vertex phase may vanish.
-/

namespace IP

open MeasureTheory

noncomputable def oscillatoryIntegral (σ a b : ℝ) : ℂ :=
  ∫ t in a..b, Complex.exp ((σ : ℂ) * Complex.I * (t : ℂ))

private theorem norm_phase_exp (σ t : ℝ) :
    ‖Complex.exp ((σ : ℂ) * Complex.I * (t : ℂ))‖ = 1 := by
  simp [Complex.norm_exp, Complex.mul_re]

theorem norm_oscillatoryIntegral_le_length (σ a b : ℝ) :
    ‖oscillatoryIntegral σ a b‖ ≤ |b - a| := by
  simpa only [oscillatoryIntegral, one_mul] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (fun t _ => (norm_phase_exp σ t).le))

theorem norm_oscillatoryIntegral_le_inv {σ : ℝ} (hσ : σ ≠ 0) (a b : ℝ) :
    ‖oscillatoryIntegral σ a b‖ ≤ 2 / |σ| := by
  have hc : (σ : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hσ) Complex.I_ne_zero
  rw [oscillatoryIntegral, integral_exp_mul_complex hc, norm_div, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  apply div_le_div_of_nonneg_right _ (abs_nonneg σ)
  calc
    _ ≤ _ := norm_sub_le _ _
    _ = 2 := by rw [norm_phase_exp, norm_phase_exp]; norm_num

/-- Uniform single-vertex decay. This only needs a bound for the interval's length. -/
theorem norm_oscillatoryIntegral_le {σ a b T : ℝ} (hT : |b - a| ≤ T) :
    ‖oscillatoryIntegral σ a b‖ ≤ (T + 2) / (1 + |σ|) := by
  have hlen := (norm_oscillatoryIntegral_le_length σ a b).trans hT
  have hosc : ‖oscillatoryIntegral σ a b‖ * |σ| ≤ 2 := by
    by_cases hz : σ = 0
    · simp [hz]
    · exact (le_div_iff₀ (abs_pos.mpr hz)).mp (norm_oscillatoryIntegral_le_inv hz a b)
  apply (le_div_iff₀ (by positivity : 0 < 1 + |σ|)).mpr
  linarith

end IP
