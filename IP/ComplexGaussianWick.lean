import IP.GaussianMoments
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

/-!
# Mixed moments of a single normalized complex Gaussian

In the one-site step of Lemma `l:Gaussian-pair` of `IP.tex`, integration in
the angular variable kills unequal exponents. The radial integral at matching
exponents is a Gamma integral.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Real ComplexConjugate

namespace IP

private theorem halfGaussianPDF (x : ℝ) :
    gaussianPDFReal 0 (1 / 2) x = (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2) := by
  unfold gaussianPDFReal
  norm_num
  ring_nf
  field_simp
  ring

/-- The density of the complex law relative to planar Lebesgue measure. -/
theorem integral_circularGaussian_density (f : ℂ → ℂ) :
    (∫ z, f z ∂circularGaussian) =
      (Real.pi : ℂ)⁻¹ * ∫ z : ℂ, (Real.exp (-‖z‖ ^ 2) : ℂ) * f z := by
  let e := Complex.measurableEquivRealProd.symm
  have he : MeasurePreserving e volume volume := Complex.volume_preserving_equiv_real_prod.symm
  let μ := gaussianReal 0 (1 / 2)
  change (∫ z, f z ∂(μ.prod μ).map e) = _
  rw [integral_map_equiv]
  dsimp only [μ]
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 / 2 : NNReal) ≠ 0),
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop (disch := measurability))
    (ae_of_all _ fun z => ENNReal.mul_lt_top (by simp [gaussianPDF]) (by simp [gaussianPDF]))]
  rw [← Measure.volume_eq_prod, ← integral_const_mul, ← he.integral_comp e.measurableEmbedding
    (fun z : ℂ => (Real.pi : ℂ)⁻¹ * ((Real.exp (-‖z‖ ^ 2) : ℂ) * f z))]
  apply integral_congr_ae
  filter_upwards with z
  have hsq : ‖e z‖ ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change z.1 * z.1 + z.2 * z.2 = _
    ring
  have hc : (Real.sqrt Real.pi : ℂ)⁻¹ * (Real.sqrt Real.pi : ℂ)⁻¹ = (Real.pi : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_nonneg]
  change _ = (Real.pi : ℂ)⁻¹ * ((Real.exp (-‖e z‖ ^ 2) : ℂ) * f (e z))
  simp only [ENNReal.toReal_mul, toReal_gaussianPDF, halfGaussianPDF, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_inv, hsq, neg_add_rev, Real.exp_add, ← hc]
  ring

private theorem angular_integral_zero (d : ℤ) (hd : d ≠ 0) :
    (∫ θ in Ioo (-Real.pi) Real.pi, Complex.exp ((d : ℂ) * Complex.I * (θ : ℂ))) = 0 := by
  have hp : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp,
    integral_exp_mul_complex (mul_ne_zero (by exact_mod_cast hd) Complex.I_ne_zero)]
  have h : Complex.exp ((d : ℂ) * Complex.I * (Real.pi : ℂ)) =
      Complex.exp ((d : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ)) := by
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨d, ?_⟩
    push_cast
    ring
  rw [h, sub_self, zero_div]

private theorem polar_monomial (r θ : ℝ) (m n : ℕ) :
    (Complex.polarCoord.symm (r, θ)) ^ m * star (Complex.polarCoord.symm (r, θ)) ^ n =
      (r : ℂ) ^ (m + n) * Complex.exp ((((m : ℤ) - n : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
  have he : Complex.polarCoord.symm (r, θ) =
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    simp [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
  rw [he, star_mul', mul_pow, mul_pow, pow_add]
  change _ * ((conj (r : ℂ)) ^ n * (conj (Complex.exp ((θ : ℂ) * Complex.I))) ^ n) = _
  rw [Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  push_cast
  rw [show ((m : ℂ) - n) * Complex.I * θ = m * ((θ : ℂ) * Complex.I) +
      n * ((θ : ℂ) * -Complex.I) by ring, Complex.exp_add]
  ring

private theorem off_diagonal (m n : ℕ) (hmn : m ≠ n) :
    (∫ z : ℂ, (Real.exp (-‖z‖ ^ 2) : ℂ) * (z ^ m * star z ^ n)) = 0 := by
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  let d : ℤ := (m : ℤ) - n
  let R := fun r : ℝ => (r : ℂ) * (Real.exp (-|r| ^ 2) : ℂ) * (r : ℂ) ^ (m+n)
  let A := fun θ : ℝ => Complex.exp ((d : ℂ) * Complex.I * (θ : ℂ))
  calc
    _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, R p.1 * A p.2 := by
      apply integral_congr_ae
      filter_upwards with p
      rcases p with ⟨r, θ⟩
      dsimp only [R, A, d, Prod.fst, Prod.snd]
      rw [polar_monomial, Complex.norm_polarCoord_symm, Complex.real_smul]
      ring
    _ = (∫ r in Ioi 0, R r) * ∫ θ in Ioo (-Real.pi) Real.pi, A θ := by
      rw [Measure.volume_eq_prod, setIntegral_prod_mul]
    _ = 0 := by rw [angular_integral_zero d (by dsimp [d]; omega), mul_zero]

/-- The one-site moment factor used for a Fourier label of multiplicities `m,n`. -/
theorem integral_pow_mul_star_pow_circularGaussian (m n : ℕ) :
    (∫ z : ℂ, z ^ m * star z ^ n ∂circularGaussian) =
      if m = n then (m.factorial : ℂ) else 0 := by
  rw [integral_circularGaussian_density]
  split_ifs with h
  · subst n
    have hrad := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := ((2*m : ℕ) : ℝ))
      (by norm_num) (by exact lt_of_lt_of_le (by norm_num : (-2 : ℝ) < 0) (Nat.cast_nonneg _))
    have he (z : ℂ) : (Real.exp (-‖z‖ ^ 2) : ℂ) * (z ^ m * star z ^ m) =
        ((‖z‖ ^ (2*m) * Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ) := by
      rw [← mul_pow]
      change _ * ((z * conj z) ^ m) = _
      rw [Complex.mul_conj, ← Complex.sq_norm, pow_mul]
      push_cast
      ring
    simp_rw [he]
    rw [integral_complex_ofReal]
    simp only [Real.rpow_natCast, Real.rpow_two] at hrad
    rw [hrad]
    push_cast
    rw [show ((2 : ℝ) * m + 2) / 2 = m + 1 by ring, Real.Gamma_nat_eq_factorial]
    push_cast
    field_simp [Real.pi_ne_zero]
  · rw [off_diagonal m n h, mul_zero]

end IP
