import IP.TorusPolynomial
import IP.LinearCoefficient
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.NormedSpace.OperatorNorm.Completeness

/-! The inhomogeneous Sobolev space on the torus is the completion of the
spatial trigonometric polynomials for the Fourier norm of §2 of `IP.tex`.
Finite coordinate truncations prove surjectivity of the weighted transform. -/

noncomputable section
open UniformSpace Filter
open scoped Topology ENNReal

namespace IP

/-- Actual trigonometric polynomials on the torus, with the regularity index
recorded in the type so each index can carry its own norm. -/
def SobolevPolynomial (_s : ℝ) := ↥(LinearMap.range trigonometricPolynomialLinear)

instance (s : ℝ) : AddCommGroup (SobolevPolynomial s) :=
  inferInstanceAs (AddCommGroup ↥(LinearMap.range trigonometricPolynomialLinear))

instance (s : ℝ) : Module ℂ (SobolevPolynomial s) :=
  inferInstanceAs (Module ℂ ↥(LinearMap.range trigonometricPolynomialLinear))

/-- The finite coefficients giving a trigonometric polynomial are unique. -/
def trigonometricSynthesis (s : ℝ) : (Frequency →₀ ℂ) ≃ₗ[ℂ] SobolevPolynomial s :=
  LinearEquiv.ofInjective trigonometricPolynomialLinear trigonometricPolynomialLinear_injective

private def weightCoefficients (s : ℝ) : (Frequency →₀ ℂ) →ₗ[ℂ] FourierHilbert :=
  Finsupp.lift FourierHilbert ℂ Frequency (fun k => lp.single 2 k (sobolevWeight s k : ℂ))

private theorem weightCoefficients_apply (s : ℝ) (a : Frequency →₀ ℂ) (k : Frequency) :
    weightCoefficients s a k = (sobolevWeight s k : ℂ) * a k := by
  classical
  simp only [weightCoefficients, Finsupp.lift_apply, Finsupp.sum, ← lp.single_smul,
    lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply, Finset.sum_pi_single]
  split_ifs with h
  · exact mul_comm _ _
  · simp [Finsupp.not_mem_support_iff.mp h]

private def polynomialTransform (s : ℝ) : SobolevPolynomial s →ₗ[ℂ] FourierHilbert :=
  (weightCoefficients s).comp (trigonometricSynthesis s).symm.toLinearMap

private theorem polynomialTransform_injective (s : ℝ) :
    Function.Injective (polynomialTransform s) := by
  intro a b h
  apply (trigonometricSynthesis s).symm.injective
  ext k
  have hk := congrArg (fun z : FourierHilbert => z k) h
  change weightCoefficients s _ k = weightCoefficients s _ k at hk
  simp only [weightCoefficients_apply] at hk
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (sobolevWeight_pos s k).ne') hk

instance (s : ℝ) : NormedAddCommGroup (SobolevPolynomial s) :=
  NormedAddCommGroup.induced _ _ (polynomialTransform s) (polynomialTransform_injective s)

instance (s : ℝ) : NormedSpace ℂ (SobolevPolynomial s) :=
  NormedSpace.induced ℂ _ _ (polynomialTransform s)

/-- The completion of the spatial trigonometric polynomials in the
inhomogeneous Sobolev norm. -/
abbrev TorusSobolev (s : ℝ) := Completion (SobolevPolynomial s)

private def polynomialIsometry (s : ℝ) : SobolevPolynomial s →ₗᵢ[ℂ] FourierHilbert :=
  { polynomialTransform s with norm_map' := fun _ => rfl }

/-- The spatial polynomial with raw Fourier coefficients `a` as an element of
the Sobolev completion. -/
def sobolevPolynomial (s : ℝ) (a : Frequency →₀ ℂ) : TorusSobolev s :=
  (trigonometricSynthesis s a : SobolevPolynomial s)

private def completedTransform (s : ℝ) : TorusSobolev s →L[ℂ] FourierHilbert :=
  (polynomialIsometry s).toContinuousLinearMap.extend Completion.toComplL
    Completion.denseRange_coe (Completion.isUniformInducing_coe _)

private theorem completedTransform_coe (s : ℝ) (x : SobolevPolynomial s) :
    completedTransform s (x : TorusSobolev s) = polynomialTransform s x :=
  ContinuousLinearMap.extend_eq _ _ _ _ _

private def completedIsometry (s : ℝ) : TorusSobolev s →ₗᵢ[ℂ] FourierHilbert :=
  { (completedTransform s).toLinearMap with
    norm_map' := fun x => Completion.induction_on x
      (isClosed_eq (completedTransform s).continuous.norm continuous_norm)
      (fun x => by
        change ‖completedTransform s (x : TorusSobolev s)‖ = _
        rw [completedTransform_coe, Completion.norm_coe]
        rfl) }

private theorem completedIsometry_polynomial (s : ℝ) (a : Frequency →₀ ℂ) :
    completedIsometry s (sobolevPolynomial s a) = weightCoefficients s a := by
  change completedTransform s ((trigonometricSynthesis s a : SobolevPolynomial s) : TorusSobolev s) = _
  rw [completedTransform_coe]
  change weightCoefficients s ((trigonometricSynthesis s).symm (trigonometricSynthesis s a)) = _
  rw [LinearEquiv.symm_apply_apply]

private theorem completedIsometry_surjective (s : ℝ) : Function.Surjective (completedIsometry s) := by
  classical
  intro u
  apply (completedIsometry s).isometry.isClosedEmbedding.isClosed_range.mem_of_tendsto
    (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) u)
  apply Filter.Eventually.of_forall
  intro S
  change ∑ k ∈ S, lp.single 2 k (u k) ∈ LinearMap.range (completedIsometry s).toLinearMap
  apply Submodule.sum_mem
  intro k _
  let w : ℂ := sobolevWeight s k
  have hw : w ≠ 0 := Complex.ofReal_ne_zero.mpr (sobolevWeight_pos s k).ne'
  refine ⟨sobolevPolynomial s (Finsupp.single k (u k / w)), ?_⟩
  change completedIsometry s _ = _
  rw [completedIsometry_polynomial]
  ext j
  rw [weightCoefficients_apply]
  by_cases hj : j = k
  · subst j
    rw [Finsupp.single_eq_same, lp.single_apply_self]
    change w * (u k / w) = u k
    field_simp
  · rw [Finsupp.single_eq_of_ne (Ne.symm hj), mul_zero, lp.single_apply_ne _ _ _ hj]

/-- The weighted Fourier transform from the spatial Sobolev completion onto
complex ℓ². Its inverse is Sobolev Fourier synthesis. -/
def sobolevFourierIso (s : ℝ) : TorusSobolev s ≃ₗᵢ[ℂ] FourierHilbert :=
  LinearIsometryEquiv.ofSurjective (completedIsometry s) (completedIsometry_surjective s)

theorem sobolevFourierIso_polynomial_apply (s : ℝ) (a : Frequency →₀ ℂ) (k : Frequency) :
    sobolevFourierIso s (sobolevPolynomial s a) k = (sobolevWeight s k : ℂ) * a k := by
  change completedIsometry s (sobolevPolynomial s a) k = _
  rw [completedIsometry_polynomial, weightCoefficients_apply]

/-- The norm on the dense spatial polynomials is the weighted square sum
of the normalized Fourier integrals in §2 of the manuscript. -/
theorem norm_sq_sobolevPolynomial (s : ℝ) (a : Frequency →₀ ℂ) :
    ‖sobolevPolynomial s a‖ ^ 2 =
      ∑' k, sobolevWeight s k ^ 2 * ‖spatialFourierCoeff (trigonometricPolynomial a) k‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (sobolevFourierIso s (sobolevPolynomial s a))
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
    sobolevFourierIso_polynomial_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (sobolevWeight_pos s _), mul_pow, spatialFourierCoeff_trigonometricPolynomial] using h

end IP
