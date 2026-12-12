import IP.Tree
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Spatial Fourier analysis on the two-dimensional torus, with the
period and Lebesgue measure normalization of §2 of `IP.tex`. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate ENNReal
namespace IP

instance torusPeriodPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

abbrev TorusCircle := AddCircle (2 * Real.pi)
abbrev Torus2 := TorusCircle × TorusCircle

/-- Haar probability on the torus in angular coordinates. -/
def torusHaar : Measure Torus2 :=
  (AddCircle.haarAddCircle : Measure TorusCircle).prod AddCircle.haarAddCircle

instance : IsProbabilityMeasure torusHaar := by unfold torusHaar; infer_instance

theorem volume_eq_smul_torusHaar :
    (volume : Measure Torus2) = (ENNReal.ofReal (2 * Real.pi))^2 • torusHaar := by
  rw [Measure.volume_eq_prod]
  apply Measure.prod_eq
  intro s t _ _
  simp only [Measure.smul_apply, smul_eq_mul, torusHaar, Measure.prod_prod,
    AddCircle.volume_eq_smul_haarAddCircle]
  ring

/-- The character of frequency `k` in radian coordinates. -/
def torusCharacter (k : Frequency) : C(Torus2, ℂ) where
  toFun x := fourier k.1 x.1 * fourier k.2 x.2
  continuous_toFun := ((fourier k.1).continuous.comp continuous_fst).mul
    ((fourier k.2).continuous.comp continuous_snd)

theorem torusCharacter_ofReal (k : Frequency) (x y : ℝ) :
    torusCharacter k ((x : TorusCircle), (y : TorusCircle)) =
      Complex.exp (Complex.I * ((k.1 : ℂ) * x + (k.2 : ℂ) * y)) := by
  change fourier k.1 (x : TorusCircle) * fourier k.2 (y : TorusCircle) = _
  rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]
  ring

def spatialFourierCoeff (f : C(Torus2, ℂ)) (k : Frequency) : ℂ :=
  ∫ x, f x * conj (torusCharacter k x) ∂torusHaar

/-- With Lebesgue measure the Fourier integral carries the factor `(2π)⁻²`. -/
theorem spatialFourierCoeff_eq_volume (f : C(Torus2, ℂ)) (k : Frequency) :
    spatialFourierCoeff f k = ((2 * Real.pi)^2)⁻¹ •
      ∫ x, f x * conj (torusCharacter k x) := by
  rw [volume_eq_smul_torusHaar, integral_smul_measure, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal Real.two_pi_pos.le, ← mul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  rfl

private theorem character_pair_circle (k j : ℤ) :
    (∫ x : TorusCircle, fourier j x * conj (fourier k x) ∂AddCircle.haarAddCircle) =
      if k = j then 1 else 0 := by
  exact (ContinuousMap.inner_toLp AddCircle.haarAddCircle (fourier k) (fourier j)).symm.trans
    ((orthonormal_iff_ite.mp (orthonormal_fourier (T := 2 * Real.pi))) k j)

theorem spatialFourierCoeff_character (k j : Frequency) :
    spatialFourierCoeff (torusCharacter j) k = if k = j then 1 else 0 := by
  unfold spatialFourierCoeff torusHaar
  simp only [torusCharacter, ContinuousMap.coe_mk, map_mul]
  conv_lhs =>
    enter [2, x]
    rw [mul_mul_mul_comm]
  rw [integral_prod_mul (fun x : TorusCircle => fourier j.1 x * conj (fourier k.1 x))
    (fun y : TorusCircle => fourier j.2 y * conj (fourier k.2 y)),
    character_pair_circle, character_pair_circle]
  by_cases h₁ : k.1 = j.1 <;> by_cases h₂ : k.2 = j.2 <;> simp [h₁, h₂, Prod.ext_iff]

private def spatialFourierCoeffLinear (k : Frequency) : C(Torus2, ℂ) →ₗ[ℂ] ℂ where
  toFun f := spatialFourierCoeff f k
  map_add' f g := by
    simp only [spatialFourierCoeff, ContinuousMap.add_apply, add_mul]
    apply integral_add
    all_goals
      apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
      exact Continuous.mul (by fun_prop) (Complex.continuous_conj.comp (torusCharacter k).continuous)
  map_smul' c f := by
    simp only [spatialFourierCoeff, ContinuousMap.smul_apply, smul_eq_mul,
      mul_assoc, integral_const_mul, RingHom.id_apply]

/-- Synthesis of a finite Fourier series as a function on the spatial torus. -/
def trigonometricPolynomialLinear : (Frequency →₀ ℂ) →ₗ[ℂ] C(Torus2, ℂ) :=
  Finsupp.linearCombination ℂ torusCharacter

abbrev trigonometricPolynomial (a : Frequency →₀ ℂ) : C(Torus2, ℂ) :=
  trigonometricPolynomialLinear a

@[simp] theorem spatialFourierCoeff_trigonometricPolynomial (a : Frequency →₀ ℂ) (k : Frequency) :
    spatialFourierCoeff (trigonometricPolynomial a) k = a k := by
  classical
  change spatialFourierCoeffLinear k (∑ j ∈ a.support, a j • torusCharacter j) = a k
  simp only [map_sum, map_smul, smul_eq_mul]
  change ∑ j ∈ a.support, a j * spatialFourierCoeff (torusCharacter j) k = a k
  simp only [spatialFourierCoeff_character, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (Finsupp.not_mem_support_iff.mp h).symm

theorem trigonometricPolynomialLinear_injective : Function.Injective trigonometricPolynomialLinear := by
  intro a b h
  ext k
  simpa only [spatialFourierCoeff_trigonometricPolynomial] using
    congrArg (fun f => spatialFourierCoeff f k) (show trigonometricPolynomial a = trigonometricPolynomial b from h)

end IP
