import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The normalized complex Gaussian used in `IP.tex`

The real and imaginary parts are independent centered real Gaussians, each
with variance `1/2`. We compute the second moment and show that the complex
variable is in every finite Bochner `Lᵖ`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IP

private lemma gaussian_mgf_interior {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {v : ℝ≥0}
    (h : μ.map X = gaussianReal 0 v) : 0 ∈ interior (integrableExpSet X μ) := by
  have he : integrableExpSet X μ = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    apply mgf_pos_iff.mp
    rw [mgf_gaussianReal h]
    exact Real.exp_pos _
  simp [he]

private lemma gaussian_second_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {v : ℝ≥0}
    (h : μ.map X = gaussianReal 0 v) : (∫ ω, (X ω)^2 ∂μ) = v := by
  have hcgf : cgf X μ = fun t : ℝ => (v : ℝ) * t^2 / 2 := by
    funext t
    simp [cgf_gaussianReal h]
  have hderiv : deriv (cgf X μ) = fun t : ℝ => (v : ℝ) * t := by
    rw [hcgf]
    funext t
    convert ((((hasDerivAt_id t).pow 2).const_mul (v : ℝ)).div_const 2).deriv using 1
    simp
    ring
  have hsecond : iteratedDeriv 2 (cgf X μ) 0 = v := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (v : ℝ)).deriv
  have hm := iteratedDeriv_two_cgf (gaussian_mgf_interior h)
  rw [hsecond, hderiv] at hm
  simpa using hm.symm

private abbrev componentLaw := gaussianReal 0 (1 / 2)
private abbrev pairLaw := componentLaw.prod componentLaw

private def asComplex (z : ℝ × ℝ) : ℂ := ⟨z.1, z.2⟩

private lemma measurable_asComplex : Measurable asComplex := by
  unfold asComplex
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

/-- The law of `X+iY` for independent `N(0, 1/2)` variables `X,Y`. -/
def circularGaussian : Measure ℂ := pairLaw.map asComplex

instance : IsProbabilityMeasure circularGaussian :=
  isProbabilityMeasure_map measurable_asComplex.aemeasurable

/-- The joint law of the real and imaginary parts is the product of the two
centered real Gaussian laws with variance `1/2`. -/
theorem circularGaussian_map_re_im :
    circularGaussian.map (fun z : ℂ => (z.re, z.im)) =
      (gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2)) := by
  rw [circularGaussian, Measure.map_map (by fun_prop) measurable_asComplex]
  change pairLaw.map id = pairLaw
  exact Measure.map_id

/-- The normalization of the Fourier data in the manuscript. -/
theorem integral_norm_sq_circularGaussian : (∫ z : ℂ, ‖z‖^2 ∂circularGaussian) = 1 := by
  have hX : pairLaw.map Prod.fst = componentLaw := by simp
  have hY : pairLaw.map Prod.snd = componentLaw := by simp
  rw [circularGaussian, integral_map measurable_asComplex.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  change (∫ z : ℝ × ℝ, ‖asComplex z‖^2 ∂pairLaw) = 1
  simp only [Complex.sq_norm, Complex.normSq_apply, asComplex, ← sq]
  rw [integral_add (integrable_pow_of_mem_interior_integrableExpSet (gaussian_mgf_interior hX) 2)
        (integrable_pow_of_mem_interior_integrableExpSet (gaussian_mgf_interior hY) 2),
      gaussian_second_moment hX, gaussian_second_moment hY]
  norm_num

/-- The standard complex Gaussian has finite moments at all finite exponents. -/
theorem memLp_id_circularGaussian (p : ℝ≥0) : MemLp (id : ℂ → ℂ) p circularGaussian := by
  have hX : pairLaw.map Prod.fst = componentLaw := by simp
  have hY : pairLaw.map Prod.snd = componentLaw := by simp
  have hx := memLp_of_mem_interior_integrableExpSet (gaussian_mgf_interior hX) p
  have hy := memLp_of_mem_interior_integrableExpSet (gaussian_mgf_interior hY) p
  apply (memLp_map_measure_iff continuous_id.aestronglyMeasurable
    measurable_asComplex.aemeasurable).2
  change MemLp asComplex _ _
  have he : asComplex =
      (fun z : ℝ × ℝ => (z.1 : ℂ)) + (fun z : ℝ × ℝ => Complex.I * (z.2 : ℂ)) := by
    funext z
    simp only [asComplex, Complex.mk_eq_add_mul_I, Pi.add_apply, mul_comm Complex.I]
  rw [he]
  exact (hx.ofReal (K := ℂ)).add ((hy.ofReal (K := ℂ)).const_mul Complex.I)

end IP
