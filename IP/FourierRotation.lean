import IP.ComplexGaussianWick
import IP.FourierProbability
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Orthogonal rotations of independent Gaussian Fourier data

The planar density of the circular Gaussian is radial. Rotating two pairs
of real components and regrouping the components therefore preserves the
law of a pair of complex coefficients. Finite-dimensional coordinate
restrictions transfer this identity to the full product law.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace IP

private theorem rotation_preserves_circular (e : ℂ ≃ₗᵢ[ℝ] ℂ) :
    MeasurePreserving e circularGaussian circularGaussian := by
  have he := e.continuous.measurable
  have h (f : ℂ → ℂ) : (∫ z, f (e z) ∂circularGaussian) = ∫ z, f z ∂circularGaussian := by
    rw [integral_circularGaussian_density, integral_circularGaussian_density]
    congr 1
    simpa only [e.norm_map] using e.measurePreserving.integral_comp
      e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun z => (Real.exp (-‖z‖ ^ 2) : ℂ) * f z)
  refine ⟨he, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply he hs]
  have hpre : (fun z => s.indicator (fun _ => (1:ℂ)) (e z)) =
      (e ⁻¹' s).indicator (fun _ => 1) := by
    funext z
    by_cases hz : e z ∈ s <;> simp [Set.indicator, hz]
  have H := h (s.indicator (fun _ => (1:ℂ)))
  rw [hpre, integral_indicator (he hs), integral_indicator hs] at H
  simp only [setIntegral_const, smul_eq_mul, mul_one, Complex.real_smul,
    Algebra.algebraMap_eq_smul_one, Complex.ofReal_inj] at H
  apply (ENNReal.toReal_eq_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact_mod_cast H

private abbrev halfLaw := gaussianReal 0 (1/2)
private abbrev reIm := Complex.measurableEquivRealProd

private theorem reIm_preserves : MeasurePreserving reIm circularGaussian (halfLaw.prod halfLaw) :=
  ⟨reIm.measurable, circularGaussian_map_re_im⟩

private def realPairRotation (a b : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (a*x.1+b*x.2, -b*x.1+a*x.2)

private theorem realPairRotation_preserves {a b : ℝ} (hab : a^2+b^2=1) :
    MeasurePreserving (realPairRotation a b) (halfLaw.prod halfLaw) (halfLaw.prod halfLaw) := by
  let z : ℂ := ⟨a,-b⟩
  have hz : ‖z‖ = 1 := by
    have h : ‖z‖^2 = 1 := by rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [z]; nlinarith
    nlinarith [norm_nonneg z]
  let c : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
  have H := reIm_preserves.comp ((rotation_preserves_circular (rotation c)).comp
    (reIm_preserves.symm reIm))
  convert H using 1
  funext x
  apply Prod.ext
  · change a*x.1+b*x.2 = a*x.1 - (-b)*x.2
    ring
  · change -b*x.1+a*x.2 = a*x.2 + (-b)*x.1
    ring

private def transposePair {E : Type*} (x : (E × E) × (E × E)) :
    (E × E) × (E × E) := ((x.1.1,x.2.1),(x.1.2,x.2.2))

private theorem transposePair_preserves {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] :
    MeasurePreserving transposePair ((ν.prod ν).prod (ν.prod ν)) ((ν.prod ν).prod (ν.prod ν)) := by
  have p := measurePreserving_finTwoArrow ν
  have q := measurePreserving_finTwoArrow (ν.prod ν)
  have r := measurePreserving_arrowProdEquivProdArrow E E (Fin 2) (fun _ => ν) (fun _ => ν)
  exact (p.prod p).comp (r.comp (q.symm MeasurableEquiv.finTwoArrow))

private def complexPairRotation (a b : ℝ) (x : ℂ × ℂ) : ℂ × ℂ :=
  ((a:ℂ)*x.1+(b:ℂ)*x.2,(-b:ℂ)*x.1+(a:ℂ)*x.2)

private theorem complexPairRotation_preserves {a b : ℝ} (hab : a^2+b^2=1) :
    MeasurePreserving (complexPairRotation a b) (circularGaussian.prod circularGaussian)
      (circularGaussian.prod circularGaussian) := by
  have H := realPairRotation_preserves hab
  have P := reIm_preserves.prod reIm_preserves
  have Q := (reIm_preserves.symm reIm).prod (reIm_preserves.symm reIm)
  have V := transposePair_preserves halfLaw
  convert Q.comp (V.comp ((H.prod H).comp (V.comp P))) using 1
  funext x
  apply Prod.ext <;> apply Complex.ext <;>
    simp [Function.comp_def, complexPairRotation, realPairRotation, transposePair, reIm,
      Complex.mul_re, Complex.mul_im]

/-- The two independent samples are mixed by the same real matrix in every
Fourier coordinate. -/
def fourierRotation (a b : ℝ) (x : FourierSample × FourierSample) : FourierSample × FourierSample :=
  (fun k => (a:ℂ)*x.1 k+(b:ℂ)*x.2 k, fun k => (-b:ℂ)*x.1 k+(a:ℂ)*x.2 k)

private abbrev μ := fourierProductLaw circularGaussian
private abbrev pairLaw := circularGaussian.prod circularGaussian
private abbrev joint := Measure.infinitePi (fun _ : ℤ × ℤ => pairLaw)
private abbrev unzip := MeasurableEquiv.arrowProdEquivProdArrow ℂ ℂ (ℤ × ℤ)

private theorem zip_preserves : MeasurePreserving unzip.symm (μ.prod μ) joint := by
  refine ⟨unzip.symm.measurable, ((Measure.isProjectiveLimit_infinitePi _).unique ?_).symm⟩
  intro S
  have R : MeasurePreserving S.restrict μ (Measure.pi fun _ : S => circularGaussian) :=
    ⟨measurable_restrict _, Measure.infinitePi_map_restrict _⟩
  have Z := measurePreserving_arrowProdEquivProdArrow ℂ ℂ S (fun _ => circularGaussian)
    (fun _ => circularGaussian)
  have hr : Measurable (fun (w : (ℤ × ℤ) → ℂ × ℂ) (i : S) => w i) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply i.val
  exact (Measure.map_map hr unzip.symm.measurable).trans ((Z.symm _).comp (R.prod R)).map_eq

private theorem sitewise_preserves (f : ℂ × ℂ → ℂ × ℂ) (hf : MeasurePreserving f pairLaw pairLaw) :
    MeasurePreserving (fun (x : (ℤ × ℤ) → ℂ × ℂ) k => f (x k)) joint joint := by
  have hm : Measurable (fun (x : (ℤ × ℤ) → ℂ × ℂ) k => f (x k)) :=
    measurable_pi_lambda _ fun k => hf.measurable.comp (measurable_pi_apply k)
  refine ⟨hm, Measure.eq_infinitePi _ fun S t ht => ?_⟩
  rw [Measure.map_apply hm (.pi (Finset.countable_toSet _) ht)]
  change joint (Set.pi (S : Set (ℤ × ℤ)) (fun k => f ⁻¹' t k)) = _
  rw [Measure.infinitePi_pi _ (fun k hk => hf.measurable (ht k hk))]
  exact Finset.prod_congr rfl fun k hk => hf.measure_preimage (ht k hk).nullMeasurableSet

/-- An orthogonal mixing of two independent Fourier samples has their same
joint product law. -/
theorem measurePreserving_fourierRotation {a b : ℝ} (hab : a^2+b^2=1) :
    MeasurePreserving (fourierRotation a b) (μ.prod μ) (μ.prod μ) :=
  (zip_preserves.symm unzip.symm).comp ((sitewise_preserves _ (complexPairRotation_preserves hab)).comp
    zip_preserves)

end IP
