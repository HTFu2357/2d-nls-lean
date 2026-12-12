import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.Basic

/-!
# The probability space of lattice-indexed Fourier data

On the product of copies of a one-site law, the coordinate variables are
independent and each has the prescribed marginal. This construction allows
the Gaussian marginal to be substituted directly in Theorem 1.4.
-/

noncomputable section
open MeasureTheory ProbabilityTheory

namespace IP

abbrev FourierSample := (ℤ × ℤ) → ℂ

def fourierProductLaw (ν : Measure ℂ) [IsProbabilityMeasure ν] : Measure FourierSample :=
  Measure.infinitePi (fun _ : ℤ × ℤ => ν)

instance (ν : Measure ℂ) [IsProbabilityMeasure ν] : IsProbabilityMeasure (fourierProductLaw ν) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

theorem measurePreserving_fourierEval (ν : Measure ℂ) [IsProbabilityMeasure ν] (k : ℤ × ℤ) :
    MeasurePreserving (fun ω : FourierSample => ω k) (fourierProductLaw ν) ν := by
  refine ⟨measurable_pi_apply k, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply k) hs]
  have heq : (fun ω : FourierSample => ω k) ⁻¹' s =
      Set.pi (↑({k} : Finset (ℤ × ℤ))) (fun _ => s) := by ext ω; simp
  rw [heq, fourierProductLaw, Measure.infinitePi_pi _ (fun _ _ => hs)]
  simp

theorem iIndepFun_fourierEval (ν : Measure ℂ) [IsProbabilityMeasure ν] :
    iIndepFun (fun k (ω : FourierSample) => ω k) (fourierProductLaw ν) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hm
  have heq : (⋂ k ∈ S, (fun ω : FourierSample => ω k) ⁻¹' sets k) = Set.pi (↑S) sets := by
    ext ω; simp [Set.mem_pi]
  rw [heq]
  calc
    _ = ∏ k ∈ S, ν (sets k) := Measure.infinitePi_pi _ hm
    _ = _ := Finset.prod_congr rfl fun k hk =>
      ((measurePreserving_fourierEval ν k).measure_preimage (hm k hk).nullMeasurableSet).symm

end IP
