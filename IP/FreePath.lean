import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# The free evolution in Fourier coordinates

For the single leaf in `IP.tex`, represent an element of $H^s$ by its weighted
Fourier coefficients in complex ℓ². The time phases have modulus one, so a
finite set of modes has the same square norm at every time. This gives
convergence in the uniform path norm for any square-summable amplitudes.
-/

noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace IP

abbrev FourierHilbert := lp (fun _ : ℤ × ℤ => ℂ) 2
abbrev SobolevPath (T : ℝ) := C(Set.Icc (-T) T, FourierHilbert)

/-- A free Fourier mode. Its input amplitude already includes the Sobolev weight. -/
def freeMode (T : ℝ) (energy : ℝ) (k : ℤ × ℤ) (a : ℂ) : SobolevPath T where
  toFun t := lp.single 2 k (Complex.exp (((-(t : ℝ) * energy : ℝ) : ℂ) * Complex.I) * a)
  continuous_toFun := (lp.isometry_single (E := fun _ : ℤ × ℤ => ℂ) (p := 2) k).continuous.comp
    (by fun_prop)

theorem freeMode_eq_smul (T energy : ℝ) (k : ℤ × ℤ) (a : ℂ) :
    freeMode T energy k a = a • freeMode T energy k 1 := by
  ext t j
  change (lp.single 2 k (_ * a) : FourierHilbert) j =
    (a • (lp.single 2 k (_ * 1) : FourierHilbert)) j
  rw [← lp.single_smul]
  simp [smul_eq_mul, mul_comm]

theorem norm_sq_freeMode_sum_apply (T : ℝ) (energy : ℤ × ℤ → ℝ)
    (a : ℤ × ℤ → ℂ) (S : Finset (ℤ × ℤ)) (t : Set.Icc (-T) T) :
    ‖(∑ k ∈ S, freeMode T (energy k) k (a k)) t‖ ^ 2 = ∑ k ∈ S, ‖a k‖ ^ 2 := by
  simp only [ContinuousMap.sum_apply]
  let coeff (k : ℤ × ℤ) := Complex.exp (((-(t : ℝ) * energy k : ℝ) : ℂ) * Complex.I) * a k
  change ‖∑ k ∈ S, (lp.single 2 k (coeff k) : FourierHilbert)‖ ^ 2 = _
  have h := lp.norm_sum_single (E := fun _ : ℤ × ℤ => ℂ) (p := 2) (by norm_num) coeff S
  have hnorm (k) : ‖coeff k‖ = ‖a k‖ := by
    dsimp only [coeff]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, hnorm] using h

/-- Parseval for a finite set of free modes in the supremum norm on $[-T,T]$. -/
theorem norm_sq_freeMode_sum {T : ℝ} (hT : 0 ≤ T) (energy : ℤ × ℤ → ℝ)
    (a : ℤ × ℤ → ℂ) (S : Finset (ℤ × ℤ)) :
    ‖∑ k ∈ S, freeMode T (energy k) k (a k)‖ ^ 2 = ∑ k ∈ S, ‖a k‖ ^ 2 := by
  let f := ∑ k ∈ S, freeMode T (energy k) k (a k)
  let t₀ : Set.Icc (-T) T := ⟨0, neg_nonpos.mpr hT, hT⟩
  have heq (t : Set.Icc (-T) T) : ‖f t‖ = ‖f t₀‖ := by
    have h := (norm_sq_freeMode_sum_apply T energy a S t).trans
      (norm_sq_freeMode_sum_apply T energy a S t₀).symm
    change ‖f t‖ ^ 2 = ‖f t₀‖ ^ 2 at h
    nlinarith [norm_nonneg (f t), norm_nonneg (f t₀)]
  have hnorm : ‖f‖ = ‖f t₀‖ := le_antisymm
    ((f.norm_le (norm_nonneg _)).2 fun t => (heq t).le) (f.norm_coe_le_norm t₀)
  change ‖f‖ ^ 2 = _
  rw [hnorm]
  exact norm_sq_freeMode_sum_apply T energy a S t₀

theorem summable_freeMode {T : ℝ} (hT : 0 ≤ T) (energy : ℤ × ℤ → ℝ)
    {a : ℤ × ℤ → ℂ} (ha : Summable fun k => ‖a k‖ ^ 2) :
    Summable fun k => freeMode T (energy k) k (a k) := by
  refine summable_iff_vanishing_norm.2 fun ε hε => ?_
  obtain ⟨S, hS⟩ := summable_iff_vanishing_norm.1 ha (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨S, fun F hF => ?_⟩
  have h := hS F hF
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ← norm_sq_freeMode_sum hT energy a F] at h
  nlinarith [norm_nonneg (∑ k ∈ F, freeMode T (energy k) k (a k))]

/-- Tonelli converts summability of expected nonnegative energies to almost-sure
summability. No independence between modes is needed. -/
theorem ae_summable_energy {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} {v : ι → Ω → ℝ} (hv : ∀ i, Integrable (v i) μ)
    (hpos : ∀ i ω, 0 ≤ v i ω) (hE : Summable fun i => ∫ ω, v i ω ∂μ) :
    ∀ᵐ ω ∂μ, Summable fun i => v i ω := by
  let w (i : ι) (ω : Ω) := ENNReal.ofReal (v i ω)
  have hm (i : ι) : AEMeasurable (w i) μ := (hv i).aemeasurable.ennreal_ofReal
  have hfin : (∫⁻ ω, ∑' i, w i ω ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hm]
    simp only [w, ← ofReal_integral_eq_lintegral_ofReal (hv _) (ae_of_all μ (hpos _))]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg (hpos i)) hE]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hm) hfin] with ω hω
  simpa [w, ENNReal.toReal_ofReal (hpos _ _)] using ENNReal.summable_toReal hω.ne

end IP
