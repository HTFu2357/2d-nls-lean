import IP.DecoratedExpansion

/-!
# Bochner moments of the finite Duhamel paths

At fixed cutoff and order the output support is a deterministic finite ball.
The Gaussian word expansion at each frequency lifts to a finite sum of
deterministic Sobolev paths with scalar random coefficients.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace IP

private def weightedMode (s T : ℝ) (k : Frequency) (a : C(ℝ, ℂ)) : SobolevPath T where
  toFun t := lp.single 2 k ((sobolevWeight s k : ℂ) * a t)
  continuous_toFun := (lp.isometry_single (E := fun _ : Frequency => ℂ) (p := 2) k).continuous.comp
    (continuous_const.mul (a.continuous.comp continuous_subtype_val))

private def coefficientAmplitude (α : ℝ) (ω : FourierSample) (N n : ℕ) (k : Frequency) :
    C(ℝ, ℂ) :=
  ⟨fourierCoefficient α ω N n k, continuous_fourierCoefficient α ω N n k⟩

private theorem cutoffSobolevPath_eq_sum_modes (α s T : ℝ) (ω : FourierSample) (N n : ℕ) :
    cutoffSobolevPath α s T ω N n =
      ∑ k ∈ frequencyBall ((n + 1) * N), weightedMode s T k (coefficientAmplitude α ω N n k) := by
  classical
  apply ContinuousMap.ext
  intro t
  rw [ContinuousMap.sum_apply]
  change (∑ k ∈ (interactionCoefficient α ω N n).support,
    (lp.single 2 k ((sobolevWeight s k : ℂ) * fourierCoefficient α ω N n k t) : FourierHilbert)) =
      ∑ k ∈ frequencyBall ((n + 1) * N), _
  apply Finset.sum_subset (support_interactionCoefficient α ω N n)
  intro k _ hk
  simp [fourierCoefficient, Finsupp.not_mem_support_iff.mp hk]

/-- Deterministic path coefficients for one output frequency. -/
private theorem mode_wordExpansion (α s T : ℝ) (N n : ℕ) (k : Frequency) :
    ∃ (m : ℕ) (w : Fin m → FourierWord) (a : Fin m → SobolevPath T),
      (∀ i, (w i).positive.length + (w i).negative.length = n+1) ∧
      ∀ ω, weightedMode s T k (coefficientAmplitude α ω N n k) =
        ∑ i, (w i).eval ω • a i := by
  obtain ⟨m, w, a, hd, hw⟩ := fourierCoefficient_wordExpansion α N n k
  refine ⟨m, w, fun i => weightedMode s T k (a i), hd, ?_⟩
  intro ω
  ext t j
  simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, weightedMode,
    coefficientAmplitude, ContinuousMap.coe_mk, lp.coeFn_sum, lp.coeFn_smul,
    Finset.sum_apply, Pi.smul_apply, lp.coeFn_single]
  by_cases hj : j = k
  · subst j
    simp only [Pi.single_eq_same, smul_eq_mul, hw, gaussianWordSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · simp [Pi.single_eq_of_ne hj]

/-- A finite sum of homogeneous Gaussian words with coefficients in the path space. -/
theorem cutoffSobolevPath_wordExpansion (α s T : ℝ) (N n : ℕ) :
    ∃ (m : ℕ) (w : Fin m → FourierWord) (a : Fin m → SobolevPath T),
      (∀ i, (w i).positive.length + (w i).negative.length = n+1) ∧
      ∀ ω, cutoffSobolevPath α s T ω N n = ∑ i, (w i).eval ω • a i := by
  classical
  choose m w a hd he using mode_wordExpansion α s T N n
  let S := frequencyBall ((n + 1) * N)
  let I := (k : S) × Fin (m k)
  let e := (Fintype.equivFin I).symm
  refine ⟨_, fun j => w (e j).1 (e j).2, fun j => a (e j).1 (e j).2,
    fun j => hd _ _, fun ω => ?_⟩
  rw [cutoffSobolevPath_eq_sum_modes, ← Finset.sum_coe_sort S]
  simp_rw [he]
  rw [← Fintype.sum_sigma (fun i : I => (w i.1 i.2).eval ω • a i.1 i.2)]
  exact (e.sum_comp (fun i : I => (w i.1 i.2).eval ω • a i.1 i.2)).symm

/-- Every finite cutoff at every order has finite path-valued moments of all
finite orders under the canonical product Gaussian law. -/
theorem memLp_cutoffSobolevPath (α s T : ℝ) (N n : ℕ) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun ω => cutoffSobolevPath α s T ω N n) p (fourierProductLaw circularGaussian) := by
  obtain ⟨m, w, a, _, he⟩ := cutoffSobolevPath_wordExpansion α s T N n
  simp_rw [he]
  exact memLp_gaussianWordSum_smul Finset.univ a w p hp

end IP
