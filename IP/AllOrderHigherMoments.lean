import IP.PolynomialPath
import IP.FourierWordRotation
import IP.HomogeneousRotation
import IP.FourierRotation
import IP.MomentDoubling

/-! Gaussian moment doubling for every Duhamel order. A real continuous
linear map on the path space may select a time or a time increment. -/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace IP

theorem cutoffSobolevPath_rotationPolynomial (α s T : ℝ) (N n : ℕ) (g h : FourierSample) :
    ∃ v : Fin (n+1+1) → SobolevPath T, ∀ a b : ℝ,
      cutoffSobolevPath α s T (a • g + b • h) N n =
        ∑ j, (a^(n+1-j.val) * b^j.val) • v j := by
  obtain ⟨m, w, u, hd, he⟩ := cutoffSobolevPath_wordExpansion α s T N n
  choose c hc using fun i => (w i).rotationPolynomial g h (n+1) (hd i)
  refine ⟨fun j => ∑ i, c i j • u i, fun a b => ?_⟩
  rw [he]
  simp_rw [hc, Finset.sum_smul, smul_assoc, Finset.smul_sum]
  rw [Finset.sum_comm]

private abbrev law := fourierProductLaw circularGaussian

/-- Uniform in the cutoffs, the time interval, and the chosen linear map.
The multiplicative constant depends only on the moment and the order. -/
theorem cutoff_difference_moment_double {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (α s T : ℝ) (M N n q : ℕ) (hq : 0 < q) (L : SobolevPath T →L[ℝ] B) :
    let F := fun g => L (cutoffSobolevPath α s T g M n - cutoffSobolevPath α s T g N n)
    (∫ g, ‖F g‖^(q*2) ∂law) ≤ ((n+1+1 : ℕ) : ℝ) *
      HomogeneousRotation.rotationConstant (n+1) ^ (q*2) * (∫ g, ‖F g‖^q ∂law)^2 := by
  classical
  intro F
  let D := n+1
  let R := fun i : Fin (D+1) =>
    fourierRotation (HomogeneousRotation.rotationA i) (HomogeneousRotation.rotationB i)
  have hR (i : Fin (D+1)) : MeasurePreserving (R i) (law.prod law) (law.prod law) :=
    measurePreserving_fourierRotation (HomogeneousRotation.rotation_unit i)
  have hi (r : ℕ) (hr : 0 < r) : Integrable (fun g => ‖F g‖^r) law := by
    have h := (memLp_cutoffSobolevPath α s T M n r (by simp)).sub
      (memLp_cutoffSobolevPath α s T N n r (by simp))
    exact (L.comp_memLp' h).integrable_norm_pow (p := r) hr.ne'
  have h (x : FourierSample × FourierSample) : ∃ i, ‖F x.1‖ ≤
      HomogeneousRotation.rotationConstant D * min ‖F (R i x).1‖ ‖F (R i x).2‖ := by
    let p := fun a b : ℝ => F (a • x.1 + b • x.2)
    obtain ⟨u, hu⟩ := cutoffSobolevPath_rotationPolynomial α s T M n x.1 x.2
    obtain ⟨v, hv⟩ := cutoffSobolevPath_rotationPolynomial α s T N n x.1 x.2
    have hp (a b : ℝ) : p a b = ∑ j, (a^(D-j.val) * b^j.val) • L (u j - v j) := by
      simp only [p, F, D, hu, hv, ← Finset.sum_sub_distrib, ← smul_sub, map_sum, map_smul]
    obtain ⟨i, hbound⟩ := HomogeneousRotation.exists_rotation_min_bound p _ hp
    refine ⟨i, ?_⟩
    have h₁ : (R i x).1 = HomogeneousRotation.rotationA i • x.1 +
        HomogeneousRotation.rotationB i • x.2 := by
      ext k : 1
      simp [R, fourierRotation, Complex.real_smul]
    have h₂ : (R i x).2 = (-HomogeneousRotation.rotationB i) • x.1 +
        HomogeneousRotation.rotationA i • x.2 := by
      ext k : 1
      simp [R, fourierRotation, Complex.real_smul]
    simpa only [p, one_smul, zero_smul, add_zero, h₁, h₂] using hbound
  simpa only [D, Fintype.card_fin] using integral_norm_pow_double_of_min F q (hi q hq)
    (hi _ (by omega)) R hR HomogeneousRotation.rotationConstant_pos.le h

/-- The second moment controls every dyadic moment uniformly in both
cutoffs and in the continuous linear observation of the path. -/
theorem cutoff_difference_dyadicMoment {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (n j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (α s T : ℝ) (M N : ℕ) (L : SobolevPath T →L[ℝ] B),
    let F := fun g => L (cutoffSobolevPath α s T g M n - cutoffSobolevPath α s T g N n)
    (∫ g, ‖F g‖^(2^(j+1) : ℕ) ∂law) ≤ C * (∫ g, ‖F g‖^2 ∂law) ^ (2^j : ℕ) := by
  induction j with
  | zero => exact ⟨1, by norm_num, fun _ _ _ _ _ _ => by simp⟩
  | succ j ih =>
    obtain ⟨C, hC, h⟩ := ih
    let q := 2^(j+1)
    let A := ((n+1+1 : ℕ) : ℝ) * HomogeneousRotation.rotationConstant (n+1) ^ (q*2)
    have hA : 0 ≤ A := mul_nonneg (by positivity)
      (pow_nonneg HomogeneousRotation.rotationConstant_pos.le _)
    refine ⟨A*C^2, mul_nonneg hA (sq_nonneg _), fun α s T M N L => ?_⟩
    intro F
    rw [show 2^(j+1+1) = q*2 from pow_succ ..]
    apply (cutoff_difference_moment_double α s T M N n q (by dsimp [q]; positivity) L).trans
    have hb := pow_le_pow_left₀ (integral_nonneg (fun g => pow_nonneg (norm_nonneg (F g)) q))
      (h α s T M N L) 2
    refine (mul_le_mul_of_nonneg_left hb hA).trans_eq ?_
    rw [pow_succ (2 : ℕ) j, pow_mul, mul_pow]
    ring

/-- All fixed-time dyadic moments are bounded by a power of the second
moment. The constant is independent of the cutoffs and the evaluation time. -/
theorem cutoff_fixedTime_dyadicMoment (n j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α s T : ℝ) (M N : ℕ) (t : Set.Icc (-T) T),
    let F := fun g => cutoffSobolevPath α s T g M n t - cutoffSobolevPath α s T g N n t
    (∫ g, ‖F g‖^(2^(j+1) : ℕ) ∂law) ≤ C * (∫ g, ‖F g‖^2 ∂law)^(2^j : ℕ) := by
  obtain ⟨C, hC, h⟩ := cutoff_difference_dyadicMoment (B := FourierHilbert) n j
  exact ⟨C, hC, fun α s T M N t => h α s T M N (ContinuousMap.evalCLM ℝ t)⟩

end IP
