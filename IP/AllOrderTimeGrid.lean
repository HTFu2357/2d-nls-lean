import IP.WickFlow
import IP.PathGrid
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue

/-! # Coarse time regularity at every finite Duhamel order

For the grid estimate in the proof of Theorem 1.4 it suffices to lose a
fixed power of the outer cutoff in the time Lipschitz constant. The estimates
below use absolute values, so require no oscillatory cancellation.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal NNReal
namespace IP
namespace DecoratedTree

private theorem parityWeight_unit (u : DecoratedTree) (b : Bool) :
    0 ≤ u.parityWeight b ∧ u.parityWeight b ≤ 1 := by
  induction u generalizing b with
  | leaf => simp [parityWeight]
  | node k l r hl hr =>
    let d := if b then (1 + |interactionPhase k l.rootFrequency r.rootFrequency|)⁻¹ else 1
    have hd : 0 ≤ d ∧ d ≤ 1 := by
      dsimp [d]
      split <;> constructor <;> first | positivity | simp | apply inv_le_one_of_one_le₀; linarith [abs_nonneg (interactionPhase k l.rootFrequency r.rootFrequency)]
    change 0 ≤ d * _ * _ ∧ d * _ * _ ≤ 1
    exact ⟨mul_nonneg (mul_nonneg hd.1 (hl _).1) (hr _).1,
      mul_le_one₀ (mul_le_one₀ hd.2 (hl _).1 (hl _).2) (hr _).1 (hr _).2⟩

private theorem sobolevWeight_le_one {s : ℝ} (hs : s ≤ 0) (k : Frequency) :
    sobolevWeight s k ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos
    (le_add_of_nonneg_right (by unfold frequencySq; positivity)) (by linarith)

theorem dataWeight_unit {α : ℝ} (ha : α ≤ 1) (u : DecoratedTree) :
    0 ≤ u.dataWeight α ∧ u.dataWeight α ≤ 1 := by
  induction u with
  | leaf k => exact ⟨(sobolevWeight_pos _ _).le, sobolevWeight_le_one (by linarith) k⟩
  | node k l r hl hr =>
    exact ⟨mul_nonneg hl.1 hr.1, mul_le_one₀ hl.2 hr.1 hr.2⟩

theorem kernel_time_bounds (u : DecoratedTree) {t T : ℝ} (ht : |t| ≤ T) :
    ‖u.kernelPath t‖ ≤ kernelTimeConstant T ^ u.shape.internalCount ∧
      ‖u.kernelVelocity t‖ ≤ kernelTimeConstant T ^ u.shape.internalCount := by
  have hT := (abs_nonneg t).trans ht
  have h : kernelTimeConstant T ^ u.shape.internalCount * u.parityWeight false ≤
      kernelTimeConstant T ^ u.shape.internalCount :=
    mul_le_of_le_one_right (by dsimp [kernelTimeConstant]; positivity) (parityWeight_unit u false).2
  exact ⟨(u.norm_kernelPath_parity_le false ht).trans h, by
    rw [← (u.hasDerivAt_kernelPath t).deriv]
    exact (u.norm_deriv_kernelPath_le ht).trans h⟩

/-- A deterministic bound for the physical-time factor of any one decoration,
including the derivative of the free output phase. -/
theorem coefficient_lipschitz {α T : ℝ} (ha : α ≤ 1) (u : DecoratedTree) (k : Frequency)
    (t r : Set.Icc (-T) T) :
    ‖coefficient α k t u - coefficient α k r u‖ ≤
      ((1 + frequencySq k) * kernelTimeConstant T ^ u.shape.internalCount) * ‖(t:ℝ)-r‖ := by
  let P (x : ℝ) := Complex.exp (-(frequencySq k : ℂ)*Complex.I*(x:ℂ))
  let A := -(frequencySq k : ℂ)*Complex.I
  have hP (x : ℝ) : HasDerivAt P (P x * A) x := by
    simpa [P, A] using (((hasDerivAt_id (x:ℂ)).const_mul A).cexp.comp_ofReal)
  have hnP (x : ℝ) : ‖P x‖ = 1 := by simp [P, Complex.norm_exp, Complex.mul_re]
  have hnk : 0 ≤ frequencySq k := by unfold frequencySq; positivity
  have hA : ‖A‖ = frequencySq k := by simp [A, norm_mul, Real.norm_eq_abs, abs_of_nonneg hnk]
  have hT : 0 ≤ T := by linarith [t.property.1,t.property.2]
  have hK : 0 ≤ kernelTimeConstant T ^ u.shape.internalCount := by
    dsimp [kernelTimeConstant]; positivity
  by_cases hk : u.rootFrequency = k
  · simp only [coefficient, hk, if_true]
    apply (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (((hP x).mul (u.hasDerivAt_kernelPath x)).mul_const
        (u.dataWeight α : ℂ)).hasDerivWithinAt) _ r.property t.property
    intro x hx
    have ⟨h₁,h₂⟩ := u.kernel_time_bounds (abs_le.mpr hx)
    have hd := u.dataWeight_unit ha
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd.1]
    apply (mul_le_of_le_one_right (norm_nonneg _) hd.2).trans
    apply (norm_add_le ..).trans
    simp only [norm_mul, hnP, hA, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left h₁ hnk]
  · simp only [coefficient, hk, if_false, sub_self, norm_zero]
    positivity

/-- Bound every monomial by the same finite sum of absolute data values. -/
theorem norm_eval_le_cutoff_sum (u : DecoratedTree) (N : ℕ) (g : FourierSample)
    (h : u.leavesIn (frequencyBall N)) :
    ‖u.leafWord.eval g‖ ≤ (∑ k ∈ frequencyBall N, ‖g k‖)^u.shape.leafCount := by
  induction u with
  | leaf k =>
    simpa [leafWord, FourierWord.eval, shape] using
      (Finset.single_le_sum (fun k _ => norm_nonneg (g k)) h)
  | node k l r hl hr =>
    simp only [leafWord, FourierWord.eval_mul, FourierWord.eval_conj, norm_mul, norm_star,
      shape, BinaryTree.leafCount_node, pow_add]
    exact mul_le_mul (hl h.1) (hr h.2) (norm_nonneg _) (by positivity)

end DecoratedTree

open DecoratedTree

theorem card_orderDecorations_le (N n : ℕ) :
    (orderDecorations N n).card ≤ (BinaryTree.shapes n).card * (frequencyBall N).card^(n+1) := by
  classical
  calc
    _ ≤ ∑ t ∈ BinaryTree.shapes n, (cutoffDecorations N t).card := Finset.card_biUnion_le ..
    _ = ∑ _t ∈ BinaryTree.shapes n, (frequencyBall N).card^(n+1) := by
      apply Finset.sum_congr rfl
      intro t ht
      have hc := Fintype.card_congr (t.cutoffEquiv N)
      simpa [t.leafCount_eq_internalCount_add_one, (BinaryTree.mem_shapes_iff ..).mp ht] using hc.symm
    _ = _ := by simp

def cutoffInputNorm (N : ℕ) (g : FourierSample) : ℝ := ∑ k ∈ frequencyBall N, ‖g k‖

private theorem norm_mode_change_le {α T : ℝ} (ha : α ≤ 1) (N n : ℕ) (g : FourierSample)
    (k : Frequency) (t r : Set.Icc (-T) T) :
    ‖fourierCoefficient α g N n k t - fourierCoefficient α g N n k r‖ ≤
    (orderDecorations N n).card * ((1+frequencySq k)*kernelTimeConstant T^n) *
      (cutoffInputNorm N g)^(n+1) * ‖(t:ℝ)-r‖ := by
  simp only [fourierCoefficient_eq_decoratedWordSum, gaussianWordSum, ← Finset.sum_sub_distrib,
    ← sub_mul]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _u ∈ orderDecorations N n, ((1+frequencySq k)*kernelTimeConstant T^n) *
        ‖(t:ℝ)-r‖ * (cutoffInputNorm N g)^(n+1) := by
      apply Finset.sum_le_sum
      intro u hu
      obtain ⟨hn,_,hb⟩ := mem_orderDecorations.mp hu
      rw [norm_mul]
      apply mul_le_mul _ _ (norm_nonneg _) _
      · simpa [hn] using coefficient_lipschitz ha u k t r
      · simpa [cutoffInputNorm, u.shape.leafCount_eq_internalCount_add_one, hn] using
          u.norm_eval_le_cutoff_sum N g hb
      · have hT : 0 ≤ T := by linarith [t.property.1,t.property.2]
        dsimp [kernelTimeConstant, frequencySq]
        positivity
    _ = _ := by simp; ring

private theorem ball_mono {m M : ℕ} (h : m ≤ M) : frequencyBall m ⊆ frequencyBall M :=
  fun _ hk => mem_frequencyBall.mpr ((mem_frequencyBall.mp hk).trans
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) 2))

def timeGridFactor (T : ℝ) (M n : ℕ) : ℝ :=
  ((frequencyBall ((n+1)*M)).card : ℝ) *
  ((BinaryTree.shapes n).card * ((frequencyBall M).card : ℝ)^(n+1)) *
  ((1+(((n+1)*M:ℕ):ℝ)^2) * kernelTimeConstant T^n)

theorem timeGridFactor_nonneg {T : ℝ} (hT : 0 ≤ T) (M n : ℕ) : 0 ≤ timeGridFactor T M n := by
  unfold timeGridFactor kernelTimeConstant
  positivity

theorem cutoff_path_time_change {α s T : ℝ} (ha : α ≤ 1) (hs : s ≤ 0)
    {N M : ℕ} (hNM : N ≤ M) (n : ℕ) (g : FourierSample) (t r : Set.Icc (-T) T) :
    dist (cutoffSobolevPath α s T g N n t) (cutoffSobolevPath α s T g N n r) ≤
      (timeGridFactor T M n * (cutoffInputNorm M g)^(n+1)) * dist (t:ℝ) (r:ℝ) := by
  classical
  let U := (interactionCoefficient α g N n).support
  let B := frequencyBall ((n+1)*M)
  have hT : 0 ≤ T := by linarith [t.property.1,t.property.2]
  have hK : 0 ≤ kernelTimeConstant T^n := by unfold kernelTimeConstant; positivity
  have hU : U ⊆ B :=
    (support_interactionCoefficient α g N n).trans (ball_mono (Nat.mul_le_mul_left _ hNM))
  have hC : ((orderDecorations N n).card : ℝ) ≤
      ((BinaryTree.shapes n).card : ℝ) * ((frequencyBall M).card:ℝ)^(n+1) := by
    exact_mod_cast (Finset.card_le_card (orderDecorations_mono hNM n)).trans
      (card_orderDecorations_le M n)
  have hIn : cutoffInputNorm N g ≤ cutoffInputNorm M g :=
    Finset.sum_le_sum_of_subset_of_nonneg (ball_mono hNM) (fun k _ _ => norm_nonneg (g k))
  have hIn₀ : 0 ≤ cutoffInputNorm N g := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  let C := ((BinaryTree.shapes n).card * ((frequencyBall M).card : ℝ)^(n+1)) *
    ((1+(((n+1)*M:ℕ):ℝ)^2) * kernelTimeConstant T^n) * (cutoffInputNorm M g)^(n+1) * ‖(t:ℝ)-r‖
  have hC₀ : 0 ≤ C := by dsimp [C, cutoffInputNorm]; positivity
  rw [dist_eq_norm, dist_eq_norm]
  change ‖(∑ k ∈ U, _) - ∑ k ∈ U, _‖ ≤ _
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _k ∈ U, C := by
      apply Finset.sum_le_sum
      intro k hk
      rw [← dist_eq_norm, (lp.isometry_single (E := fun _ : Frequency => ℂ) (p := 2) k).dist_eq,
        dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (sobolevWeight_pos _ _)]
      apply (mul_le_of_le_one_left (norm_nonneg _) (DecoratedTree.sobolevWeight_le_one hs k)).trans
      apply (norm_mode_change_le ha N n g k t r).trans
      have hk' := mem_frequencyBall.mp (hU hk)
      have hfreq : 0 ≤ frequencySq k := by unfold frequencySq; positivity
      unfold C
      gcongr
    _ ≤ B.card * C := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hU) hC₀
    _ = _ := by unfold C B timeGridFactor; ring

theorem inputNorm_moment (N p : ℕ) (hp : 0 < p) :
    Integrable (fun g => (cutoffInputNorm N g)^p) (fourierProductLaw circularGaussian) ∧
    (∫ g, (cutoffInputNorm N g)^p ∂fourierProductLaw circularGaussian) ≤
      ((frequencyBall N).card : ℝ)^p * (∫ z : ℂ, ‖z‖^p ∂circularGaussian) := by
  let μ := fourierProductLaw circularGaussian
  have hLp (k : Frequency) : MemLp (fun g : FourierSample => g k) (p:ℝ≥0∞) μ :=
    (memLp_id_circularGaussian (p:ℝ≥0)).comp_measurePreserving
      (measurePreserving_fourierEval circularGaussian k)
  have hsum : MemLp (cutoffInputNorm N) (p:ℝ≥0∞) μ :=
    memLp_finset_sum _ (fun k _ => (hLp k).norm)
  have hnon (g : FourierSample) : 0 ≤ cutoffInputNorm N g :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hi : Integrable (fun g => (cutoffInputNorm N g)^p) μ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hnon _)] using hsum.integrable_norm_pow hp.ne'
  refine ⟨hi, ?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  let S := frequencyBall N
  have hcoord (k : Frequency) : (∫ g : FourierSample, ‖g k‖^(m+1) ∂μ) =
      ∫ z : ℂ, ‖z‖^(m+1) ∂circularGaussian := by
    have h := measurePreserving_fourierEval circularGaussian k
    rw [← h.map_eq, integral_map h.measurable.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
  have hh (k : Frequency) := (hLp k).integrable_norm_pow (p := m+1) (by omega)
  calc
    _ ≤ ∫ g : FourierSample, (S.card:ℝ)^m * ∑ k ∈ S, ‖g k‖^(m+1) ∂μ :=
      integral_mono hi ((integrable_finset_sum S (fun k _ => hh k)).const_mul _)
        (fun g => pow_sum_le_card_mul_sum_pow (fun k (_ : k ∈ S) => norm_nonneg (g k)) m)
    _ = _ := by
      rw [integral_const_mul, integral_finset_sum _ (fun k _ => hh k)]
      simp_rw [hcoord]
      simp only [Finset.sum_const, nsmul_eq_mul]
      change (S.card:ℝ)^m * ((S.card:ℝ) * _) = (S.card:ℝ)^(m+1) * _
      rw [pow_succ, mul_assoc]

private theorem card_ball_bound (M : ℕ) :
    (frequencyBall M).card ≤ (2*M+1)^2 := by
  let S := Finset.Icc (-(M:ℤ)) (M:ℤ)
  have hs : S.card = 2*M+1 := by
    dsimp [S]; rw [Int.card_Icc]; omega
  have h := Finset.card_filter_le (S ×ˢ S) (fun k : Frequency => frequencySq k ≤ (M:ℝ)^2)
  exact h.trans_eq (by simp [Finset.card_product, pow_two, hs])

private theorem card_scaled_ball {M : ℕ} (hM : 1 ≤ M) (b : ℕ) :
    ((frequencyBall (b*M)).card:ℝ) ≤ ((2*b+1:ℕ):ℝ)^2 * (M:ℝ)^2 := by
  exact_mod_cast (card_ball_bound (b*M)).trans (show (2*(b*M)+1)^2 ≤ (2*b+1)^2*M^2 by
    rw [← mul_pow]
    apply Nat.pow_le_pow_left
    rw [Nat.add_mul, one_mul, Nat.mul_assoc]
    omega)

theorem timeGridFactor_polynomial {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ M : ℕ, 1 ≤ M →
      2 * timeGridFactor T M n * ((frequencyBall M).card:ℝ)^(n+1) ≤
        P * (M:ℝ)^(4*(n+1)+4) := by
  let d := n+1
  let H := ((BinaryTree.shapes n).card : ℝ)
  let K := kernelTimeConstant T^n
  let Z := ((2*d+1:ℕ):ℝ)^2
  have hK : 0 ≤ K := by dsimp [K,kernelTimeConstant]; positivity
  refine ⟨2*Z*(H*9^d)*((1+(d:ℝ)^2)*K)*9^d, by dsimp [Z,H]; positivity, ?_⟩
  intro M hM
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hm2 : (1:ℝ) ≤ (M:ℝ)^2 := one_le_pow₀ hm
  have hb : ((frequencyBall M).card:ℝ) ≤ 9*(M:ℝ)^2 := by
    have hb' := card_scaled_ball hM 1
    norm_num at hb'
    exact hb'
  have ho := card_scaled_ball hM d
  have he : (1:ℝ)+((d*M:ℕ):ℝ)^2 ≤ (1+(d:ℝ)^2)*(M:ℝ)^2 := by
    rw [Nat.cast_mul,mul_pow,add_mul,one_mul]
    gcongr
  unfold timeGridFactor
  change 2 * (((frequencyBall (d*M)).card:ℝ) * (H * ((frequencyBall M).card:ℝ)^d) *
    ((1+((d*M:ℕ):ℝ)^2)*K)) * ((frequencyBall M).card:ℝ)^d ≤ _
  calc
    _ ≤ 2 * ((Z*(M:ℝ)^2) * (H*(9*(M:ℝ)^2)^d) *
        (((1+(d:ℝ)^2)*(M:ℝ)^2)*K)) * (9*(M:ℝ)^2)^d := by
      have hH : 0 ≤ H := Nat.cast_nonneg _
      gcongr
    _ = _ := by
      change _ = _ * (M:ℝ)^(4*d+4)
      have hpow : (M:ℝ)^(4*d+4) = ((M:ℝ)^2)^d * ((M:ℝ)^2)^d * (M:ℝ)^4 := by
        rw [show 4*d+4 = (2*d+2*d)+4 by omega, pow_add (M:ℝ) (2*d+2*d) 4,
          pow_add (M:ℝ) (2*d) (2*d), pow_mul]
      rw [hpow, mul_pow]
      ring

/-- Polynomial time Lipschitz bound for the actual cutoff difference at
arbitrary order, uniform over all smaller cutoffs. The exponent is independent
of the moment order, as required in the mesh argument. -/
theorem cutoff_difference_timeGrid_majorant {α s T : ℝ} (ha : α ≤ 1) (hs : s ≤ 0)
    (hT : 0 ≤ T) (n q : ℕ) (hq : 0 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N M : ℕ, N ≤ M → 1 ≤ M →
      ∃ L : FourierSample → ℝ, (∀ g, 0 ≤ L g) ∧
        (∀ g (t r : Set.Icc (-T) T),
          dist ((cutoffSobolevPath α s T g M n - cutoffSobolevPath α s T g N n) t)
            ((cutoffSobolevPath α s T g M n - cutoffSobolevPath α s T g N n) r) ≤
              L g * dist (t:ℝ) (r:ℝ)) ∧
        Integrable (fun g => (L g)^q) (fourierProductLaw circularGaussian) ∧
        (∫ g, (L g)^q ∂fourierProductLaw circularGaussian) ≤
          (C * (M:ℝ)^(4*(n+1)+4))^q := by
  let d := n+1
  let J := ∫ z : ℂ, ‖z‖^(d*q) ∂circularGaussian
  let W := max 1 J
  obtain ⟨P,hP,hPoly⟩ := timeGridFactor_polynomial hT n
  have hW : 1 ≤ W := le_max_left .. 
  refine ⟨P * W, mul_nonneg hP (by linarith), ?_⟩
  intro N M hNM hM
  let F := 2*timeGridFactor T M n
  let X := cutoffInputNorm M
  let B := ((frequencyBall M).card : ℝ)
  have hF : 0 ≤ F := mul_nonneg (by norm_num) (timeGridFactor_nonneg hT M n)
  have hX (g) : 0 ≤ X g := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  refine ⟨fun g => F*(X g)^d, fun g => mul_nonneg hF (pow_nonneg (hX g) d), ?_, ?_⟩
  · intro g t r
    rw [dist_eq_norm]
    simp only [ContinuousMap.sub_apply]
    rw [sub_sub_sub_comm (cutoffSobolevPath α s T g M n t) (cutoffSobolevPath α s T g N n t)
      (cutoffSobolevPath α s T g M n r) (cutoffSobolevPath α s T g N n r)]
    apply (norm_sub_le ..).trans
    have h₁ := cutoff_path_time_change ha hs (le_refl M) n g t r
    have h₂ := cutoff_path_time_change ha hs hNM n g t r
    rw [dist_eq_norm, dist_eq_norm] at h₁ h₂
    exact (add_le_add h₁ h₂).trans_eq (by
      dsimp only [F,d,X]
      simp only [dist_eq_norm, Real.norm_eq_abs]
      ring)
  · have hm := inputNorm_moment M (d*q) (Nat.mul_pos (Nat.succ_pos n) hq)
    have hfun : (fun g => (F*(X g)^d)^q) = fun g => F^q*(X g)^(d*q) := by
      funext g
      rw [mul_pow, pow_mul]
    rw [hfun]
    refine ⟨hm.1.const_mul _, ?_⟩
    rw [integral_const_mul]
    have hJ : J ≤ W^q := (le_max_right ..).trans (le_self_pow₀ hW hq.ne')
    have hFB : 0 ≤ F * B^d := mul_nonneg hF (pow_nonneg (Nat.cast_nonneg _) _)
    calc
      _ ≤ F^q * (B^(d*q)*J) := mul_le_mul_of_nonneg_left hm.2 (pow_nonneg hF _)
      _ = (F*B^d)^q * J := by rw [mul_pow F, ← pow_mul, mul_assoc]
      _ ≤ (F*B^d)^q * W^q := mul_le_mul_of_nonneg_left hJ (pow_nonneg hFB _)
      _ ≤ (P * (M:ℝ)^(4*d+4))^q * W^q :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hFB (hPoly M hM) q)
          (pow_nonneg (zero_le_one.trans hW) _)
      _ = _ := by rw [← mul_pow]; exact congrArg (fun x : ℝ => x^q) (mul_right_comm _ _ _)

end IP
