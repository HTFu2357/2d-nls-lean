import IP.OscillatoryKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Oscillatory time kernels of frequency-decorated binary trees

The kernel uses exactly the interaction-picture Duhamel vertex, including its
unit scalar and the conjugations at both inputs. Integration by parts at a
selected vertex differentiates its children, whose depths have the opposite
parity. This gives the two parity estimates in `e:parity-slice` of IP.tex
directly for the recursive kernel on the whole interval `[-T,T]`.
-/

noncomputable section
open MeasureTheory
namespace IP.DecoratedTree

def shape : DecoratedTree → BinaryTree
  | .leaf _ => .leaf
  | .node _ l r => .node l.shape r.shape

def kernelPath : DecoratedTree → C(ℝ, ℂ)
  | .leaf _ => 1
  | .node k l r => vertexPath (interactionPhase k l.rootFrequency r.rootFrequency)
      l.kernelPath r.kernelPath

def kernelVelocity : DecoratedTree → C(ℝ, ℂ)
  | .leaf _ => 0
  | .node k l r => ContinuousMap.const ℝ (-Complex.I) *
      vertexIntegrand (interactionPhase k l.rootFrequency r.rootFrequency) l.kernelPath r.kernelPath

theorem hasDerivAt_kernelPath (u : DecoratedTree) (t : ℝ) :
    HasDerivAt u.kernelPath (u.kernelVelocity t) t := by
  cases u with
  | leaf => exact hasDerivAt_const _ _
  | node => exact hasDerivAt_vertexPath ..

/-- Product of full inverse phases on one depth parity. The flag is true
when the current root belongs to that parity. -/
def parityWeight : DecoratedTree → Bool → ℝ
  | .leaf _, _ => 1
  | .node k l r, b =>
      (if b then (1 + |interactionPhase k l.rootFrequency r.rootFrequency|)⁻¹ else 1) *
        l.parityWeight (!b) * r.parityWeight (!b)

/-- Product of one full inverse phase at every internal vertex. -/
def phaseWeight : DecoratedTree → ℝ
  | .leaf _ => 1
  | .node k l r => (1 + |interactionPhase k l.rootFrequency r.rootFrequency|)⁻¹ *
      l.phaseWeight * r.phaseWeight

theorem parityWeight_mul (u : DecoratedTree) : u.parityWeight true * u.parityWeight false =
    u.phaseWeight := by
  induction u with
  | leaf => simp [parityWeight, phaseWeight]
  | node k l r hl hr =>
    simp only [parityWeight, Bool.true_eq_false, Bool.false_eq_true, ite_false, ite_true,
      Bool.not_true, Bool.not_false, one_mul, phaseWeight]
    rw [← hl, ← hr]
    ring

def kernelTimeConstant (T : ℝ) : ℝ := (T+2)*(1+2*T)

private theorem constant_bounds {T : ℝ} (hT : 0 ≤ T) :
    1 ≤ kernelTimeConstant T ∧ T ≤ kernelTimeConstant T := by
  unfold kernelTimeConstant
  constructor <;> nlinarith [sq_nonneg T]

private def budget (T : ℝ) (u : DecoratedTree) (b : Bool) : ℝ :=
  kernelTimeConstant T ^ u.shape.internalCount * u.parityWeight b

private theorem budget_nonneg {T : ℝ} (hT : 0 ≤ T) (u : DecoratedTree) (b : Bool) :
    0 ≤ budget T u b := by
  have hc : 0 ≤ kernelTimeConstant T := (zero_le_one.trans (constant_bounds hT).1)
  have hw (x : DecoratedTree) (d : Bool) : 0 ≤ x.parityWeight d := by
    induction x generalizing d with
    | leaf => simp [parityWeight]
    | node k l r hl hr =>
      simp only [parityWeight]
      exact mul_nonneg (mul_nonneg (by split <;> positivity) (hl _)) (hr _)
  exact mul_nonneg (pow_nonneg hc _) (hw ..)

private theorem budget_node (T : ℝ) (k : Frequency) (l r : DecoratedTree) (b : Bool) :
    budget T (.node k l r) b =
      kernelTimeConstant T * (if b then (1+|interactionPhase k l.rootFrequency r.rootFrequency|)⁻¹ else 1) *
        (budget T l (!b) * budget T r (!b)) := by
  simp only [budget, shape, BinaryTree.internalCount, parityWeight, pow_add, pow_one]
  ring

private theorem abs_le_endpoint {s t : ℝ} (h : s ∈ Set.uIoc 0 t) : |s| ≤ |t| := by
  rcases le_total 0 t with ht | ht
  · rw [Set.uIoc_of_le ht] at h
    simpa [abs_of_nonneg h.1.le, abs_of_nonneg ht] using h.2
  · rw [Set.uIoc_of_ge ht] at h
    simpa [abs_of_nonpos h.2, abs_of_nonpos ht] using neg_le_neg h.1.le

private def wave (σ t : ℝ) : ℂ := Complex.exp ((σ : ℂ) * Complex.I * (t : ℂ))

private theorem continuous_wave (σ : ℝ) : Continuous (wave σ) := by unfold wave; fun_prop

private theorem norm_wave (σ t : ℝ) : ‖wave σ t‖ = 1 := by
  simp [wave, Complex.norm_exp, Complex.mul_re]

private theorem norm_integral_bound {t T K : ℝ} (ht : |t| ≤ T) (hK : 0 ≤ K) {f : ℝ → ℂ}
    (h : ∀ s, |s| ≤ T → ‖f s‖ ≤ K) : ‖∫ s in (0 : ℝ)..t, f s‖ ≤ K*T := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (C := K) (fun s hs => h s ((abs_le_endpoint hs).trans ht))
  exact hi.trans (by simpa only [sub_zero] using mul_le_mul_of_nonneg_left ht hK)

private theorem oscillatory_amplitude_bound (σ : ℝ) {t T K : ℝ} (ht : |t| ≤ T) (hK : 0 ≤ K)
    (H D : C(ℝ, ℂ)) (hD : ∀ s, HasDerivAt H (D s) s)
    (hH : ∀ s, |s| ≤ T → ‖H s‖ ≤ K) (hDnorm : ∀ s, |s| ≤ T → ‖D s‖ ≤ 2*K) :
    ‖∫ s in (0 : ℝ)..t, H s * wave σ s‖ ≤ kernelTimeConstant T * (1+|σ|)⁻¹ * K := by
  let F := oscillatoryIntegral σ 0
  let W := (T+2)/(1+|σ|)
  have hT := (abs_nonneg t).trans ht
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hF (s : ℝ) : HasDerivAt F (wave σ s) s :=
    ((continuous_wave σ).integral_hasStrictDerivAt 0 s).hasDerivAt
  have hF_norm (s : ℝ) (hs : |s| ≤ T) : ‖F s‖ ≤ W :=
    norm_oscillatoryIntegral_le (by simpa using hs)
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := t) H.continuous.continuousOn
    (continuous_iff_continuousAt.mpr (fun s => (hF s).continuousAt)).continuousOn
    (fun s _ => hD s) (fun s _ => hF s) (D.continuous.intervalIntegrable ..)
    ((continuous_wave σ).intervalIntegrable ..)
  have h0 : F 0 = 0 := by simp [F, oscillatoryIntegral]
  rw [hparts, h0, mul_zero, sub_zero]
  calc
    _ ≤ ‖H t * F t‖ + ‖∫ s in (0 : ℝ)..t, D s * F s‖ := norm_sub_le ..
    _ ≤ K*W + (2*K*W)*T := by
      apply add_le_add
      · rw [norm_mul]
        exact mul_le_mul (hH t ht) (hF_norm t ht) (norm_nonneg _) hK
      · apply norm_integral_bound ht (by positivity)
        intro s hs
        rw [norm_mul]
        exact mul_le_mul (hDnorm s hs) (hF_norm s hs) (norm_nonneg _) (by positivity)
    _ = _ := by unfold W kernelTimeConstant; rw [div_eq_mul_inv]; ring

private theorem kernelPath_bounds {T : ℝ} (hT : 0 ≤ T) (u : DecoratedTree) (t : ℝ) (ht : |t| ≤ T) :
    ‖u.kernelPath t‖ ≤ budget T u true ∧ ‖u.kernelPath t‖ ≤ budget T u false ∧
    ‖u.kernelVelocity t‖ ≤ budget T u false := by
  induction u generalizing t with
  | leaf => simp [kernelPath, kernelVelocity, budget, parityWeight, shape]
  | node k l r hl hr =>
    let σ := interactionPhase k l.rootFrequency r.rootFrequency
    let H : C(ℝ, ℂ) := star l.kernelPath * star r.kernelPath
    let D : C(ℝ, ℂ) := star l.kernelVelocity * star r.kernelPath +
      star l.kernelPath * star r.kernelVelocity
    have hD (s : ℝ) : HasDerivAt H (D s) s :=
      ((hasDerivAt_kernelPath l s).star.mul (hasDerivAt_kernelPath r s).star)
    have hH (b : Bool) (s : ℝ) (hs : |s| ≤ T) :
        ‖H s‖ ≤ budget T l b * budget T r b := by
      change ‖star (l.kernelPath s) * star (r.kernelPath s)‖ ≤ _
      rw [norm_mul, norm_star, norm_star]
      cases b
      · exact mul_le_mul (hl s hs).2.1 (hr s hs).2.1 (norm_nonneg _) (budget_nonneg hT ..)
      · exact mul_le_mul (hl s hs).1 (hr s hs).1 (norm_nonneg _) (budget_nonneg hT ..)
    have hDnorm (s : ℝ) (hs : |s| ≤ T) :
        ‖D s‖ ≤ 2*(budget T l false * budget T r false) := by
      change ‖star (l.kernelVelocity s) * star (r.kernelPath s) +
        star (l.kernelPath s) * star (r.kernelVelocity s)‖ ≤ _
      apply (norm_add_le ..).trans
      rw [norm_mul, norm_mul, norm_star, norm_star, norm_star, norm_star, two_mul]
      exact add_le_add
        (mul_le_mul (hl s hs).2.2 (hr s hs).2.1 (norm_nonneg _) (budget_nonneg hT ..))
        (mul_le_mul (hl s hs).2.1 (hr s hs).2.2 (norm_nonneg _) (budget_nonneg hT ..))
    have hi (s : ℝ) : vertexIntegrand σ l.kernelPath r.kernelPath s = H s * wave σ s := by
      change wave σ s * star _ * star _ = (star _ * star _) * wave σ s
      ring
    have hv : ‖(node k l r).kernelPath t‖ = ‖∫ s in (0 : ℝ)..t, H s * wave σ s‖ := by
      change ‖-Complex.I * (∫ s in (0 : ℝ)..t, vertexIntegrand σ l.kernelPath r.kernelPath s)‖ = _
      simp only [hi, norm_mul, norm_neg, Complex.norm_I, one_mul]
    rw [hv, budget_node, budget_node]
    simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_true, Bool.not_false, mul_one]
    refine ⟨oscillatory_amplitude_bound σ ht (mul_nonneg (budget_nonneg hT ..)
      (budget_nonneg hT ..)) H D hD (hH false) hDnorm, ?_, ?_⟩
    · apply (norm_integral_bound ht (mul_nonneg (budget_nonneg hT l true) (budget_nonneg hT r true))
        (fun s hs => by simpa [norm_mul, norm_wave] using hH true s hs)).trans
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (constant_bounds hT).2
        (mul_nonneg (budget_nonneg hT ..) (budget_nonneg hT ..))
    · change ‖-Complex.I * vertexIntegrand σ l.kernelPath r.kernelPath t‖ ≤ _
      rw [hi, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul, norm_wave, mul_one]
      exact (hH true t ht).trans (le_mul_of_one_le_left
        (mul_nonneg (budget_nonneg hT ..) (budget_nonneg hT ..)) (constant_bounds hT).1)

/-- A full inverse phase at each vertex of either one of the depth parities. -/
theorem norm_kernelPath_parity_le (u : DecoratedTree) (b : Bool) {t T : ℝ} (ht : |t| ≤ T) :
    ‖u.kernelPath t‖ ≤ kernelTimeConstant T ^ u.shape.internalCount * u.parityWeight b := by
  have h := kernelPath_bounds ((abs_nonneg t).trans ht) u t ht
  cases b
  · exact h.2.1
  · exact h.1

/-- One half of an inverse phase per internal vertex, in squared form. -/
theorem norm_kernelPath_sq_le (u : DecoratedTree) {t T : ℝ} (ht : |t| ≤ T) :
    ‖u.kernelPath t‖^2 ≤ (kernelTimeConstant T ^ u.shape.internalCount)^2 * u.phaseWeight := by
  have h := mul_le_mul (norm_kernelPath_parity_le u true ht) (norm_kernelPath_parity_le u false ht)
    (norm_nonneg _) (budget_nonneg ((abs_nonneg t).trans ht) u true)
  rw [← u.parityWeight_mul, sq, sq]
  convert h using 1
  ring

/-- Differentiating fixes the root time, retaining the full inverse phases
at every vertex of odd depth. -/
theorem norm_deriv_kernelPath_le (u : DecoratedTree) {t T : ℝ} (ht : |t| ≤ T) :
    ‖deriv u.kernelPath t‖ ≤ kernelTimeConstant T ^ u.shape.internalCount * u.parityWeight false := by
  rw [(u.hasDerivAt_kernelPath t).deriv]
  exact (kernelPath_bounds ((abs_nonneg t).trans ht) u t ht).2.2

/-- The square of the largest Japanese bracket at a vertex, as in
`e:kernel-bound` of IP.tex. -/
def vertexMaxSq (k p q : Frequency) : ℝ :=
  max (1 + frequencySq k) (max (1 + frequencySq p) (1 + frequencySq q))

def inverseMaxWeightSq : DecoratedTree → ℝ
  | .leaf _ => 1
  | .node k l r => (vertexMaxSq k l.rootFrequency r.rootFrequency)⁻¹ *
      l.inverseMaxWeightSq * r.inverseMaxWeightSq

private theorem maxSq_bounds (k p q : Frequency) :
    0 < vertexMaxSq k p q ∧ vertexMaxSq k p q ≤ 1 + |interactionPhase k p q| := by
  have h (i : Frequency) : 0 ≤ frequencySq i := by unfold frequencySq; positivity
  have ha : 0 ≤ interactionPhase k p q := by unfold interactionPhase; linarith [h k,h p,h q]
  unfold vertexMaxSq
  rw [abs_of_nonneg ha]
  constructor
  · exact lt_of_lt_of_le (by linarith [h k]) (le_max_left _ _)
  · unfold interactionPhase
    exact max_le (by linarith [h p,h q]) (max_le (by linarith [h k,h q]) (by linarith [h k,h p]))

theorem phaseWeight_le_inverseMaxWeightSq (u : DecoratedTree) : u.phaseWeight ≤ u.inverseMaxWeightSq := by
  have hn (x : DecoratedTree) : 0 ≤ x.phaseWeight := by
    induction x with
    | leaf => simp [phaseWeight]
    | node k l r hl hr => exact mul_nonneg (mul_nonneg (by positivity) hl) hr
  induction u with
  | leaf => simp [phaseWeight, inverseMaxWeightSq]
  | node k l r hl hr =>
    have hb := maxSq_bounds k l.rootFrequency r.rootFrequency
    have hi := inv_anti₀ hb.1 hb.2
    exact mul_le_mul (mul_le_mul hi hl (hn l) (inv_pos.mpr hb.1).le) hr (hn r)
      (mul_nonneg (inv_pos.mpr hb.1).le ((hn l).trans hl))

end IP.DecoratedTree
