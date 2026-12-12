import IP.Tree
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Finite-cutoff Fourier coefficients

We use the interaction representation of `e:coeff-recursion` in `IP.tex`.
Each coefficient is a finitely supported family of continuous time paths.
Only the initial data are projected. At a Duhamel vertex, input frequencies
`p` and `q` contribute at `-p-q`. The oriented integral covers both signs of time.
-/

noncomputable section
open Filter
open scoped BigOperators

namespace IP

def frequencySq (k : Frequency) : ℝ := (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2

/-- The Euclidean lattice ball used by the initial-data projection. -/
def frequencyBall (N : ℕ) : Finset Frequency :=
  let axis := Finset.Icc (-(N : ℤ)) (N : ℤ)
  (axis ×ˢ axis).filter fun k => frequencySq k ≤ (N : ℝ) ^ 2

@[simp] theorem mem_frequencyBall {N : ℕ} {k : Frequency} :
    k ∈ frequencyBall N ↔ frequencySq k ≤ (N : ℝ) ^ 2 := by
  simp only [frequencyBall, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  unfold frequencySq at h
  have hx := abs_le_of_sq_le_sq' (show (k.1 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 by
    linarith [sq_nonneg (k.2 : ℝ)]) (Nat.cast_nonneg N)
  have hy := abs_le_of_sq_le_sq' (show (k.2 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 by
    linarith [sq_nonneg (k.1 : ℝ)]) (Nat.cast_nonneg N)
  exact_mod_cast And.intro hx hy

theorem tendsto_frequencyBall : Tendsto frequencyBall atTop atTop := by
  apply Filter.tendsto_atTop_finset_of_monotone
  · intro N M hNM k hk
    apply mem_frequencyBall.mpr
    exact (mem_frequencyBall.mp hk).trans
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hNM) 2)
  · intro k
    obtain ⟨N, hN⟩ := exists_nat_ge (frequencySq k + 1)
    refine ⟨N, mem_frequencyBall.mpr ?_⟩
    nlinarith [sq_nonneg ((N : ℝ) - 1 / 2)]

abbrev FiniteFourierPath := Frequency →₀ C(ℝ, ℂ)

/-- Truncated weighted data in the interaction representation. -/
def initialFourier (α : ℝ) (g : Frequency → ℂ) (N : ℕ) : FiniteFourierPath :=
  Finsupp.onFinset (frequencyBall N)
    (fun k => if k ∈ frequencyBall N then
      ContinuousMap.const ℝ (((1 + frequencySq k) ^ ((α - 1) / 2) : ℝ) * g k)
      else 0) (by intro k hk; by_contra h; simp [h] at hk)

def interactionPhase (k p q : Frequency) : ℝ := frequencySq k + frequencySq p + frequencySq q

def vertexIntegrand (σ : ℝ) (f h : C(ℝ, ℂ)) : C(ℝ, ℂ) where
  toFun t := Complex.exp ((σ : ℂ) * Complex.I * (t : ℂ)) * star (f t) * star (h t)
  continuous_toFun := by fun_prop

/-- Contribution of one pair of input modes at a vertex. -/
def vertexPath (σ : ℝ) (f h : C(ℝ, ℂ)) : C(ℝ, ℂ) where
  toFun t := -Complex.I * ∫ s in (0 : ℝ)..t, vertexIntegrand σ f h s
  continuous_toFun := by
    apply continuous_const.mul
    exact continuous_iff_continuousAt.mpr fun t =>
      ((vertexIntegrand σ f h).continuous.integral_hasStrictDerivAt 0 t).continuousAt

/-- Discrete conjugate convolution with the oscillatory Duhamel integral. -/
def fourierDuhamel (f h : FiniteFourierPath) : FiniteFourierPath :=
  ∑ p ∈ f.support, ∑ q ∈ h.support,
    Finsupp.single (-p - q) (vertexPath (interactionPhase (-p - q) p q) (f p) (h q))

/-- The oriented integral has derivative given by the vertex integrand at every real time. -/
theorem hasDerivAt_vertexPath (σ : ℝ) (f h : C(ℝ, ℂ)) (t : ℝ) :
    HasDerivAt (vertexPath σ f h) (-Complex.I * vertexIntegrand σ f h t) t :=
  ((vertexIntegrand σ f h).continuous.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul _

theorem fourierDuhamel_apply (f h : FiniteFourierPath) (k : Frequency) (t : ℝ) :
    (fourierDuhamel f h k) t =
      ∑ p ∈ f.support, ∑ q ∈ h.support, if -p - q = k then
        vertexPath (interactionPhase k p q) (f p) (h q) t else 0 := by
  classical
  simp only [fourierDuhamel, Finsupp.finset_sum_apply, ContinuousMap.sum_apply,
    Finsupp.single_apply]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  split_ifs with hk
  · rw [hk]
  · rfl

/-- The order-`n` coefficient of `e:coeff-recursion`, after removing the free phase. -/
def interactionCoefficient (α : ℝ) (g : Frequency → ℂ) (N : ℕ) : ℕ → FiniteFourierPath
  | 0 => initialFourier α g N
  | n + 1 => ∑ j : Fin (n + 1),
      fourierDuhamel (interactionCoefficient α g N j.val)
        (interactionCoefficient α g N (n - j.val))
termination_by n => n
decreasing_by all_goals omega

@[simp] theorem interactionCoefficient_zero (α : ℝ) (g : Frequency → ℂ) (N : ℕ) :
    interactionCoefficient α g N 0 = initialFourier α g N := by
  rw [interactionCoefficient]

theorem interactionCoefficient_succ (α : ℝ) (g : Frequency → ℂ) (N n : ℕ) :
    interactionCoefficient α g N (n + 1) = ∑ j : Fin (n + 1),
      fourierDuhamel (interactionCoefficient α g N j.val)
        (interactionCoefficient α g N (n - j.val)) := by
  rw [interactionCoefficient]

private def complexFrequency (k : Frequency) : ℂ := ⟨k.1, k.2⟩

private theorem mem_frequencyBall_norm {N : ℕ} {k : Frequency} :
    k ∈ frequencyBall N ↔ ‖complexFrequency k‖ ≤ (N : ℝ) := by
  rw [mem_frequencyBall, ← sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg N)]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [frequencySq, complexFrequency, sq]

theorem neg_sub_mem_frequencyBall {P Q : ℕ} {p q : Frequency}
    (hp : p ∈ frequencyBall P) (hq : q ∈ frequencyBall Q) :
    -p - q ∈ frequencyBall (P + Q) := by
  have he : complexFrequency (-p - q) = -complexFrequency p - complexFrequency q := by
    apply Complex.ext <;> simp [complexFrequency]
  rw [mem_frequencyBall_norm, he, Nat.cast_add]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  exact add_le_add (mem_frequencyBall_norm.mp hp) (mem_frequencyBall_norm.mp hq)

theorem support_fourierDuhamel {P Q : ℕ} {f h : FiniteFourierPath}
    (hf : f.support ⊆ frequencyBall P) (hh : h.support ⊆ frequencyBall Q) :
    (fourierDuhamel f h).support ⊆ frequencyBall (P + Q) := by
  intro k hk
  unfold fourierDuhamel at hk
  obtain ⟨p, hp, hinner⟩ := Finsupp.mem_support_finset_sum k hk
  obtain ⟨q, hq, hsingle⟩ := Finsupp.mem_support_finset_sum k hinner
  have he : k = -p - q := Finset.mem_singleton.mp (Finsupp.support_single_subset hsingle)
  exact he ▸ neg_sub_mem_frequencyBall (hf hp) (hh hq)

/-- The cutoff applies only at the leaves. At order `n` all output modes lie
in the ball of radius `(n+1)N`, uniformly over the sample and over time. -/
theorem support_interactionCoefficient (α : ℝ) (g : Frequency → ℂ) (N n : ℕ) :
    (interactionCoefficient α g N n).support ⊆ frequencyBall ((n + 1) * N) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      intro k hk
      simp only [Nat.zero_add, one_mul]
      by_contra h
      rw [interactionCoefficient_zero, Finsupp.mem_support_iff] at hk
      simp only [initialFourier, Finsupp.onFinset_apply, if_neg h, ne_self_iff_false] at hk
    | succ n =>
      intro k hk
      rw [interactionCoefficient_succ] at hk
      obtain ⟨j, _, hj⟩ := Finsupp.mem_support_finset_sum k hk
      have hball := support_fourierDuhamel (ih j.val j.isLt)
        (ih (n - j.val) (by omega)) hj
      have he : (j.val + 1) * N + (n - j.val + 1) * N = (n + 1 + 1) * N := by
        rw [← Nat.add_mul]; congr 1; omega
      simpa only [he] using hball

/-- The spatial Fourier coefficient in the original representation. -/
def fourierCoefficient (α : ℝ) (g : Frequency → ℂ) (N n : ℕ) (k : Frequency) (t : ℝ) : ℂ :=
  Complex.exp (-(frequencySq k : ℂ) * Complex.I * (t : ℂ)) *
    interactionCoefficient α g N n k t

theorem fourierCoefficient_zero (α : ℝ) (g : Frequency → ℂ) (N : ℕ) (k : Frequency) (t : ℝ) :
    fourierCoefficient α g N 0 k t =
      Complex.exp (-(frequencySq k : ℂ) * Complex.I * (t : ℂ)) *
      (if k ∈ frequencyBall N then (((1 + frequencySq k) ^ ((α - 1) / 2) : ℝ) : ℂ) * g k
        else 0) := by
  simp only [fourierCoefficient, interactionCoefficient_zero, initialFourier, Finsupp.onFinset_apply]
  split <;> rfl

theorem continuous_fourierCoefficient (α : ℝ) (g : Frequency → ℂ) (N n : ℕ) (k : Frequency) :
    Continuous (fourierCoefficient α g N n k) := by
  unfold fourierCoefficient
  apply Continuous.mul _ (interactionCoefficient α g N n k).continuous
  fun_prop

end IP
