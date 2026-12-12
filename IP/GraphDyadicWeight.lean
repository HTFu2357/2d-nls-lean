import IP.LinearCoefficient
import Mathlib.Data.Nat.Log

/-! The dyadic decomposition of the weight in Lemma `l:graph-tail` of
`IP.tex`. Parallel edges carry separate labels. -/

noncomputable section
open scoped BigOperators
namespace IP.ScaleGraph

def bracket (k : Frequency) : ℝ := Real.sqrt (1 + frequencySq k)

theorem one_le_bracket (k : Frequency) : 1 ≤ bracket k := by
  have h : 0 ≤ frequencySq k := by unfold frequencySq; positivity
  simpa [bracket] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1 + frequencySq k by linarith)

theorem bracket_rpow (k : Frequency) (s : ℝ) : (bracket k)^s = sobolevWeight s k := by
  unfold bracket sobolevWeight
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by unfold frequencySq; positivity)]
  congr 1
  ring

def frequencyScale (k : Frequency) : ℕ := Nat.log 2 ⌊bracket k⌋₊

theorem frequencyScale_bounds (k : Frequency) :
    (2:ℝ)^(frequencyScale k) ≤ bracket k ∧ bracket k < (2:ℝ)^(frequencyScale k + 1) := by
  have hk := one_le_bracket k
  have h1 : 1 ≤ ⌊bracket k⌋₊ := (Nat.le_floor_iff (by linarith)).2 (by simpa using hk)
  constructor
  · apply le_trans _ (Nat.floor_le (by linarith))
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : ⌊bracket k⌋₊ ≠ 0)
  · apply lt_of_lt_of_le (Nat.lt_floor_add_one _) _
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊bracket k⌋₊

theorem frequencyScale_disk (k : Frequency) :
    k.1^2 + k.2^2 ≤ ((2:ℤ)^(frequencyScale k + 1))^2 := by
  have h := (frequencyScale_bounds k).2
  have h2 : (bracket k)^2 = 1 + frequencySq k := Real.sq_sqrt (by unfold frequencySq; positivity)
  have hk := one_le_bracket k
  have hsq := sq_le_sq' (show -((2:ℝ)^(frequencyScale k+1)) ≤ bracket k by linarith) h.le
  rw [h2] at hsq
  unfold frequencySq at hsq
  exact_mod_cast (by linarith : (k.1:ℝ)^2 + (k.2:ℝ)^2 ≤ ((2:ℝ)^(frequencyScale k+1))^2)

variable {E V : Type*} [Fintype E] [DecidableEq V]

def incidentEdges (tail head : E → V) (v : V) : Finset E :=
  Finset.univ.filter (fun e => tail e = v ∨ head e = v)

def vertexScale (tail head : E → V) (σ : E → ℕ) (v : V) : ℕ :=
  (incidentEdges tail head v).sup σ

/-- The maximum incident bracket, with value one on isolated vertices. -/
def vertexBracket (tail head : E → V) (k : E → Frequency) (v : V) : ℝ :=
  ((incidentEdges tail head v).image (fun e => bracket (k e)) ∪ {1}).max'
    ⟨1, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩

theorem vertexBracket_ge_pow (tail head : E → V) (k : E → Frequency) (v : V) :
    (2:ℝ)^(vertexScale tail head (fun e => frequencyScale (k e)) v) ≤ vertexBracket tail head k v := by
  classical
  let I := incidentEdges tail head v
  have h1 : 1 ≤ vertexBracket tail head k v := Finset.le_max' _ _ (Finset.mem_union_right _
    (Finset.mem_singleton_self _))
  by_cases hI : I.Nonempty
  · obtain ⟨e, he, hmax⟩ := Finset.exists_mem_eq_sup I hI (fun e => frequencyScale (k e))
    change (2:ℝ)^(I.sup _) ≤ _
    rw [hmax]
    apply (frequencyScale_bounds (k e)).1.trans
    exact Finset.le_max' (I.image (fun a => bracket (k a)) ∪ {1}) (bracket (k e))
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))
  · have he := Finset.not_nonempty_iff_eq_empty.mp hI
    change (2:ℝ)^(I.sup _) ≤ _
    simpa [he] using h1

def graphWeight [Fintype V] (tail head : E → V) (D : Finset E) (out : E) (γ s : ℝ)
    (k : E → Frequency) : ℝ :=
  (bracket (k out))^(2*s) * (∏ e ∈ D, (bracket (k e))^(-γ)) *
    ∏ v, (vertexBracket tail head k v)⁻¹

theorem graphWeight_nonneg [Fintype V] (tail head : E → V) (D : Finset E) (out : E)
    (γ s : ℝ) (k : E → Frequency) : 0 ≤ graphWeight tail head D out γ s k := by
  have hb (e : E) : 0 ≤ bracket (k e) := (zero_le_one.trans (one_le_bracket _))
  have hv (v : V) : 0 ≤ vertexBracket tail head k v :=
    (by positivity : 0 ≤ (2:ℝ)^_).trans (vertexBracket_ge_pow tail head k v)
  unfold graphWeight
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (hb out) _)
    (Finset.prod_nonneg fun e _ => Real.rpow_nonneg (hb e) _))
    (Finset.prod_nonneg fun v _ => inv_nonneg.mpr (hv v))

private theorem prod_two_rpow {ι : Type*} (A : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ A, (2:ℝ)^(f i)) = (2:ℝ)^(∑ i ∈ A, f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert i A hi ih => simp [hi, ih, Real.rpow_add (by norm_num : (0:ℝ) < 2)]

theorem graphWeight_le_dyadic [Fintype V] (tail head : E → V) (D : Finset E)
    (out : E) {γ s : ℝ} (hγ : 0 ≤ γ) (hs : s ≤ 0) (k : E → Frequency) :
    graphWeight tail head D out γ s k ≤ (2:ℝ)^
      (2*s*(frequencyScale (k out):ℝ) - γ*∑ e ∈ D, (frequencyScale (k e):ℝ) -
        ∑ v, (vertexScale tail head (fun e => frequencyScale (k e)) v:ℝ)) := by
  let σ (e : E) := frequencyScale (k e)
  let m := vertexScale tail head σ
  have hb (e : E) {a : ℝ} (ha : a ≤ 0) :
      (bracket (k e))^a ≤ (2:ℝ)^(a*(σ e:ℝ)) := by
    rw [mul_comm a, Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (frequencyScale_bounds _).1 ha
  have hd : (∏ e ∈ D, (bracket (k e))^(-γ)) ≤ ∏ e ∈ D, (2:ℝ)^(-γ*(σ e:ℝ)) :=
    Finset.prod_le_prod (fun e _ => Real.rpow_nonneg (zero_le_one.trans (one_le_bracket _)) _)
      (fun e _ => hb e (by linarith))
  have hv : (∏ v, (vertexBracket tail head k v)⁻¹) ≤ ∏ v, (2:ℝ)^(-(m v:ℝ)) := by
    apply Finset.prod_le_prod
    · intro v _
      exact inv_nonneg.mpr (le_trans (by positivity) (vertexBracket_ge_pow tail head k v))
    · intro v _
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (vertexBracket_ge_pow tail head k v)
  unfold graphWeight
  apply (mul_le_mul (mul_le_mul (hb out (by linarith : 2*s ≤ 0)) hd
    (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (zero_le_one.trans (one_le_bracket _)) _)
    (by positivity)) hv (Finset.prod_nonneg fun v _ => inv_nonneg.mpr
      ((by positivity : 0 ≤ (2:ℝ)^_).trans (vertexBracket_ge_pow tail head k v))) (by positivity)).trans_eq
  rw [prod_two_rpow, prod_two_rpow, ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2), ← Finset.mul_sum, Finset.sum_neg_distrib]
  dsimp [m, σ]
  congr 1
  ring

end IP.ScaleGraph
