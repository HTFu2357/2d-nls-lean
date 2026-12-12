import IP.GraphWeightLevels

/-! From the two finite graph estimates in Appendix `app:flow-count` to
absolute summability and a uniform Euclidean cutoff tail. -/

noncomputable section
open scoped BigOperators Classical
namespace IP.ScaleGraph

variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

def edgeScales (k : E → Frequency) : E → ℕ := fun e => frequencyScale (k e)

/-- The finite graph inputs to the dyadic summation. The rank depends on
the retained edge set, including each parallel edge with its multiplicity. -/
structure DyadicFlowBound (tail head : E → V) (D : Finset E) (out : E)
    (γ s c : ℝ) (P : (E → Frequency) → Prop) (rank : Finset E → ℕ) : Prop where
  count (F : Finset (E → Frequency)) (σ : E → ℕ)
      (hP : ∀ k ∈ F, P k) (hσ : ∀ k ∈ F, edgeScales k = σ) :
    F.card ≤ 25^Fintype.card E * 2^(2*∑ j ∈ Finset.range (maxScale σ),
      rank (Finset.univ.filter (fun e => j+1 ≤ σ e)))
  level (S : Finset E) (hS : S.Nonempty) :
    2*(rank S:ℝ) - ((S.image tail ∪ S.image head).card:ℝ) -
      γ*((S ∩ D).card:ℝ) + 2*s*(if out ∈ S then 1 else 0) ≤ -c

variable {tail head : E → V} {D : Finset E} {out : E} {γ s c : ℝ}
  {P : (E → Frequency) → Prop} {rank : Finset E → ℕ}

theorem DyadicFlowBound.sum_at_scale_le (H : DyadicFlowBound tail head D out γ s c P rank)
    (hγ : 0 ≤ γ) (hs : s ≤ 0) (F : Finset (E → Frequency)) (hP : ∀ k ∈ F, P k) (σ : E → ℕ) :
    ∑ k ∈ F.filter (fun k => edgeScales k = σ), graphWeight tail head D out γ s k ≤
      (25:ℝ)^Fintype.card E * (2:ℝ)^(-c*(maxScale σ:ℝ)) := by
  let A := F.filter (fun k => edgeScales k = σ)
  let a := 2*s*(σ out:ℝ) - γ*∑ e ∈ D, (σ e:ℝ) - ∑ v, (vertexScale tail head σ v:ℝ)
  let b : ℕ := 2*∑ j ∈ Finset.range (maxScale σ), rank (Finset.univ.filter (fun e => j+1 ≤ σ e))
  have hA (k) (hk : k ∈ A) := (Finset.mem_filter.mp hk).2
  have hc : (A.card:ℝ) ≤ (25:ℝ)^Fintype.card E * (2:ℝ)^b := by
    exact_mod_cast H.count A σ (fun k hk => hP k (Finset.mem_filter.mp hk).1) hA
  have he : (b:ℝ) + a ≤ -c*(maxScale σ:ℝ) := by
    simpa [b, a] using exponent_le_of_level_decay tail head D out σ rank γ s c H.level
  calc
    _ ≤ ∑ _k ∈ A, (2:ℝ)^a := by
      apply Finset.sum_le_sum
      intro k hk
      have h := graphWeight_le_dyadic tail head D out hγ hs k
      change _ ≤ (2:ℝ)^(2*s*(edgeScales k out:ℝ) - γ*∑ e ∈ D, (edgeScales k e:ℝ) -
        ∑ v, (vertexScale tail head (edgeScales k) v:ℝ)) at h
      simpa only [hA k hk] using h
    _ = (A.card:ℝ)*(2:ℝ)^a := by simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (by norm_num) _)).trans (by
      rw [mul_assoc, ← Real.rpow_natCast (2:ℝ) b, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) he) (by positivity))

theorem DyadicFlowBound.sum_le (H : DyadicFlowBound tail head D out γ s c P rank)
    (hγ : 0 ≤ γ) (hs : s ≤ 0) (hc : 0 < c) (F : Finset (E → Frequency)) (hP : ∀ k ∈ F, P k) :
    ∑ k ∈ F, graphWeight tail head D out γ s k ≤
      (25:ℝ)^Fintype.card E * shellConstant (Fintype.card E) c := by
  apply le_trans _ (sum_weight_mul_scale_le F edgeScales _ (by positivity) hc
    (fun σ _ => H.sum_at_scale_le hγ hs F hP σ))
  apply Finset.sum_le_sum
  intro k _
  exact le_mul_of_one_le_right (graphWeight_nonneg ..)
    (Real.one_le_rpow (by norm_num) (by positivity))

theorem DyadicFlowBound.sum_tail_le (H : DyadicFlowBound tail head D out γ s c P rank)
    (hγ : 0 ≤ γ) (hs : s ≤ 0) (hc : 0 < c) {N : ℕ} (hN : 1 ≤ N)
    (F : Finset (E → Frequency)) (hP : ∀ k ∈ F, P k)
    (hcut : ∀ k ∈ F, ∃ e ∈ D, (N:ℝ)^2 < frequencySq (k e)) :
    ∑ k ∈ F, graphWeight tail head D out γ s k ≤
      ((2:ℝ)^(3*c/4) * (25:ℝ)^Fintype.card E * shellConstant (Fintype.card E) c) *
        (N:ℝ)^(-(3*c/4)) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  apply sum_high_weight_le F edgeScales _ (by positivity) hc hN' (fun _ _ => graphWeight_nonneg ..)
    _ (fun σ _ => H.sum_at_scale_le hγ hs F hP σ)
  intro k hk
  obtain ⟨e, _, he⟩ := hcut k hk
  have hbr : (N:ℝ) ≤ bracket (k e) := by
    apply Real.le_sqrt_of_sq_le
    linarith
  apply hbr.trans (le_trans (frequencyScale_bounds (k e)).2.le _)
  apply pow_le_pow_right₀ (by norm_num)
  exact Nat.succ_le_succ (le_maxScale (edgeScales k) e)

/-- The full and restricted sums are over all lattice labels satisfying
the stated predicate. No finiteness or summability hypothesis on them is needed. -/
theorem DyadicFlowBound.graph_tail (H : DyadicFlowBound tail head D out γ s c P rank)
    (hγ : 0 ≤ γ) (hs : s ≤ 0) (hc : 0 < c) :
    Summable (fun k : {k // P k} => graphWeight tail head D out γ s k.val) ∧
    ∀ N : ℕ, 1 ≤ N →
      (∑' k : {k // P k ∧ ∃ e ∈ D, (N:ℝ)^2 < frequencySq (k e)},
        graphWeight tail head D out γ s k.val) ≤
      ((2:ℝ)^(3*c/4) * (25:ℝ)^Fintype.card E * shellConstant (Fintype.card E) c) *
        (N:ℝ)^(-(3*c/4)) := by
  classical
  constructor
  · apply summable_of_sum_le (fun _ => graphWeight_nonneg ..)
    intro A
    let f : {k // P k} ↪ (E → Frequency) := Function.Embedding.subtype _
    have h := H.sum_le hγ hs hc (A.map f) (by
      intro k hk
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hk
      exact a.property)
    simpa [f] using h
  · intro N hN
    let Q (k : E → Frequency) := P k ∧ ∃ e ∈ D, (N:ℝ)^2 < frequencySq (k e)
    let f : {k // Q k} ↪ (E → Frequency) := Function.Embedding.subtype _
    have hb (A : Finset {k // Q k}) :
        (∑ a ∈ A, graphWeight tail head D out γ s a.val) ≤
          ((2:ℝ)^(3*c/4) * (25:ℝ)^Fintype.card E * shellConstant (Fintype.card E) c) *
            (N:ℝ)^(-(3*c/4)) := by
      have ha (k) (hk : k ∈ A.map f) : Q k := by
        obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hk
        exact a.property
      simpa [f] using H.sum_tail_le hγ hs hc hN (A.map f)
        (fun k hk => (ha k hk).1) (fun k hk => (ha k hk).2)
    exact (summable_of_sum_le (fun _ => graphWeight_nonneg ..) hb).tsum_le_of_sum_le hb

end IP.ScaleGraph
