import IP.GraphDyadicWeight
import IP.GraphShell

/-! Layer counting for the dyadic weight and the cycle-rank exponent in
the appendix of `IP.tex`. -/

noncomputable section
open scoped BigOperators
namespace IP.ScaleGraph

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]

private theorem count_levels {a J : ℕ} (ha : a ≤ J) :
    (∑ j ∈ Finset.range J, if j+1 ≤ a then (1:ℝ) else 0) = a := by
  have he : (Finset.range J).filter (fun j => j+1 ≤ a) = Finset.range a := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter, he]
  simp

private theorem sum_count_levels {ι : Type*} (A : Finset ι) (n : ι → ℕ) (J : ℕ)
    (h : ∀ a ∈ A, n a ≤ J) :
    (∑ a ∈ A, (n a : ℝ)) = ∑ j ∈ Finset.range J, ((A.filter (fun a => j+1 ≤ n a)).card : ℝ) := by
  calc
    _ = ∑ a ∈ A, ∑ j ∈ Finset.range J, if j+1 ≤ n a then (1:ℝ) else 0 :=
      Finset.sum_congr rfl fun a ha => (count_levels (h a ha)).symm
    _ = _ := by rw [Finset.sum_comm]; simp

omit [DecidableEq E] in
theorem vertex_level_eq (tail head : E → V) (σ : E → ℕ) (j : ℕ) :
    Finset.univ.filter (fun v => j+1 ≤ vertexScale tail head σ v) =
      (Finset.univ.filter (fun e => j+1 ≤ σ e)).image tail ∪
      (Finset.univ.filter (fun e => j+1 ≤ σ e)).image head := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_image, vertexScale, Nat.succ_le_iff, Finset.lt_sup_iff, incidentEdges]
  aesop

omit [DecidableEq E] in
/-- Every level up to the maximum contains at least one edge. -/
theorem level_nonempty (σ : E → ℕ) {j : ℕ} (hj : j ∈ Finset.range (maxScale σ)) :
    (Finset.univ.filter (fun e => j+1 ≤ σ e)).Nonempty := by
  obtain ⟨e, _, he⟩ := Finset.lt_sup_iff.mp (Finset.mem_range.mp hj : j < Finset.univ.sup σ)
  exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩

/-- Combine counting of flows with the graph weight one occupied level at a time. -/
theorem exponent_le_of_level_decay (tail head : E → V) (D : Finset E) (out : E)
    (σ : E → ℕ) (rank : Finset E → ℕ) (γ s c : ℝ)
    (hlevel : ∀ S : Finset E, S.Nonempty →
      2*(rank S:ℝ) - ((S.image tail ∪ S.image head).card:ℝ) -
        γ*((S ∩ D).card:ℝ) + 2*s*(if out ∈ S then 1 else 0) ≤ -c) :
    let J := maxScale σ
    let H := fun j : ℕ => Finset.univ.filter (fun e => j+1 ≤ σ e)
    2*(∑ j ∈ Finset.range J, (rank (H j):ℝ)) +
      (2*s*(σ out:ℝ) - γ*∑ e ∈ D, (σ e:ℝ) - ∑ v, (vertexScale tail head σ v:ℝ))
        ≤ -c*(J:ℝ) := by
  classical
  intro J H
  have hD : ∑ e ∈ D, (σ e:ℝ) = ∑ j ∈ Finset.range J, ((H j ∩ D).card:ℝ) := by
    rw [sum_count_levels D σ J (fun e _ => le_maxScale σ e)]
    apply Finset.sum_congr rfl
    intro j _
    have : D.filter (fun e => j+1 ≤ σ e) = H j ∩ D := by ext e; simp [H, and_comm]
    rw [this]
  have hV : ∑ v, (vertexScale tail head σ v:ℝ) = ∑ j ∈ Finset.range J,
      (((H j).image tail ∪ (H j).image head).card:ℝ) := by
    rw [sum_count_levels Finset.univ (vertexScale tail head σ) J
      (fun v _ => Finset.sup_le (fun e _ => le_maxScale σ e))]
    simp only [vertex_level_eq, H]
  have ho : (σ out:ℝ) = ∑ j ∈ Finset.range J, if out ∈ H j then (1:ℝ) else 0 := by
    simpa [H, J] using (count_levels (le_maxScale σ out)).symm
  rw [hD, hV, ho]
  have h := Finset.sum_le_sum (fun j (hj : j ∈ Finset.range J) =>
    hlevel (H j) (level_nonempty σ hj))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  linarith

end IP.ScaleGraph
