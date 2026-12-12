import IP.FourierCoefficients

/-!
# Expansion of the finite Fourier recursion into ordered binary trees

In `IP.tex`, splitting a tree at the root gives the convolution over its
two subtree orders in `e:coeff-recursion`. The two inputs of the Duhamel
operator are additive despite the conjugations.
-/

noncomputable section
namespace IP

theorem vertexPath_swap (σ : ℝ) (a b : C(ℝ, ℂ)) :
    vertexPath σ a b = vertexPath σ b a := by
  ext t
  simp only [vertexPath, vertexIntegrand, ContinuousMap.coe_mk]
  congr 2
  funext s
  ring

theorem vertexPath_add_left (σ : ℝ) (a b c : C(ℝ, ℂ)) :
    vertexPath σ (a + b) c = vertexPath σ a c + vertexPath σ b c := by
  have hi : vertexIntegrand σ (a + b) c = vertexIntegrand σ a c + vertexIntegrand σ b c := by
    ext t
    simp [vertexIntegrand, mul_add, add_mul]
  ext t
  simp only [vertexPath, ContinuousMap.coe_mk, hi, ContinuousMap.add_apply,
    intervalIntegral.integral_add ((vertexIntegrand σ a c).continuous.intervalIntegrable ..)
      ((vertexIntegrand σ b c).continuous.intervalIntegrable ..), mul_add]

theorem vertexPath_add_right (σ : ℝ) (a b c : C(ℝ, ℂ)) :
    vertexPath σ a (b + c) = vertexPath σ a b + vertexPath σ a c := by
  rw [vertexPath_swap σ a, vertexPath_add_left, vertexPath_swap σ b a, vertexPath_swap σ c a]

@[simp] theorem vertexPath_zero_left (σ : ℝ) (a : C(ℝ, ℂ)) :
    vertexPath σ 0 a = 0 := by ext t; simp [vertexPath, vertexIntegrand]

@[simp] theorem vertexPath_zero_right (σ : ℝ) (a : C(ℝ, ℂ)) :
    vertexPath σ a 0 = 0 := by rw [vertexPath_swap, vertexPath_zero_left]

theorem vertexPath_smul (σ : ℝ) (z v : ℂ) (a b : C(ℝ, ℂ)) :
    vertexPath σ (z • a) (v • b) = (star z * star v) • vertexPath σ a b := by
  have hi (s : ℝ) : vertexIntegrand σ (z • a) (v • b) s =
      (star z * star v) * vertexIntegrand σ a b s := by
    simp [vertexIntegrand, smul_eq_mul]
    ring
  ext t
  simp only [vertexPath, ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
    hi, intervalIntegral.integral_const_mul]
  ring

private def nodeTerm (p q : Frequency) (a b : C(ℝ, ℂ)) : FiniteFourierPath :=
  Finsupp.single (-p - q) (vertexPath (interactionPhase (-p - q) p q) a b)

theorem fourierDuhamel_add_left (f g h : FiniteFourierPath) :
    fourierDuhamel (f+g) h = fourierDuhamel f h + fourierDuhamel g h := by
  let summand := fun p a => ∑ q ∈ h.support, nodeTerm p q a (h q)
  change (f+g).sum summand = f.sum summand + g.sum summand
  apply Finsupp.sum_add_index'
  · intro p; simp [summand, nodeTerm]
  · intro p a b
    simp [summand, nodeTerm, vertexPath_add_left, Finsupp.single_add, Finset.sum_add_distrib]

theorem fourierDuhamel_add_right (f g h : FiniteFourierPath) :
    fourierDuhamel f (g+h) = fourierDuhamel f g + fourierDuhamel f h := by
  change (∑ p ∈ f.support, (g+h).sum (fun q b => nodeTerm p q (f p) b)) =
    (∑ p ∈ f.support, g.sum (fun q b => nodeTerm p q (f p) b)) +
    (∑ p ∈ f.support, h.sum (fun q b => nodeTerm p q (f p) b))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => Finsupp.sum_add_index' ?_ ?_
  · intro q; simp [nodeTerm]
  · intro q a b; simp [nodeTerm, vertexPath_add_right, Finsupp.single_add]

private def duhamelLeft (h : FiniteFourierPath) : FiniteFourierPath →+ FiniteFourierPath where
  toFun f := fourierDuhamel f h
  map_zero' := by simp [fourierDuhamel]
  map_add' _ _ := fourierDuhamel_add_left _ _ h

private def duhamelRight (f : FiniteFourierPath) : FiniteFourierPath →+ FiniteFourierPath where
  toFun h := fourierDuhamel f h
  map_zero' := by simp [fourierDuhamel]
  map_add' := fourierDuhamel_add_right f

theorem fourierDuhamel_sum_left {ι : Type*} (S : Finset ι) (f : ι → FiniteFourierPath)
    (g : FiniteFourierPath) :
    fourierDuhamel (∑ i ∈ S, f i) g = ∑ i ∈ S, fourierDuhamel (f i) g :=
  map_sum (duhamelLeft g) f S

theorem fourierDuhamel_sum_right {ι : Type*} (S : Finset ι) (f : ι → FiniteFourierPath)
    (g : FiniteFourierPath) :
    fourierDuhamel g (∑ i ∈ S, f i) = ∑ i ∈ S, fourierDuhamel g (f i) :=
  map_sum (duhamelRight g) f S

namespace BinaryTree

private def join : BinaryTree × BinaryTree ↪ BinaryTree where
  toFun t := node t.1 t.2
  inj' := by rintro ⟨a,b⟩ ⟨c,d⟩ h; cases h; rfl

private def joinSets (A B : Finset BinaryTree) : Finset BinaryTree := (A ×ˢ B).map join

@[simp] private theorem node_mem_joinSets (l r : BinaryTree) (A B : Finset BinaryTree) :
    node l r ∈ joinSets A B ↔ l ∈ A ∧ r ∈ B := by
  change join (l,r) ∈ (A ×ˢ B).map join ↔ _
  simp

@[simp] private theorem leaf_notMem_joinSets (A B : Finset BinaryTree) :
    leaf ∉ joinSets A B := by
  intro h
  obtain ⟨⟨l,r⟩, _, hf⟩ := Finset.mem_map.mp h
  cases hf

/-- All ordered binary trees with exactly the indicated number of internal vertices. -/
def shapes : ℕ → Finset BinaryTree
  | 0 => {leaf}
  | n+1 => Finset.univ.biUnion fun j : Fin (n+1) => joinSets (shapes j.val) (shapes (n-j.val))
termination_by n => n
decreasing_by all_goals omega

@[simp] theorem mem_shapes_iff (n : ℕ) (t : BinaryTree) : t ∈ shapes n ↔ internalCount t = n := by
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    cases n with
    | zero => cases t <;> simp [shapes]
    | succ n =>
      rw [shapes]
      cases t with
      | leaf => simp
      | node l r =>
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, node_mem_joinSets, internalCount_node]
        constructor
        · rintro ⟨j, hl, hr⟩
          have h₁ := (ih j j.isLt l).mp hl
          have h₂ := (ih (n-j.val) (by omega) r).mp hr
          omega
        · intro h
          have hj : internalCount l < n+1 := by omega
          refine ⟨⟨internalCount l, hj⟩, (ih _ hj _).mpr rfl, (ih _ (by dsimp; omega) _).mpr ?_⟩
          dsimp
          omega

/-- Fourier tree term, in the interaction representation, with the truncated
initial Fourier data placed at each leaf. -/
def contribution (data : FiniteFourierPath) : BinaryTree → FiniteFourierPath
  | leaf => data
  | node l r => fourierDuhamel (contribution data l) (contribution data r)

private theorem sum_joinSets (F : BinaryTree → FiniteFourierPath) (A B : Finset BinaryTree) :
    ∑ t ∈ joinSets A B, F t = ∑ l ∈ A, ∑ r ∈ B, F (node l r) := by
  rw [joinSets, Finset.sum_map, Finset.sum_product]
  rfl

end BinaryTree

open BinaryTree in
/-- Each ordered tree of order n appears exactly once in the actual Fourier recursion. -/
theorem interactionCoefficient_eq_sum_trees (α : ℝ) (g : Frequency → ℂ) (N n : ℕ) :
    interactionCoefficient α g N n = ∑ t ∈ shapes n, contribution (initialFourier α g N) t := by
  let F := contribution (initialFourier α g N)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [shapes, contribution]
    | succ n =>
      rw [interactionCoefficient_succ, shapes, Finset.sum_biUnion]
      · apply Finset.sum_congr rfl
        intro j _
        rw [ih j j.isLt, ih (n-j.val) (by omega), sum_joinSets]
        change duhamelLeft _ (∑ t ∈ shapes j.val, F t) = _
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro l _
        exact map_sum (duhamelRight (F l)) _ _
      · intro i _ j _ hij
        apply Finset.disjoint_left.mpr
        intro t hi hj
        cases t with
        | leaf => exact leaf_notMem_joinSets _ _ hi
        | node l r =>
          have hi' := (mem_shapes_iff _ l).mp ((node_mem_joinSets ..).mp hi).1
          have hj' := (mem_shapes_iff _ l).mp ((node_mem_joinSets ..).mp hj).1
          exact hij (Fin.ext (hi'.symm.trans hj'))

/-- Fourier coefficient of the tree sum after restoring the free evolution phase. -/
theorem fourierCoefficient_eq_sum_trees (α : ℝ) (g : Frequency → ℂ) (N n : ℕ)
    (k : Frequency) (t : ℝ) :
    fourierCoefficient α g N n k t = ∑ tr ∈ BinaryTree.shapes n,
      Complex.exp (-(frequencySq k : ℂ) * Complex.I * (t : ℂ)) *
        BinaryTree.contribution (initialFourier α g N) tr k t := by
  rw [fourierCoefficient, interactionCoefficient_eq_sum_trees, Finsupp.finset_sum_apply,
    ContinuousMap.sum_apply, Finset.mul_sum]

end IP
