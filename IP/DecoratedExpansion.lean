import IP.LinearCoefficient
import IP.TreeExpansion
import IP.TreeKernelBounds
import IP.PolynomialMoment

/-!
# Fourier expansion over conserved tree decorations

At finite cutoff a choice of a frequency at every leaf uniquely determines
the internal frequencies by local conservation. The deterministic coefficient
of the resulting signed Fourier word is the product of the data weights, the
tree kernel, and the free phase at the output. This is the expansion used in
Proposition `p:Fourier-rep` and the Wick calculation in `IP.tex`.
-/

noncomputable section
open MeasureTheory
open scoped Classical ENNReal
namespace IP.DecoratedTree

private theorem fourierDuhamel_single (a b : Frequency) (u v : C(ℝ, ℂ)) :
    fourierDuhamel (Finsupp.single a u) (Finsupp.single b v) =
      Finsupp.single (-a-b) (vertexPath (interactionPhase (-a-b) a b) u v) := by
  classical
  by_cases hu : u = 0
  · subst u; simp [fourierDuhamel]
  by_cases hv : v = 0
  · subst v; simp [fourierDuhamel]
  simp [fourierDuhamel, Finsupp.support_single_ne_zero _ hu, Finsupp.support_single_ne_zero _ hv]

private theorem initialFourier_eq_leaf_sum (α : ℝ) (g : Frequency → ℂ) (N : ℕ) :
    initialFourier α g N = ∑ a ∈ frequencyBall N,
      Finsupp.single a (ContinuousMap.const ℝ ((sobolevWeight (α - 1) a : ℂ) * g a)) := by
  classical
  ext k t
  simp only [initialFourier, Finsupp.onFinset_apply, Finsupp.finset_sum_apply, Finsupp.single_apply,
    Finset.sum_ite_eq', sobolevWeight]

private def tip : Frequency ↪ DecoratedTree := ⟨leaf, fun _ _ h => by cases h; rfl⟩

private def branch : DecoratedTree × DecoratedTree ↪ DecoratedTree where
  toFun x := node (-x.1.rootFrequency-x.2.rootFrequency) x.1 x.2
  inj' := by
    rintro ⟨l,r⟩ ⟨l',r'⟩ h
    exact Prod.ext (node.inj h).2.1 (node.inj h).2.2

/-- Each leaf is chosen independently in the frequency ball, with the
internal labels then fixed by the Duhamel recursion. -/
def cutoffDecorations (N : ℕ) : BinaryTree → Finset DecoratedTree
  | .leaf => (frequencyBall N).map tip
  | .node l r => ((cutoffDecorations N l) ×ˢ (cutoffDecorations N r)).map branch

def leavesIn (S : Finset Frequency) : DecoratedTree → Prop
  | .leaf k => k ∈ S
  | .node _ l r => l.leavesIn S ∧ r.leavesIn S

theorem mem_cutoffDecorations {N : ℕ} {u : DecoratedTree} {tr : BinaryTree} :
    u ∈ cutoffDecorations N tr ↔
      u.shape = tr ∧ u.localConservation ∧ u.leavesIn (frequencyBall N) := by
  induction tr generalizing u with
  | leaf =>
    constructor
    · rintro h
      obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp h
      exact ⟨rfl,trivial,hk⟩
    · cases u with
      | leaf k => exact fun h => Finset.mem_map.mpr ⟨k,h.2.2,rfl⟩
      | node k l r => rintro ⟨h,-⟩; cases h
  | node l r hl hr =>
    constructor
    · intro h
      obtain ⟨⟨u,v⟩,huv,rfl⟩ := Finset.mem_map.mp h
      obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
      obtain ⟨hus,huc,hub⟩ := hl.mp hu
      obtain ⟨hvs,hvc,hvb⟩ := hr.mp hv
      exact ⟨congrArg₂ BinaryTree.node hus hvs, ⟨huc,hvc,rfl⟩, hub,hvb⟩
    · cases u with
      | leaf k => rintro ⟨h,-⟩; cases h
      | node k u v =>
        rintro ⟨hs,⟨huc,hvc,hk⟩,hub,hvb⟩
        obtain ⟨hu,hv⟩ := BinaryTree.node.inj hs
        exact Finset.mem_map.mpr ⟨(u,v),Finset.mem_product.mpr
          ⟨hl.mpr ⟨hu,huc,hub⟩,hr.mpr ⟨hv,hvc,hvb⟩⟩,by cases hk; rfl⟩

/-- Occurrences of unconjugated and conjugated leaves retain multiplicity. -/
def leafWord : DecoratedTree → FourierWord
  | .leaf k => ⟨[k],[]⟩
  | .node _ l r => l.leafWord.conj.mul r.leafWord.conj

private theorem leafWord_length (u : DecoratedTree) :
    u.leafWord.positive.length + u.leafWord.negative.length = u.shape.leafCount := by
  induction u with
  | leaf => rfl
  | node k l r hl hr =>
    simp only [leafWord, FourierWord.mul, FourierWord.conj, List.length_append,
      shape, BinaryTree.leafCount]
    omega

def dataWeight (α : ℝ) : DecoratedTree → ℝ
  | .leaf k => sobolevWeight (α-1) k
  | .node _ l r => l.dataWeight α * r.dataWeight α

private def scalar (α : ℝ) (g : Frequency → ℂ) (u : DecoratedTree) : ℂ :=
  (u.dataWeight α : ℂ) * u.leafWord.eval g

private theorem scalar_node (α : ℝ) (g : Frequency → ℂ) (k : Frequency) (l r : DecoratedTree) :
    (node k l r).scalar α g = star (l.scalar α g) * star (r.scalar α g) := by
  simp [scalar, dataWeight, leafWord, Complex.star_def]
  ring

/-- The single interaction-picture Fourier mode belonging to one decoration. -/
def atom (α : ℝ) (g : Frequency → ℂ) (u : DecoratedTree) : FiniteFourierPath :=
  Finsupp.single u.rootFrequency (u.scalar α g • u.kernelPath)

private theorem atom_branch (α : ℝ) (g : Frequency → ℂ) (l r : DecoratedTree) :
    fourierDuhamel (l.atom α g) (r.atom α g) = (branch (l,r)).atom α g := by
  unfold atom
  rw [fourierDuhamel_single, vertexPath_smul]
  simp only [branch, Function.Embedding.coeFn_mk, rootFrequency, kernelPath, scalar_node]

/-- The interaction-picture contribution of one ordered tree is the sum
over exactly its conserved frequency decorations at the leaf cutoff. -/
theorem contribution_eq_sum_decorations (α : ℝ) (g : Frequency → ℂ) (N : ℕ) (tr : BinaryTree) :
    tr.contribution (initialFourier α g N) = ∑ u ∈ cutoffDecorations N tr, u.atom α g := by
  induction tr with
  | leaf =>
    rw [BinaryTree.contribution, initialFourier_eq_leaf_sum, cutoffDecorations, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro k _
    change Finsupp.single k _ = Finsupp.single k _
    congr 1
    ext t
    simp [tip, scalar, dataWeight, leafWord, kernelPath, FourierWord.eval]
  | node l r hl hr =>
    rw [BinaryTree.contribution, hl, hr, fourierDuhamel_sum_left, cutoffDecorations,
      Finset.sum_map, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [fourierDuhamel_sum_right]
    exact Finset.sum_congr rfl fun v _ => atom_branch .. 

def coefficient (α : ℝ) (k : Frequency) (t : ℝ) (u : DecoratedTree) : ℂ :=
  if u.rootFrequency = k then
    Complex.exp (-(frequencySq k : ℂ)*Complex.I*(t:ℂ)) * u.kernelPath t * (u.dataWeight α : ℂ)
  else 0

/-- Squaring the deterministic coefficient supplies the full inverse phase
at each internal vertex and the two copies of each leaf weight. -/
theorem norm_coefficient_sq_le (α : ℝ) (k : Frequency) (u : DecoratedTree)
    {t T : ℝ} (ht : |t| ≤ T) :
    ‖coefficient α k t u‖^2 ≤
      (kernelTimeConstant T ^ u.shape.internalCount)^2 * u.phaseWeight * (u.dataWeight α)^2 := by
  have h := u.norm_kernelPath_sq_le ht
  by_cases hk : u.rootFrequency = k
  · simpa [coefficient, hk, norm_mul, Complex.norm_exp, Complex.mul_re,
      Real.norm_eq_abs, mul_pow] using mul_le_mul_of_nonneg_right h (sq_nonneg (u.dataWeight α))
  · simpa [coefficient, hk] using mul_nonneg ((sq_nonneg _).trans h) (sq_nonneg (u.dataWeight α))

/-- All decorated ordered trees of the specified order at the leaf cutoff. -/
def orderDecorations (N n : ℕ) : Finset DecoratedTree :=
  (BinaryTree.shapes n).biUnion (cutoffDecorations N)

theorem mem_orderDecorations {u : DecoratedTree} {N n : ℕ} :
    u ∈ orderDecorations N n ↔
      u.shape.internalCount = n ∧ u.localConservation ∧ u.leavesIn (frequencyBall N) := by
  constructor
  · rintro h
    obtain ⟨tr,ht,hu⟩ := Finset.mem_biUnion.mp h
    obtain ⟨rfl,hc,hb⟩ := mem_cutoffDecorations.mp hu
    exact ⟨(BinaryTree.mem_shapes_iff ..).mp ht,hc,hb⟩
  · rintro ⟨hn,hc,hb⟩
    exact Finset.mem_biUnion.mpr ⟨u.shape,(BinaryTree.mem_shapes_iff ..).mpr hn,
      mem_cutoffDecorations.mpr ⟨rfl,hc,hb⟩⟩

theorem orderDecorations_mono {N M : ℕ} (hNM : N ≤ M) (n : ℕ) :
    orderDecorations N n ⊆ orderDecorations M n := by
  have hball : frequencyBall N ⊆ frequencyBall M := fun k hk =>
    mem_frequencyBall.mpr ((mem_frequencyBall.mp hk).trans
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hNM) 2))
  have hsub (u : DecoratedTree) : u.leavesIn (frequencyBall N) → u.leavesIn (frequencyBall M) := by
    induction u with
    | leaf k => exact fun h => hball h
    | node k l r hl hr => exact fun h => ⟨hl h.1, hr h.2⟩
  intro u hu
  obtain ⟨hc,hl,hb⟩ := mem_orderDecorations.mp hu
  exact mem_orderDecorations.mpr ⟨hc,hl,hsub u hb⟩

end IP.DecoratedTree

namespace IP
open DecoratedTree

/-- The exact Fourier-word polynomial for the actual finite-cutoff Fourier
coefficient at any order, with the free phase restored. -/
theorem fourierCoefficient_eq_decoratedWordSum (α : ℝ) (g : FourierSample) (N n : ℕ)
    (k : Frequency) (t : ℝ) :
    fourierCoefficient α g N n k t =
      gaussianWordSum (orderDecorations N n) (coefficient α k t) leafWord g := by
  rw [fourierCoefficient_eq_sum_trees, gaussianWordSum, orderDecorations, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun tr _ => ?_
    rw [contribution_eq_sum_decorations, Finsupp.finset_sum_apply, ContinuousMap.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hk : u.rootFrequency = k
    · simp [atom, Finsupp.single_apply, coefficient, hk, DecoratedTree.scalar, mul_assoc, mul_left_comm,
        mul_comm]
    · simp [atom, Finsupp.single_apply, coefficient, hk]
  · intro l _ r _ hne
    refine Finset.disjoint_left.mpr fun u hu hv => hne ?_
    exact (mem_cutoffDecorations.mp hu).1.symm.trans (mem_cutoffDecorations.mp hv).1

/-- The decorated expansion has continuous deterministic amplitudes and one
Gaussian factor for every leaf. -/
theorem fourierCoefficient_wordExpansion (α : ℝ) (N n : ℕ) (k : Frequency) :
    ∃ (m : ℕ) (w : Fin m → FourierWord) (a : Fin m → C(ℝ, ℂ)),
      (∀ i, (w i).positive.length + (w i).negative.length = n + 1) ∧
      ∀ t ω, fourierCoefficient α ω N n k t =
        gaussianWordSum Finset.univ (fun i => a i t) w ω := by
  classical
  let S := orderDecorations N n
  let e := (Fintype.equivFin S).symm
  let a (u : DecoratedTree) : C(ℝ, ℂ) := ⟨fun t => coefficient α k t u, by
    by_cases hk : u.rootFrequency = k <;> simp only [coefficient, hk, if_true, if_false] <;> fun_prop⟩
  refine ⟨_, fun i => (e i).val.leafWord, fun i => a (e i).val, ?_, ?_⟩
  · intro i
    rw [leafWord_length, BinaryTree.leafCount_eq_internalCount_add_one,
      (mem_orderDecorations.mp (e i).property).1]
  · intro t ω
    rw [fourierCoefficient_eq_decoratedWordSum]
    unfold gaussianWordSum
    rw [← Finset.sum_coe_sort S]
    exact (e.sum_comp (fun u : S => coefficient α k t u.val * u.val.leafWord.eval ω)).symm

theorem memLp_fourierCoefficient (α : ℝ) (N n : ℕ) (k : Frequency) (t : ℝ)
    (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun ω => fourierCoefficient α ω N n k t) p (fourierProductLaw circularGaussian) := by
  obtain ⟨_, w, a, _, hw⟩ := fourierCoefficient_wordExpansion α N n k
  simp_rw [hw]
  exact memLp_gaussianWordSum _ _ _ p hp

/-- Cutoff subtraction removes exactly the decorations already present at
the smaller radius. Every remaining term has at least one outside leaf. -/
theorem fourierCoefficient_sub_eq_decoratedWordSum (α : ℝ) (g : FourierSample)
    {N M : ℕ} (hNM : N ≤ M) (n : ℕ) (k : Frequency) (t : ℝ) :
    fourierCoefficient α g M n k t - fourierCoefficient α g N n k t =
      gaussianWordSum (orderDecorations M n \ orderDecorations N n) (coefficient α k t) leafWord g := by
  simp only [fourierCoefficient_eq_decoratedWordSum, gaussianWordSum,
    Finset.sum_sdiff_eq_sub (orderDecorations_mono hNM n)]

/-- The exact second moment of the cutoff difference is the finite sum
over pairs of decorated trees, with the full compatible Wick pairing count. -/
theorem integral_fourierCoefficient_sub_sq_eq_decoratedPairings (α : ℝ)
    {N M : ℕ} (hNM : N ≤ M) (n : ℕ) (k : Frequency) (t : ℝ) :
    let S := orderDecorations M n \ orderDecorations N n
    (∫ g, ‖fourierCoefficient α g M n k t - fourierCoefficient α g N n k t‖^2
      ∂fourierProductLaw circularGaussian) =
      (∑ u ∈ S, ∑ v ∈ S, (coefficient α k t u * star (coefficient α k t v)) *
        ((u.leafWord.mul v.leafWord.conj).pairingWeight : ℂ)).re := by
  simp_rw [fourierCoefficient_sub_eq_decoratedWordSum α _ hNM n k t]
  exact integral_norm_sq_gaussianWordSum .. 

end IP
