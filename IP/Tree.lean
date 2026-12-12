import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-!
# Ordered binary trees

The coefficient expansion in Section 6 of `IP.tex` is indexed by ordered full
binary trees.  The analytic decoration of a tree is developed in later
modules.  This file records the finite combinatorial facts that are used by
that construction.
-/

namespace IP

/-- An ordered full binary tree.  `leaf` is the single-leaf tree and `node l r`
joins two ordered subtrees at a new internal vertex. -/
inductive BinaryTree where
  | leaf : BinaryTree
  | node : BinaryTree → BinaryTree → BinaryTree
  deriving DecidableEq, Repr

namespace BinaryTree

/-- Number of internal vertices of a tree. -/
def internalCount : BinaryTree → ℕ
  | .leaf => 0
  | .node l r => internalCount l + internalCount r + 1

/-- Number of leaves of a tree. -/
def leafCount : BinaryTree → ℕ
  | .leaf => 1
  | .node l r => leafCount l + leafCount r

@[simp] theorem internalCount_leaf : internalCount .leaf = 0 := rfl

@[simp] theorem internalCount_node (l r : BinaryTree) :
    internalCount (.node l r) = internalCount l + internalCount r + 1 := rfl

@[simp] theorem leafCount_leaf : leafCount .leaf = 1 := rfl

@[simp] theorem leafCount_node (l r : BinaryTree) :
    leafCount (.node l r) = leafCount l + leafCount r := rfl

/-- Every full ordered binary tree has one more leaf than internal vertex. -/
theorem leafCount_eq_internalCount_add_one :
    ∀ t : BinaryTree, leafCount t = internalCount t + 1
  | .leaf => by simp
  | .node l r => by
      simp only [leafCount_node, internalCount_node]
      rw [leafCount_eq_internalCount_add_one l,
        leafCount_eq_internalCount_add_one r]
      omega

end BinaryTree

/-!
Frequency decorations record the local relation
`k_v + k_{v₁} + k_{v₂} = 0` from equation (6.4) of `IP.tex`.
Each internal frequency is determined by its two child frequencies.
-/

abbrev Frequency := ℤ × ℤ

inductive DecoratedTree where
  | leaf (frequency : Frequency)
  | node (frequency : Frequency) (left right : DecoratedTree)
  deriving Repr

namespace DecoratedTree

def rootFrequency : DecoratedTree → Frequency
  | .leaf frequency => frequency
  | .node frequency _ _ => frequency

def localConservation : DecoratedTree → Prop
  | .leaf _ => True
  | .node frequency left right =>
      localConservation left ∧ localConservation right ∧
        frequency = -left.rootFrequency - right.rootFrequency

end DecoratedTree

end IP
