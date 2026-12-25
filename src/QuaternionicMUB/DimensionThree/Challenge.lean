/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.Quaternion
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Data.Set.Card

/-! Mutually unbiased orthonormal bases in the right quaternionic space of dimension three. -/

@[expose] public section
noncomputable section
open scoped Matrix
namespace QuaternionicMUB.DimensionThree

/-- The columns of a quaternionic unitary matrix are an ordered orthonormal basis. -/
abbrev Basis := ↥(unitary (Matrix (Fin 3) (Fin 3) (Quaternion ℝ)))

/-- The squared norm of every inner product of vectors from the two bases is one third. -/
def MutuallyUnbiased (U V : Basis) : Prop :=
  ∀ a b, Quaternion.normSq ((U.valᴴ * V.val) a b) = (1 / 3 : ℝ)

/-- Every pairwise mutually unbiased set of bases is finite of size at most four, and four exist. -/
theorem maximum_four :
    (∀ S : Set Basis, S.Pairwise MutuallyUnbiased → S.Finite ∧ S.ncard ≤ 4) ∧
    (∃ B : Fin 4 → Basis, Function.Injective B ∧ Pairwise (fun i j => MutuallyUnbiased (B i) (B j))) := by
  sorry

end QuaternionicMUB.DimensionThree
