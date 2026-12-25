/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.Bases
public import ThirteenPlanes.Quaternionic.Transforms

@[expose] public section
noncomputable section

open scoped Matrix
open QuaternionicMUB

namespace QuaternionicMUB.DimensionThree

/-- The unitary subtype `Basis` of the statement in `Challenge.lean` and the basis type `QBasis` of
`cartan-cubic-planes` carry the same matrix and the same two unitarity equations. -/
def basisEquivQBasis : Basis ≃ QBasis where
  toFun U := ⟨U.val, (Unitary.mem_iff.mp U.property).1, (Unitary.mem_iff.mp U.property).2⟩
  invFun U := ⟨U.mat, Unitary.mem_iff.mpr ⟨U.adjoint_mul, U.mul_adjoint⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := QBasis.eq_of_mat_eq rfl

/-- Unbiasedness with either type uses the same entry of the product of two bases. -/
theorem basisEquivQBasis_unbiased (U V : Basis) :
    (basisEquivQBasis U).MutuallyUnbiased (basisEquivQBasis V) ↔ MutuallyUnbiased U V :=
  Iff.rfl

end QuaternionicMUB.DimensionThree
