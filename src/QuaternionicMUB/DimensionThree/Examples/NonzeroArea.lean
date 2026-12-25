/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.CosineTable.SignedArea

/-! Two phase vectors that each satisfy `FourierFlat` but for which `γ(p)` and `γ(q)` have
nonzero signed double area. -/

@[expose] public section
noncomputable section

open QuaternionicMUB QuaternionicMUB.DimensionThree
open scoped Matrix

namespace QuaternionicMUB.DimensionThree.Examples

private def w : Q := ⟨-1 / 2, 0, Real.sqrt 3 / 2, 0⟩

private theorem w_norm : Quaternion.normSq w = 1 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [w, Quaternion.normSq_def']
  nlinarith only [hs]

private def p : UnitPhase := ⟨![1, 1, w], by
  intro m
  fin_cases m <;> simp [w_norm]⟩

private def q : UnitPhase := ⟨![w, 1, 1], by
  intro m
  fin_cases m <;> simp [w_norm]⟩

private theorem p_flat : FourierFlat p.val := by
  constructor <;> apply Complex.ext <;>
    norm_num [p, w, Heron.correlation, phaseA, phaseB, Complex.mul_re, Complex.mul_im]

private theorem q_flat : FourierFlat q.val := by
  constructor <;> apply Complex.ext <;>
    norm_num [q, w, Heron.correlation, phaseA, phaseB, Complex.mul_re, Complex.mul_im]

/-- A nonzero signed double area when each phase vector, but not their relative phase, satisfies the
autocorrelation condition. -/
theorem nonzero_area : ∃ p q : UnitPhase, FourierFlat p.val ∧ FourierFlat q.val ∧
    signedDoubleArea (cosineColumn p) (cosineColumn q) = 9 / 4 := by
  refine ⟨p, q, p_flat, q_flat, ?_⟩
  norm_num [p, q, w, cosineColumn, signedDoubleArea, phaseA, Complex.normSq_apply]

/-- The right-hand side of the trace identity for the signed double area has the same value in this example. -/
private theorem trace_side_value :
    let P := fun m => spinMatrix (p.val m)
    let Q := fun m => spinMatrix (q.val m)
    2 * realTrace2 (signMatrix * (∑ m, relativeEdge P Q m) * signMatrix *
      ((forwardEdge Q 0)ᴴ * forwardEdge P 1 - (forwardEdge Q 1)ᴴ * forwardEdge P 0)) = 9 / 4 := by
  dsimp only
  have h := signed_area_trace_identity p q p_flat q_flat
  dsimp only at h
  simp only [← signMatrix_eq] at h
  calc
    _ = signedDoubleArea (cosineColumn p) (cosineColumn q) := by
      simpa only [relativeEdge, realTrace2] using h.symm
    _ = 9 / 4 := by norm_num [p, q, w, cosineColumn, signedDoubleArea, phaseA, Complex.normSq_apply]

end QuaternionicMUB.DimensionThree.Examples
