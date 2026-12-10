/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.Share.Family

/-! The invariant `σ` of the triple `I`, `F`, `A(s,t)/√3` (first sentence of Proposition 9). -/

@[expose] public section
noncomputable section
open scoped Matrix
namespace QuaternionicMUB.DimensionThree

local notation "κ" => invRootThree

/-- The overlaps `v_b^* w_c` of the Fourier basis with `A(s,t)/√3`, in coordinates. -/
def oneParameterFourierOverlap (s t : ℝ) : Matrix (Fin 3) (Fin 3) (Quaternion ℝ) :=
  !![⟨(1/2), (s/3), (t/3), 0⟩, ⟨(1/2), (s/3), (t/3), 0⟩, ⟨(1/2), (s/3), (t/3), 0⟩;
    ⟨(-1/2), (s/3), (t/3), 0⟩, ⟨(κ*s/2 + 1/4), (3*κ/4 - s/6), (-t/6), (-κ*t/2)⟩,
      ⟨(-κ*s/2 + 1/4), (-3*κ/4 - s/6), (-t/6), (κ*t/2)⟩;
    ⟨(-1/2), (s/3), (t/3), 0⟩, ⟨(-κ*s/2 + 1/4), (-3*κ/4 - s/6), (-t/6), (κ*t/2)⟩,
      ⟨(κ*s/2 + 1/4), (3*κ/4 - s/6), (-t/6), (-κ*t/2)⟩]

theorem fourierOne_oneParameterBasis_overlap (s t : ℝ) (h : s ^ 2 + t ^ 2 = 3 / 4) :
    (fourierQuartet 1).valᴴ * (oneParameterBasis s t h).val = oneParameterFourierOverlap s t := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, fourierQuartet_one_entry, rootPhase, oneParameterBasis,
      oneParameterMatrix, oneParameterZeta, oneParameterFourierOverlap] <;> constructorm* _ ∧ _ <;> ring_nf <;>
    simp only [invRootThree_sq] <;> ring_nf

/-- The 27 numbers `re ((u_a^* v_b) (v_b^* w_c) (w_c^* u_a))` for `I`, `F`, `A(s,t)/√3`. -/
def oneParameterTripleTable (s t : ℝ) : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  ![![![(s^2/9 + t^2/9 - 1/12), (1/6), (1/6)], ![(s^2/9 + t^2/9 + 1/12), (κ*s/6 + 1/12),
      (-κ*s/6 + 1/12)], ![(s^2/9 + t^2/9 + 1/12), (-κ*s/6 + 1/12), (κ*s/6 + 1/12)]],
    ![![(1/6), (s^2/9 + t^2/9 - 1/12), (1/6)], ![(-κ*s/6 + 1/12), (s^2/9 + t^2/9 + 1/12),
      (κ*s/6 + 1/12)], ![(κ*s/6 + 1/12), (s^2/9 + t^2/9 + 1/12), (-κ*s/6 + 1/12)]],
    ![![(1/6), (1/6), (s^2/9 + t^2/9 - 1/12)], ![(κ*s/6 + 1/12), (-κ*s/6 + 1/12),
      (s^2/9 + t^2/9 + 1/12)], ![(-κ*s/6 + 1/12), (κ*s/6 + 1/12), (s^2/9 + t^2/9 + 1/12)]]]

theorem oneParameterTriple_term (s t : ℝ) (h : s ^ 2 + t ^ 2 = 3 / 4) (a b c : Fin 3) :
    (((1 : Basis).valᴴ * (fourierQuartet 1).val) a b *
        ((fourierQuartet 1).valᴴ * (oneParameterBasis s t h).val) b c *
        ((oneParameterBasis s t h).valᴴ * (1 : Basis).val) c a).re = oneParameterTripleTable s t a b c := by
  rw [fourierOne_oneParameterBasis_overlap, show (1 : Basis).val = 1 from rfl, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_apply, fourierQuartet_one_entry]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [rootPhase, oneParameterBasis, oneParameterMatrix, oneParameterZeta, oneParameterFourierOverlap, oneParameterTripleTable] <;> ring_nf <;>
    simp only [invRootThree_sq, invRootThree_pow_three] <;> ring_nf

/-- Proposition 9, first sentence: `σ(I, F, A(s,t)/√3) = 1 - (2/3) t^2`. -/
theorem share_one_fourier_oneParameterBasis (s t : ℝ) (h : s ^ 2 + t ^ 2 = 3 / 4) :
    share 1 (fourierQuartet 1) (oneParameterBasis s t h) = 1 - 2 / 3 * t ^ 2 := by
  unfold share
  simp only [oneParameterTriple_term]
  simp only [Fin.sum_univ_three, oneParameterTripleTable, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring_nf
  simp only [invRootThree_sq]
  ring_nf
  linear_combination ((4 * (s ^ 2 + t ^ 2) + 1) / 6) * h

end QuaternionicMUB.DimensionThree
