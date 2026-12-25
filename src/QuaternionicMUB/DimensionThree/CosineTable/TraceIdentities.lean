/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.Fourier.PhaseGeometry

/-! Two-by-two trace algebra for the trace identity for the signed double area. -/

@[expose] public section
noncomputable section
open scoped BigOperators Matrix
namespace QuaternionicMUB.DimensionThree

/-- The diagonal entries of `J = diag(1, -1)`. -/
def diagonalSign (i : Fin 2) : ℝ := if i = 0 then 1 else -1

def signMatrix : ComplexMatrix2 := Matrix.diagonal fun i => (diagonalSign i : ℂ)

theorem signMatrix_eq : signMatrix = !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [signMatrix, diagonalSign]

@[simp] theorem signMatrix_adjoint : signMatrixᴴ = signMatrix := by
  rw [signMatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

def realTrace2 (A : ComplexMatrix2) : ℝ := (Matrix.trace A).re

theorem realTrace2_adjoint (A : ComplexMatrix2) : realTrace2 Aᴴ = realTrace2 A := by
  simp [realTrace2, Matrix.trace_conjTranspose]

theorem realTrace2_comm (A B : ComplexMatrix2) : realTrace2 (A * B) = realTrace2 (B * A) := by
  unfold realTrace2
  rw [Matrix.trace_mul_comm]

theorem realTrace2_sub (A B : ComplexMatrix2) :
    realTrace2 (A - B) = realTrace2 A - realTrace2 B := by
  simp [realTrace2, Matrix.trace_sub]

theorem realTrace2_sum {ι : Type*} (s : Finset ι) (f : ι → ComplexMatrix2) :
    realTrace2 (∑ i ∈ s, f i) = ∑ i ∈ s, realTrace2 (f i) := by
  simp [realTrace2, Matrix.trace_sum, Complex.re_sum]

def relativeEdge (P Q : Row → ComplexMatrix2) : Row → ComplexMatrix2 :=
  forwardEdge (fun m => (P m)ᴴ * Q m)

def cyclicAreaTrace (P Q : Row → ComplexMatrix2) : ℝ :=
  ∑ m, realTrace2 (signMatrix * relativeEdge P Q m * signMatrix *
    (forwardEdge Q m)ᴴ * forwardEdge P (m+1))

private theorem forwardEdge_adjoint (P : Row → ComplexMatrix2) (m : Row) :
    forwardEdge (fun i => (P i)ᴴ) m = (forwardEdge P m)ᴴ := by
  ext i j
  simp only [forwardEdge, Matrix.hadamard_apply, Matrix.map_apply,
    Matrix.conjTranspose_apply, star_mul, star_star]
  ring

private theorem relativeEdge_swap (P Q : Row → ComplexMatrix2) (m : Row) :
    relativeEdge Q P m = (relativeEdge P Q m)ᴴ := by
  unfold relativeEdge
  rw [← forwardEdge_adjoint]
  congr 1
  funext i
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

private theorem realTrace_swapped_term (R A B : ComplexMatrix2) :
    realTrace2 (signMatrix * Rᴴ * signMatrix * Aᴴ * B) =
      realTrace2 (signMatrix * R * signMatrix * Bᴴ * A) := by
  rw [← realTrace2_adjoint (signMatrix * Rᴴ * signMatrix * Aᴴ * B)]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, signMatrix_adjoint]
  calc
    _ = realTrace2 ((Bᴴ * A) * (signMatrix * R * signMatrix)) := by simp only [mul_assoc]
    _ = _ := by rw [realTrace2_comm]; simp only [mul_assoc]

private theorem edgeBracket_constant (A B : Row → ComplexMatrix2) (hA : ∑ m, A m = 0)
    (hB : ∑ m, B m = 0) (m : Row) :
    (B m)ᴴ * A (m+1) - (B (m+1))ᴴ * A m = (B 0)ᴴ * A 1 - (B 1)ᴴ * A 0 := by
  simp only [Fin.sum_univ_three] at hA hB
  have ha : A 2 = -(A 0 + A 1) := eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact hA)
  have hb : B 2 = -(B 0 + B 1) := eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact hB)
  fin_cases m
  · rfl
  · change (B 1)ᴴ * A 2 - (B 2)ᴴ * A 1 = _
    rw [ha, hb]
    simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_add]
    noncomm_ring
  · change (B 2)ᴴ * A 0 - (B 0)ᴴ * A 2 = _
    rw [ha, hb]
    simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_add]
    noncomm_ring

/-- When `∑ m, E_m(P) = 0` and `∑ m, E_m(Q) = 0`, with `E_m(P) = P_m ⊙ conj P_{m+1}`
(`forwardEdge`), the difference `Φ(P,Q) - Φ(Q,P)`, where `Φ(P,Q)` is the sum in the paper
`∑ m, re tr (signMatrix (relativeEdge P Q m) signMatrix (forwardEdge Q m)ᴴ forwardEdge P (m+1))`,
is the real trace of
`signMatrix (∑ m, relativeEdge P Q m) signMatrix W` for the single matrix
`W = (forwardEdge Q 0)ᴴ forwardEdge P 1 - (forwardEdge Q 1)ᴴ forwardEdge P 0`. -/
theorem cyclicAreaTrace_sub (P Q : Row → ComplexMatrix2) (hP : ∑ m, forwardEdge P m = 0)
    (hQ : ∑ m, forwardEdge Q m = 0) :
    cyclicAreaTrace P Q - cyclicAreaTrace Q P = realTrace2
      (signMatrix * (∑ m, relativeEdge P Q m) * signMatrix *
        ((forwardEdge Q 0)ᴴ * forwardEdge P 1 - (forwardEdge Q 1)ᴴ * forwardEdge P 0)) := by
  have hs (m : Row) :
      realTrace2 (signMatrix * relativeEdge Q P m * signMatrix * (forwardEdge P m)ᴴ *
        forwardEdge Q (m+1)) =
      realTrace2 (signMatrix * relativeEdge P Q m * signMatrix * (forwardEdge Q (m+1))ᴴ *
        forwardEdge P m) := by
    rw [relativeEdge_swap Q P, realTrace_swapped_term]
  unfold cyclicAreaTrace
  simp_rw [hs]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, realTrace2_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [← realTrace2_sub, ← edgeBracket_constant _ _ hP hQ m, mul_sub]
  simp only [mul_assoc]

end QuaternionicMUB.DimensionThree
