/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.CosineTable.TraceIdentities

/-! The identity for entrywise products, and the cancellation of terms summed over `m` modulo three, in the proof of the trace identity for the signed double area. -/

@[expose] public section
noncomputable section
open scoped BigOperators Matrix
namespace QuaternionicMUB.DimensionThree

private def entryConj (X : ComplexMatrix2) : ComplexMatrix2 := X.map (starRingEnd ℂ)

private theorem entryConj_adjoint (X : ComplexMatrix2) : (entryConj X)ᴴ = entryConj Xᴴ := by
  ext i j
  simp only [entryConj, Matrix.conjTranspose_apply, Matrix.map_apply, starRingEnd_apply]

private theorem entryConj_mul (X Y : ComplexMatrix2) : entryConj (X * Y) = entryConj X * entryConj Y := by
  exact Matrix.map_mul (f := starRingEnd ℂ)

private theorem entryConj_J : entryConj signMatrix = signMatrix := by
  rw [signMatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [entryConj]

/-- The terms with two different inner indices cancel by the signs of J. -/
private theorem hadamard_contraction (X Y Z W : ComplexMatrix2) :
    (2 : ℂ) • ((X.hadamard Y) * signMatrix * (Z.hadamard W)) =
      (X * signMatrix * Z).hadamard (Y * W) + (X * Z).hadamard (Y * signMatrix * W) := by
  ext i j
  simp [signMatrix_eq, Matrix.hadamard_apply, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul]
  ring

def conjugatedSignMatrix (Q : ComplexMatrix2) : ComplexMatrix2 := Q * signMatrix * Qᴴ

theorem conjugatedSignMatrix_adjoint (Q : ComplexMatrix2) : (conjugatedSignMatrix Q)ᴴ = conjugatedSignMatrix Q := by
  simp only [conjugatedSignMatrix, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    signMatrix_adjoint, mul_assoc]

private theorem edge_contraction (P Q P' Q' : ComplexMatrix2) (hQ : Q * Qᴴ = 1) (hQ' : Q' * Q'ᴴ = 1) :
    (2 : ℂ) • (((Pᴴ * Q).hadamard (entryConj (P'ᴴ * Q'))) * signMatrix *
      ((Q.hadamard (entryConj Q'))ᴴ)) =
    (Pᴴ * conjugatedSignMatrix Q).hadamard (entryConj P'ᴴ) +
      Pᴴ.hadamard (entryConj (P'ᴴ * conjugatedSignMatrix Q')) := by
  rw [Matrix.conjTranspose_hadamard, Matrix.hadamard_comm (entryConj Q')ᴴ (Qᴴ), entryConj_adjoint,
    hadamard_contraction, ← entryConj_mul]
  have hq : Pᴴ * Q * Qᴴ = Pᴴ := by rw [mul_assoc, hQ, mul_one]
  have hq' : P'ᴴ * Q' * Q'ᴴ = P'ᴴ := by rw [mul_assoc, hQ', mul_one]
  rw [hq, hq']
  have hJ : entryConj (P'ᴴ * Q') * signMatrix * entryConj Q'ᴴ =
      entryConj (P'ᴴ * conjugatedSignMatrix Q') := by
    rw [← entryConj_J, ← entryConj_mul, ← entryConj_mul]
    simp only [conjugatedSignMatrix, mul_assoc]
  rw [hJ]
  simp only [conjugatedSignMatrix, mul_assoc]

theorem realTrace2_diagonal (U A : ComplexMatrix2) :
    realTrace2 (signMatrix * U * A) =
      ∑ k, ∑ r, diagonalSign k * (U k r * A r k).re := by
  rw [mul_assoc]
  simp only [realTrace2, Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [signMatrix, Matrix.diagonal_mul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Matrix.mul_apply, Complex.re_sum, Finset.mul_sum]

private theorem areaRealTrace_two (A : ComplexMatrix2) : realTrace2 ((2 : ℂ) • A) = 2 * realTrace2 A := by
  simp [realTrace2, Matrix.trace_smul, smul_eq_mul, Complex.mul_re]

private theorem adjoint_spin_mul_apply (P Q : ComplexMatrix2) (r k : Fin 2) :
    (Pᴴ * conjugatedSignMatrix Q) k r = star ((conjugatedSignMatrix Q * P) r k) := by
  have h := congrFun (congrFun (Matrix.conjTranspose_mul (conjugatedSignMatrix Q) P) k) r
  simpa only [Matrix.conjTranspose_apply, conjugatedSignMatrix_adjoint] using h.symm

private theorem trace_entry_expand (P Q : Row → ComplexMatrix2) (hQ : ∀ m, Q m * (Q m)ᴴ = 1) (m : Row) :
    let n := m+1
    let o := n+1
    let H := fun i => conjugatedSignMatrix (Q i) * P i
    2 * realTrace2 (signMatrix * relativeEdge P Q m * signMatrix * (forwardEdge Q m)ᴴ *
        forwardEdge P n) =
      ∑ k, ∑ r, diagonalSign k *
        ((star (H m r k) * P n r k + star (P m r k) * H n r k) *
          (P n r k * star (P o r k))).re := by
  dsimp only
  let U := relativeEdge P Q m * signMatrix * (forwardEdge Q m)ᴴ
  let A := forwardEdge P (m+1)
  have hc := edge_contraction (P m) (Q m) (P (m+1)) (Q (m+1)) (hQ m) (hQ (m+1))
  change (2 : ℂ) • U = _ at hc
  have ht : 2 * realTrace2 (signMatrix * U * A) = realTrace2 (signMatrix * ((2 : ℂ) • U) * A) := by
    rw [mul_smul_comm, smul_mul_assoc, areaRealTrace_two]
  calc
    _ = 2 * realTrace2 (signMatrix * U * A) := by simp only [U, A, mul_assoc]
    _ = _ := by
      rw [ht, hc, realTrace2_diagonal]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro r _
      simp only [Matrix.add_apply, Matrix.hadamard_apply, adjoint_spin_mul_apply,
        Matrix.conjTranspose_apply, entryConj, Matrix.map_apply, starRingEnd_apply, star_star,
        forwardEdge, A]

private theorem erase_by_correlation (a b c h : ℂ)
    (hc : a * star b + b * star c + c * star a = 0) :
    (star h * b * (b * star c + c * star a)).re =
      -(Complex.normSq b * (star h * a).re) := by
  have he : b * star c + c * star a = -(a * star b) := by linear_combination hc
  rw [he]
  have hb : b * star b = (Complex.normSq b : ℂ) := Complex.mul_conj b
  have hm : star h * b * -(a * star b) = -(b * star b) * (star h * a) := by ring
  rw [hm, hb]
  simp [Complex.mul_re]

private theorem scalar_cyclic (z h : Row → ℂ) (hz : ∑ m, z m * star (z (m+1)) = 0) :
    (∑ m, ((star (h m) * z (m+1) + star (z m) * h (m+1)) *
      (z (m+1) * star (z ((m+1)+1)))).re) =
      -(∑ m, Complex.normSq (z (m+1)) * (star (h m) * z m).re) := by
  have h01 : (0 : Row) + 1 = 1 := by decide
  have h12 : (1 : Row) + 1 = 2 := by decide
  have h20 : (2 : Row) + 1 = 0 := by decide
  have hc : z 0 * star (z 1) + z 1 * star (z 2) + z 2 * star (z 0) = 0 := by
    simpa only [Fin.sum_univ_three, h01, h12, h20] using hz
  have hrot (a b c d : ℂ) : (star a * b * (c * star d)).re =
      (star b * d * (a * star c)).re := by
    rw [← Complex.conj_re (star a * b * (c * star d))]
    congr 1
    simp only [← Complex.star_def, star_mul, star_star]
    ring
  have hexp : (∑ m, ((star (h m) * z (m+1) + star (z m) * h (m+1)) *
      (z (m+1) * star (z ((m+1)+1)))).re) =
      ∑ m, (star (h m) * z (m+1) *
        (z (m+1) * star (z ((m+1)+1)) + z ((m+1)+1) * star (z m))).re := by
    simp only [Fin.sum_univ_three, h01, h12, h20]
    simp only [add_mul, mul_add, Complex.add_re]
    rw [hrot (z 0) (h 1) (z 1) (z 2), hrot (z 1) (h 2) (z 2) (z 0),
      hrot (z 2) (h 0) (z 0) (z 1)]
    ring
  rw [hexp, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro m _
  apply erase_by_correlation
  fin_cases m
  · exact hc
  · change z 1 * star (z 2) + z 2 * star (z 0) + z 0 * star (z 1) = 0
    linear_combination hc
  · change z 2 * star (z 0) + z 0 * star (z 1) + z 1 * star (z 2) = 0
    linear_combination hc

theorem cyclicAreaTrace_entries (P Q : Row → ComplexMatrix2)
    (hP : ∑ m, forwardEdge P m = 0) (hQ : ∀ m, Q m * (Q m)ᴴ = 1) :
    2 * cyclicAreaTrace P Q =
      -(∑ m, ∑ k, ∑ r, diagonalSign k * Complex.normSq (P (m+1) r k) *
        (star ((conjugatedSignMatrix (Q m) * P m) r k) * P m r k).re) := by
  let H := fun m => conjugatedSignMatrix (Q m) * P m
  let uncancelled := fun (m : Row) (k r : Fin 2) =>
    ((star (H m r k) * P (m+1) r k + star (P m r k) * H (m+1) r k) *
      (P (m+1) r k * star (P ((m+1)+1) r k))).re
  let normWeighted := fun (m : Row) (k r : Fin 2) =>
    Complex.normSq (P (m+1) r k) * (star (H m r k) * P m r k).re
  calc
    _ = ∑ m, ∑ k, ∑ r, diagonalSign k * uncancelled m k r := by
      rw [cyclicAreaTrace, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun m _ => trace_entry_expand P Q hQ m)
    _ = ∑ k, ∑ r, diagonalSign k * ∑ m, uncancelled m k r := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ k, ∑ r, diagonalSign k * -(∑ m, normWeighted m k r) := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro r _
      congr 1
      apply scalar_cyclic (fun m => P m r k) (fun m => H m r k)
      have hs := congrFun (congrFun hP r) k
      simpa only [Matrix.sum_apply, Matrix.zero_apply, forwardEdge, Matrix.hadamard_apply,
        Matrix.map_apply] using hs
    _ = -(∑ k, ∑ r, ∑ m, diagonalSign k * normWeighted m k r) := by
      simp only [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
    _ = -(∑ k, ∑ m, ∑ r, diagonalSign k * normWeighted m k r) := by
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      exact Finset.sum_comm
    _ = _ := by
      congr 1
      simp only [normWeighted, ← mul_assoc]
      exact Finset.sum_comm

end QuaternionicMUB.DimensionThree
