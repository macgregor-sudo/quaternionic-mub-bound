/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.CosineTable.Columns
public import QuaternionicMUB.DimensionThree.CosineTable.TraceWeights

/-! The signed double area of two columns `g^{uv}`, `g^{uw}` vanishes when their pairs share a basis and
every relative phase satisfies the autocorrelation condition. -/

@[expose] public section
noncomputable section
open scoped BigOperators Matrix
open QuaternionicMUB
namespace QuaternionicMUB.DimensionThree

private theorem phase_norm (q : Q) :
    Complex.normSq (phaseA (fun _ => q) 0) + Complex.normSq (phaseB (fun _ => q) 0) =
      Quaternion.normSq q := by
  simp [phaseA, phaseB, Complex.normSq_apply, Quaternion.normSq_def']
  ring

private theorem spin_weight (q : Q) (hq : Quaternion.normSq q = 1) (r k : Fin 2) :
    2 * diagonalSign k * Complex.normSq (spinMatrix q r k) = diagonalSign k +
      diagonalSign r * (2 * Complex.normSq (phaseA (fun _ => q) 0) - 1) := by
  have h := (phase_norm q).trans hq
  fin_cases r <;> fin_cases k <;>
    simp [diagonalSign, spinMatrix, Complex.normSq_conj] <;> linarith

private theorem re_star_mul_flip (x y : ℂ) : (star x * y).re = (x * star y).re := by
  simp [Complex.mul_re]

private theorem signed_entry_sum (M P : ComplexMatrix2) (hP : P * Pᴴ = 1) (u : ℝ) :
    (∑ k, ∑ r, (diagonalSign k + diagonalSign r * u) * (star ((M * P) r k) * P r k).re) =
      realTrace2 (M * conjugatedSignMatrix P) + u * realTrace2 (M * signMatrix) := by
  have hcol : (∑ k, ∑ r, diagonalSign k * (star ((M * P) r k) * P r k).re) =
      realTrace2 (M * conjugatedSignMatrix P) := by
    calc
      _ = realTrace2 (signMatrix * Pᴴ * (M * P)) := by
        rw [realTrace2_diagonal]
        simp only [re_star_mul_flip, mul_comm ((M * P) _ _), Matrix.conjTranspose_apply]
      _ = realTrace2 (M * conjugatedSignMatrix P) := by
        rw [realTrace2_comm]
        simp only [conjugatedSignMatrix, mul_assoc]
  have hrow : (∑ k, ∑ r, diagonalSign r * (star ((M * P) r k) * P r k).re) =
      realTrace2 (M * signMatrix) := by
    rw [Finset.sum_comm]
    calc
      _ = realTrace2 (signMatrix * (M * P) * Pᴴ) := by
        rw [realTrace2_diagonal]
        simp only [re_star_mul_flip, Matrix.conjTranspose_apply]
      _ = _ := by
        rw [mul_assoc signMatrix, mul_assoc M, hP, mul_one, realTrace2_comm]
  simp only [add_mul, Finset.sum_add_distrib]
  rw [hcol, ← hrow]
  simp only [Finset.mul_sum]
  apply congrArg (realTrace2 (M * conjugatedSignMatrix P) + ·)
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro r _
  ring

private theorem spin_trace_J (q : Q) (hq : Quaternion.normSq q = 1) :
    realTrace2 (conjugatedSignMatrix (spinMatrix q) * signMatrix) =
      2 * (2 * Complex.normSq (phaseA (fun _ => q) 0) - 1) := by
  have hn := (phase_norm q).trans hq
  simp only [realTrace2, conjugatedSignMatrix, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.conjTranspose_apply]
  norm_num [signMatrix_eq, spinMatrix, Complex.mul_re, Complex.mul_im, Complex.normSq_apply] at hn ⊢
  nlinarith

private theorem cyclicAreaTrace_value (p q : UnitPhase) (hp : FourierFlat p.val) :
    let P := fun m => spinMatrix (p.val m)
    let Q := fun m => spinMatrix (q.val m)
    4 * cyclicAreaTrace P Q =
      -(∑ m, (realTrace2 (conjugatedSignMatrix (Q m) * conjugatedSignMatrix (P m)) +
        cosineColumn p (m+1) * (2 * cosineColumn q m))) := by
  dsimp only
  let P := fun m => spinMatrix (p.val m)
  let Q := fun m => spinMatrix (q.val m)
  let W := fun m k r => (star ((conjugatedSignMatrix (Q m) * P m) r k) * P m r k).re
  have h := cyclicAreaTrace_entries P Q (forwardEdge_sum_zero hp)
    (fun m => spinMatrix_unit (q.val m) (q.property m))
  change 2 * cyclicAreaTrace P Q =
    -(∑ m, ∑ k, ∑ r, diagonalSign k * Complex.normSq (P (m+1) r k) * W m k r) at h
  have hs (m : Row) :
      (∑ k, ∑ r, 2 * diagonalSign k * Complex.normSq (P (m+1) r k) * W m k r) =
      realTrace2 (conjugatedSignMatrix (Q m) * conjugatedSignMatrix (P m)) +
        cosineColumn p (m+1) * (2 * cosineColumn q m) := by
    simp_rw [P, spin_weight _ (p.property (m+1))]
    change (∑ k, ∑ r, (diagonalSign k + diagonalSign r * cosineColumn p (m+1)) *
        (star ((conjugatedSignMatrix (Q m) * P m) r k) * P m r k).re) = _
    rw [signed_entry_sum _ _ (spinMatrix_unit (p.val m) (p.property m))]
    rw [show realTrace2 (conjugatedSignMatrix (Q m) * signMatrix) = 2 * cosineColumn q m by
      exact spin_trace_J (q.val m) (q.property m)]
  calc
    _ = 2 * (2 * cyclicAreaTrace P Q) := by ring
    _ = -(∑ m, ∑ k, ∑ r, 2 * diagonalSign k * Complex.normSq (P (m+1) r k) * W m k r) := by
      rw [h, mul_neg]
      simp only [Finset.mul_sum, mul_assoc]
    _ = _ := by
      simp_rw [hs]
      rfl

/-- The trace identity for the signed double area (Lemma 1 of the paper): for two phase vectors that each satisfy `FourierFlat`, the
signed double area of `γ(p)` and `γ(q)` is twice the real trace of
`J (∑ m, R m) J ((B 0)ᴴ A 1 - (B 1)ᴴ A 0)`. -/
theorem signed_area_trace_identity :
    ∀ p q : UnitPhase, FourierFlat p.val → FourierFlat q.val →
    let P := fun m => spinMatrix (p.val m)
    let B := forwardEdge (fun m => spinMatrix (q.val m))
    let A := forwardEdge P
    let R := forwardEdge (fun m => (P m)ᴴ * spinMatrix (q.val m))
    let J : ComplexMatrix2 := !![1,0;0,-1]
    signedDoubleArea (cosineColumn p) (cosineColumn q) =
      2 * (Matrix.trace (J * (∑ m, R m) * J * ((B 0)ᴴ * A 1 - (B 1)ᴴ * A 0))).re := by
  intro p q hp hq
  dsimp only
  let P := fun m => spinMatrix (p.val m)
  let Q := fun m => spinMatrix (q.val m)
  let u := cosineColumn p
  let v := cosineColumn q
  simp only [← signMatrix_eq]
  change signedDoubleArea u v = 2 * realTrace2 (signMatrix * (∑ m, relativeEdge P Q m) * signMatrix *
    ((forwardEdge Q 0)ᴴ * forwardEdge P 1 - (forwardEdge Q 1)ᴴ * forwardEdge P 0))
  rw [← cyclicAreaTrace_sub P Q (forwardEdge_sum_zero hp) (forwardEdge_sum_zero hq)]
  have hp' : 4 * cyclicAreaTrace P Q = -(∑ m,
      (realTrace2 (conjugatedSignMatrix (Q m) * conjugatedSignMatrix (P m)) + u (m+1) * (2 * v m))) :=
    cyclicAreaTrace_value p q hp
  have hq' : 4 * cyclicAreaTrace Q P = -(∑ m,
      (realTrace2 (conjugatedSignMatrix (Q m) * conjugatedSignMatrix (P m)) + v (m+1) * (2 * u m))) := by
    have hs (m : Row) : realTrace2 (conjugatedSignMatrix (P m) * conjugatedSignMatrix (Q m)) =
        realTrace2 (conjugatedSignMatrix (Q m) * conjugatedSignMatrix (P m)) := realTrace2_comm _ _
    have h : 4 * cyclicAreaTrace Q P = -(∑ m,
        (realTrace2 (conjugatedSignMatrix (P m) * conjugatedSignMatrix (Q m)) + v (m+1) * (2 * u m))) :=
      cyclicAreaTrace_value q p hq
    simpa only [hs] using h
  have h01 : (0 : Row) + 1 = 1 := by decide
  have h12 : (1 : Row) + 1 = 2 := by decide
  have h20 : (2 : Row) + 1 = 0 := by decide
  simp only [Fin.sum_univ_three, h01, h12, h20] at hp' hq'
  change 4 * cyclicAreaTrace P Q = -( _ + _ + _) at hp'
  change 4 * cyclicAreaTrace Q P = -( _ + _ + _) at hq'
  unfold signedDoubleArea
  linear_combination (hq' - hp') / 2

/-- If all relative phases satisfy the autocorrelation condition, two columns `g^{uv}`, `g^{uw}`
with a common label have zero signed double area. -/
theorem signed_area_eq_zero_of_common_basis {ι : Type*} (P : ι → UnitPhase) (hP : PhaseFamily P)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) :
    signedDoubleArea (pairCosineColumn (P i) (P j)) (pairCosineColumn (P i) (P k)) = 0 :=
  area_vanishes_at_common_basis_of_trace_identity signed_area_trace_identity P hP hij hik

/-- The signed double area vanishes for any two columns whose pairs share a basis label. -/
theorem signed_area_eq_zero_of_edges_sharing_a_basis (P : Fin 4 → UnitPhase) (hP : PhaseFamily P) (e f : Edge)
    (ht : EdgesAdjacent e f) : signedDoubleArea (cosineTable P e) (cosineTable P f) = 0 :=
  area_vanishes_on_adjacent_edges_of_trace_identity signed_area_trace_identity P hP e f ht

end QuaternionicMUB.DimensionThree
