/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.Dependence.CoordinateTrace

/-! For three pairwise unbiased bases, some choice of columns is right-linearly dependent exactly when for some choice the product of the three rank-one projections has trace with zero real part. -/

@[expose] public section
noncomputable section
open scoped Matrix
open QuaternionicMUB
namespace QuaternionicMUB.DimensionThree

private theorem rightDependent_transport_forward (L U V W : QBasis) (h : HasDependentRays U V W) :
    HasDependentRays (L.transport U) (L.transport V) (L.transport W) := by
  obtain ⟨a, b, c, x, y, z, hnonzero, h⟩ := h
  refine ⟨a, b, c, x, y, z, hnonzero, ?_⟩
  have hz : (fun m => U.column a m * x) + (fun m => V.column b m * y) +
      (fun m => W.column c m * z) = (0 : QVec) := funext h
  have hmap := congrArg (matrixAction L.matᴴ) hz
  simp only [map_add, matrixAction_right_mul, map_zero, ← QBasis.transport_column] at hmap
  exact fun m => congrFun hmap m

theorem dependent_rays_iff_after_unitary_transport (L U V W : QBasis) :
    HasDependentRays (L.transport U) (L.transport V) (L.transport W) ↔ HasDependentRays U V W := by
  have back (T : QBasis) : L.adjoint.transport (L.transport T) = T := by
    apply QBasis.eq_of_mat_eq
    change (L.matᴴ)ᴴ * (L.matᴴ * T.mat) = T.mat
    rw [Matrix.conjTranspose_conjTranspose, ← mul_assoc, L.mul_adjoint, one_mul]
  exact ⟨fun h => by simpa only [back] using rightDependent_transport_forward L.adjoint _ _ _ h,
    rightDependent_transport_forward L U V W⟩

private theorem next_rows (t : Row) : t ≠ t + 1 ∧ t ≠ t + 2 ∧ t + 1 ≠ t + 2 :=
  (by decide : ∀ t : Row, t ≠ t + 1 ∧ t ≠ t + 2 ∧ t + 1 ≠ t + 2) t

private theorem row_cases (t m : Row) : m = t ∨ m = t + 1 ∨ m = t + 2 :=
  (by decide : ∀ t m : Row, m = t ∨ m = t + 1 ∨ m = t + 2) t m

private theorem normalize_relation (v w y z : Q) (hv : Quaternion.normSq v = 1 / 3) :
    star v * (v * y + w * z) = ((1 / 3 : ℝ) : Q) * y + (star v * w) * z := by
  simp only [mul_add, ← mul_assoc, Quaternion.star_mul_self, hv]

/-- With a column of the standard basis selected, the restrictions of the other two columns to the
remaining rows are proportional over the quaternions exactly when the products `conj(v_m) w_m`
agree on those two rows. -/
private theorem coordinate_relation_iff_overlap (v w : Row → Q) (t : Row)
    (hv : ∀ m, Quaternion.normSq (v m) = 1 / 3) :
    (∃ x y z : Q, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ ∀ m : Row,
      (if m = t then 1 else 0) * x + v m * y + w m * z = 0) ↔
      star (v (t + 1)) * w (t + 1) = star (v (t + 2)) * w (t + 2) := by
  let r := t + 1
  let s := t + 2
  rcases next_rows t with ⟨htr, hts, _⟩
  let overlap (m : Row) := star (v m) * w m
  have v_ne (m : Row) : v m ≠ 0 := by
    intro h
    have hm := hv m
    rw [h, map_zero] at hm
    norm_num at hm
  constructor
  · rintro ⟨x, y, z, hnonzero, relation⟩
    have restricted (m : Row) (hm : m ≠ t) : v m * y + w m * z = 0 := by
      simpa only [ite_eq_right hm, zero_mul, zero_add] using relation m
    have z_ne : z ≠ 0 := by
      intro hz
      have hy' := restricted r htr.symm
      rw [hz, mul_zero, add_zero] at hy'
      have hy := (mul_eq_zero.mp hy').resolve_left (v_ne r)
      have hx : x = 0 := by simpa [hy, hz] using relation t
      simp [hx, hy, hz] at hnonzero
    have normalized (m : Row) (hm : m ≠ t) : ((1 / 3 : ℝ) : Q) * y + overlap m * z = 0 := by
      rw [← normalize_relation (v m) (w m) y z (hv m), restricted m hm, mul_zero]
    have heq := add_left_cancel ((normalized r htr.symm).trans (normalized s hts.symm).symm)
    have hsub : (overlap r - overlap s) * z = 0 := by rw [sub_mul, heq, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right z_ne)
  · intro hmatch
    let k : Q := ((1 / 3 : ℝ) : Q)
    have k_ne : k ≠ 0 := by
      intro hk
      have hre : (1 / 3 : ℝ) = 0 := by
        simpa only [k, Quaternion.re_coe, Quaternion.re_zero] using congrArg (fun q : Q => q.re) hk
      norm_num at hre
    let y := -(k⁻¹ * overlap r)
    let x := -(v t * y + w t)
    have solve (m : Row) (hm : overlap m = overlap r) : v m * y + w m * 1 = 0 := by
      have hmap : star (v m) * (v m * y + w m * 1) = 0 := by
        rw [normalize_relation (v m) (w m) y 1 (hv m)]
        change k * y + overlap m * 1 = 0
        rw [hm, mul_one]
        dsimp only [y]
        rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ k_ne, one_mul, neg_add_cancel]
      exact (mul_eq_zero.mp hmap).resolve_left (by simpa only [star_eq_zero] using v_ne m)
    refine ⟨x, y, 1, Or.inr (Or.inr one_ne_zero), ?_⟩
    intro m
    rcases row_cases t m with rfl | rfl | rfl
    · rw [ite_eq_left rfl, one_mul, mul_one, add_assoc]
      exact neg_add_cancel _
    · simpa only [ite_eq_right htr.symm, zero_mul, zero_add] using solve r rfl
    · simpa only [ite_eq_right hts.symm, zero_mul, zero_add] using solve s hmatch.symm

private theorem coordinate_relation_iff_trace (V W : QBasis)
    (h : IsUnbiasedTriple QBasis.coordinate V W) (t b c : Row) :
    (∃ x y z : Q, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ ∀ m : Row,
      QBasis.coordinate.mat m t * x + V.mat m b * y + W.mat m c * z = 0) ↔
      traceForm (jordan (QBasis.coordinate.point t) (V.point b)) (W.point c) = 0 := by
  let v := V.column b
  let w := W.column c
  have hv (m : Row) : Quaternion.normSq (v m) = 1 / 3 := by
    change Quaternion.normSq (V.mat m b) = _
    simpa only [coordinate_column_inner] using h.1 m b
  change (∃ x y z : Q, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ ∀ m : Row,
    (1 : QMat) m t * x + v m * y + w m * z = 0) ↔ _
  simp only [Matrix.one_apply]
  rw [coordinate_relation_iff_overlap v w t hv]
  obtain ⟨htr, hts, hrs⟩ := next_rows t
  have identity := twice_coordinate_trace_eq_row_overlap_difference V W h t (t + 1) (t + 2) b c htr hts hrs
  change 2 * traceForm (jordan (QBasis.coordinate.point t) (V.point b)) (W.point c) =
    Quaternion.normSq (star (v (t + 1)) * w (t + 1) - star (v (t + 2)) * w (t + 2)) at identity
  constructor
  · intro eq
    rw [eq, sub_self, map_zero] at identity
    linarith
  · intro trace_zero
    rw [trace_zero, mul_zero] at identity
    exact sub_eq_zero.mp (Quaternion.normSq_eq_zero.mp identity.symm)

/-- A triple of pairwise mutually unbiased bases admits a right-linearly dependent choice of rays exactly
when some product of three rank-one projections, one per basis, has trace with zero real part. -/
theorem dependent_rays_iff_zero_triple_trace :
    ∀ U V W : QBasis, IsUnbiasedTriple U V W → (HasDependentRays U V W ↔ HasZeroTripleTrace U V W) := by
  intro U V W h
  have hunbiased : IsUnbiasedTriple QBasis.coordinate (U.transport V) (U.transport W) := by
    have huv := (U.transport_mutuallyUnbiased U V).mpr h.1
    have huw := (U.transport_mutuallyUnbiased U W).mpr h.2.1
    rw [QBasis.transport_self] at huv huw
    exact ⟨huv, huw, (U.transport_mutuallyUnbiased V W).mpr h.2.2⟩
  have transported := dependent_rays_iff_after_unitary_transport U U V W
  have trace : HasZeroTripleTrace (U.transport U) (U.transport V) (U.transport W) ↔ HasZeroTripleTrace U V W := by
    simp only [HasZeroTripleTrace, QBasis.transport_point, ← unitaryConjugate_jordan, traceForm_unitaryConjugate]
  rw [QBasis.transport_self] at transported trace
  have coordinate :
      HasDependentRays QBasis.coordinate (U.transport V) (U.transport W) ↔
        HasZeroTripleTrace QBasis.coordinate (U.transport V) (U.transport W) := by
    simp only [HasDependentRays, HasZeroTripleTrace, coordinate_relation_iff_trace _ _ hunbiased]
  exact transported.symm.trans (coordinate.trans trace)

end QuaternionicMUB.DimensionThree
