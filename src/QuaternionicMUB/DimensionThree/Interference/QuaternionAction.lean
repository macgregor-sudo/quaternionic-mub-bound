/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.Fourier.PhaseGeometry

@[expose] public section
noncomputable section
open scoped BigOperators Matrix
open QuaternionicMUB
namespace QuaternionicMUB.DimensionThree

section Coordinates

/-- A Euclidean three-vector as a purely imaginary quaternion. -/
def pureQuaternion : EuclideanThreeSpace →ₗ[ℝ] Q where
  toFun v := ⟨0, v 0, v 1, v 2⟩
  map_add' v w := by ext <;> simp
  map_smul' r v := by ext <;> simp

/-- The three imaginary coordinates in the Euclidean norm. -/
def imaginaryCoordinates (q : Q) : EuclideanThreeSpace :=
  WithLp.toLp 2 ![q.imI, q.imJ, q.imK]

@[simp] theorem pureQuaternion_re (v : EuclideanThreeSpace) : (pureQuaternion v).re = 0 := rfl
@[simp] theorem pureQuaternion_imI (v : EuclideanThreeSpace) : (pureQuaternion v).imI = v 0 := rfl
@[simp] theorem pureQuaternion_imJ (v : EuclideanThreeSpace) : (pureQuaternion v).imJ = v 1 := rfl
@[simp] theorem pureQuaternion_imK (v : EuclideanThreeSpace) : (pureQuaternion v).imK = v 2 := rfl

theorem pureQuaternion_imaginaryCoordinates {q : Q} (hq : q.re = 0) :
    pureQuaternion (imaginaryCoordinates q) = q := by
  ext
  · exact hq.symm
  all_goals rfl

@[simp] theorem imaginaryCoordinates_pureQuaternion (v : EuclideanThreeSpace) :
    imaginaryCoordinates (pureQuaternion v) = v := by
  apply (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective
  funext i
  fin_cases i <;> rfl

private theorem euclidean_inner_coords (u v : EuclideanThreeSpace) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, mul_comm]

theorem pureQuaternion_normSq (v : EuclideanThreeSpace) :
    Quaternion.normSq (pureQuaternion v) = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, euclidean_inner_coords, Quaternion.normSq_def']
  simp only [pureQuaternion_re, pureQuaternion_imI, pureQuaternion_imJ, pureQuaternion_imK,
    zero_pow (by decide : 2 ≠ 0), zero_add]
  ring

theorem inner_imaginaryCoordinates_eq_dotQ (p q : Q) (hp : p.re = 0) :
    inner ℝ (imaginaryCoordinates p) (imaginaryCoordinates q) = quaternionInner p q := by
  rw [euclidean_inner_coords]
  simp [imaginaryCoordinates, quaternionInner, hp]

theorem hopfImage_eq_imaginaryCoordinates (p : Q) :
    hopfImage p = imaginaryCoordinates (p * qi * star p) := rfl

end Coordinates

section QuaternionIdentities

theorem unit_mul_conjugate (p : Q) (hp : Quaternion.normSq p = 1) : p * star p = 1 := by
  simp [Quaternion.self_mul_star, hp]

theorem conjugate_mul_unit (p : Q) (hp : Quaternion.normSq p = 1) : star p * p = 1 := by
  simp [Quaternion.star_mul_self, hp]

theorem realPart_conjugate_by_unit (p y : Q) (hp : Quaternion.normSq p = 1) :
    (p * y * star p).re = y.re := by
  rw [quaternion_re_mul_comm (p * y) (star p), ← mul_assoc, conjugate_mul_unit p hp, one_mul]

theorem quaternionInner_rephase (x p q z : Q) : quaternionInner x (p * z * star q) = quaternionInner (star p * x * q) z := by
  simp only [quaternionInner, star_mul, star_star]
  rw [show star x * (p * z * star q) = (star x * p * z) * star q by simp only [mul_assoc],
    quaternion_re_mul_comm (star x * p * z) (star q)]
  simp only [mul_assoc]

theorem quaternionInner_conjugate (p y z : Q) (hp : Quaternion.normSq p = 1) :
    quaternionInner (p * y * star p) (p * z * star p) = quaternionInner y z := by
  rw [quaternionInner_rephase]
  have h : star p * (p * y * star p) * p = y := by
    rw [← mul_assoc (star p) (p * y) (star p), ← mul_assoc (star p) p y,
      conjugate_mul_unit p hp, one_mul, mul_assoc, conjugate_mul_unit p hp, mul_one]
  rw [h]

/-- Conjugation by an imaginary quaternion `n` is `|n|²` times the half-turn about the line of `n`. -/
theorem pureQuaternion_axial (n v : EuclideanThreeSpace) :
    pureQuaternion n * pureQuaternion v * star (pureQuaternion n) =
      (2 * inner ℝ n v) • pureQuaternion n - ‖n‖ ^ 2 • pureQuaternion v := by
  rw [euclidean_inner_coords, ← pureQuaternion_normSq, Quaternion.normSq_def']
  ext <;> simp <;> ring

private theorem qi_conj_diagonal (y : Q) (hy : Quaternion.normSq y = 1) :
    quaternionInner qi (y * qi * star y) = 2 * (y.re ^ 2 + y.imI ^ 2) - 1 := by
  rw [Quaternion.normSq_def'] at hy
  simp [quaternionInner, qi]
  nlinarith [hy]

private theorem dot_complex_phase_sum (y : Q) :
    (∑ k, quaternionInner y (quaternionOfComplexPair (complexPhase k) 0) ^ 2) =
      (3 / 2 : ℝ) * (y.re ^ 2 + y.imI ^ 2) := by
  have hs : Real.sqrt (3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Fin.sum_univ_three]
  simp [quaternionInner, quaternionOfComplexPair, complexPhase]
  ring_nf
  rw [hs]
  ring

end QuaternionIdentities

/-- For a unit quaternion `x` the squared real inner products of `x` with the three vertices sum to
`3/4 * (1 + ⟪Hopf(p_r), x Hopf(p_s) (star x)⟫)`, where the images under the Hopf map are read as
imaginary quaternions. This is three halves times the squared norm of the projection of `x` onto
`p_r ℂ (star p_s)`. -/
theorem sum_squared_vertex_overlaps_eq_hopf_alignment (p : UnitPhase) (r s : Row) (x : Q)
    (hx : Quaternion.normSq x = 1) :
    (∑ k, quaternionInner x (triangleVertex p r s k) ^ 2) =
      (3 / 4 : ℝ) * (1 + inner ℝ (hopfImage (p.val r))
        (imaginaryCoordinates (x * (p.val s * qi * star (p.val s)) * star x))) := by
  let y : Q := star (p.val r) * x * p.val s
  have hy : Quaternion.normSq y = 1 := by
    simp [y, map_mul, Quaternion.normSq_star, hx, p.property]
  have hpy : p.val r * y = x * p.val s := by
    dsimp [y]
    rw [← mul_assoc (p.val r) (star (p.val r) * x) (p.val s),
      ← mul_assoc (p.val r) (star (p.val r)) x, unit_mul_conjugate _ (p.property r), one_mul]
  have htrans : x * (p.val s * qi * star (p.val s)) * star x =
      p.val r * (y * qi * star y) * star (p.val r) := calc
    _ = (x * p.val s) * qi * star (x * p.val s) := by simp only [star_mul, mul_assoc]
    _ = (p.val r * y) * qi * star (p.val r * y) := by rw [hpy]
    _ = _ := by simp only [star_mul, mul_assoc]
  simp_rw [triangleVertex, quaternionInner_rephase]
  change (∑ k, quaternionInner y (quaternionOfComplexPair (complexPhase k) 0) ^ 2) = _
  rw [dot_complex_phase_sum, hopfImage_eq_imaginaryCoordinates, htrans,
    inner_imaginaryCoordinates_eq_dotQ, quaternionInner_conjugate _ _ _ (p.property r),
    qi_conj_diagonal _ hy]
  · ring
  · rw [realPart_conjugate_by_unit _ _ (p.property r)]
    rfl

end QuaternionicMUB.DimensionThree
