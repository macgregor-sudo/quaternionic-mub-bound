/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.Interference.Bounds
public import QuaternionicMUB.DimensionThree.Interference.TriangleSpan

@[expose] public section
noncomputable section
open scoped BigOperators
open QuaternionicMUB
namespace QuaternionicMUB.DimensionThree

/-- The two-dimensional real subspace `p_r ℂ (star p_s)` of ℍ spanned by the three vertices for
two fixed rows. -/
def rowPairPlane (p : UnitPhase) (r s : Row) : Submodule ℝ Q :=
  phasePlane (p.val r) (p.val s) (p.property r) (p.property s)

private theorem normSq_sub_dotQ (x y : Q) :
    Quaternion.normSq (x - y) = Quaternion.normSq x + Quaternion.normSq y - 2 * quaternionInner x y := by
  have hr : (x * star y).re = (star x * y).re := by
    rw [← Quaternion.re_star (x * star y), star_mul, star_star, quaternion_re_mul_comm]
  rw [sub_eq_add_neg, Quaternion.normSq_add, Quaternion.normSq_neg, star_neg, mul_neg,
    Quaternion.re_neg, hr, quaternionInner]
  ring

/-- For unit quaternions `x` the squared real inner products of `x` with the three vertices sum to
three halves times the squared norm of the orthogonal projection of `x` onto the subspace `p_r ℂ (star p_s)`. -/
theorem sum_squared_vertex_overlaps_eq_projection (p : UnitPhase) (r s : Row) (x : Q)
    (hx : Quaternion.normSq x = 1) :
    (∑ k, quaternionInner x (triangleVertex p r s k) ^ 2) =
      (3 / 2 : ℝ) * ‖(rowPairPlane p r s).starProjection x‖ ^ 2 := by
  let n := p.val r * qi * star (p.val r)
  let m := p.val s * qi * star (p.val s)
  have hi : Quaternion.normSq qi = 1 := by norm_num [qi, Quaternion.normSq_def']
  have hre : n.re = 0 := (realPart_conjugate_by_unit _ _ (p.property r)).trans rfl
  have hn : Quaternion.normSq n = 1 := by simp [n, hi, map_mul, p.property]
  have hm : Quaternion.normSq m = 1 := by simp [m, hi, map_mul, p.property]
  have hnmx : Quaternion.normSq (n * x * m) = 1 := by simp [map_mul, hn, hx, hm]
  have hcross : quaternionInner x (n * x * m) =
      -inner ℝ (hopfImage (p.val r)) (imaginaryCoordinates (x * m * star x)) := by
    rw [hopfImage_eq_imaginaryCoordinates, inner_imaginaryCoordinates_eq_dotQ n _ hre]
    unfold quaternionInner
    rw [Quaternion.star_eq_neg.mpr hre, neg_mul, Quaternion.re_neg, neg_neg]
    calc
      _ = (star x * (n * (x * m))).re := by simp only [mul_assoc]
      _ = ((n * (x * m)) * star x).re := quaternion_re_mul_comm _ _
      _ = _ := by simp only [mul_assoc]
  rw [sum_squared_vertex_overlaps_eq_hopf_alignment p r s x hx,
    ← real_inner_self_eq_norm_sq, Quaternion.inner_self, rowPairPlane, projection_onto_triangle_plane]
  change (3 / 4 : ℝ) * (1 + inner ℝ (hopfImage (p.val r)) (imaginaryCoordinates (x * m * star x))) =
    (3 / 2 : ℝ) * Quaternion.normSq ((1 / 2 : ℝ) • (x - n * x * m))
  rw [Quaternion.normSq_smul, normSq_sub_dotQ, hx, hnmx, hcross]
  ring

/-- For distinct rows and a unit quaternion `x`, the squared norms of the orthogonal projections of
`x` onto the subspaces `p^u_r ℂ (star p^u_s)` add up to at most three. -/
theorem sum_squared_plane_projections_le_three {ι : Type*} [Fintype ι]
    (P : ι → UnitPhase) (hP : PhaseFamily P) (r s : Row) (hrs : r ≠ s)
    (x : Q) (hx : Quaternion.normSq x = 1) :
    (∑ u, ‖(rowPairPlane (P u) r s).starProjection x‖ ^ 2) ≤ 3 := by
  have h := interference_bound P hP r s hrs x hx
  simp_rw [sum_squared_vertex_overlaps_eq_projection _ _ _ _ hx, ← Finset.mul_sum] at h
  linarith

end QuaternionicMUB.DimensionThree
