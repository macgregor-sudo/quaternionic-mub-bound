/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.CosineTable.Definitions
public import QuaternionicMUB.DimensionThree.Dependence.SharedVertices
public import QuaternionicMUB.DimensionThree.Interference.Bounds

@[expose] public section
noncomputable section
open scoped BigOperators
open QuaternionicMUB

namespace QuaternionicMUB.DimensionThree

theorem quaternionInner_eq_inner (x y : Q) : quaternionInner x y = inner ℝ x y := by
  rw [quaternionInner, Quaternion.inner_def, quaternion_re_mul_comm, ← Quaternion.re_star,
    star_mul, star_star]

private theorem rephase_inner (a b x y : Q) (ha : Quaternion.normSq a = 1)
    (hb : Quaternion.normSq b = 1) :
    quaternionInner (a * x * star b) (a * y * star b) = quaternionInner x y := by
  simp only [quaternionInner, star_mul, star_star]
  have h : (b * (star x * star a)) * (a * y * star b) =
      (b * (star x * (star a * a) * y)) * star b := by noncomm_ring
  rw [h, star_mul_unit ha, mul_one, quaternion_re_mul_comm _ (star b),
    ← mul_assoc, star_mul_unit hb, one_mul]

private theorem dot_rootQ (k l : Row) :
    quaternionInner (rootQ k) (rootQ l) = if k = l then 1 else -1 / 2 := by
  unfold quaternionInner
  change (star (quaternionOfComplexPair (complexPhase k) 0) *
    quaternionOfComplexPair (complexPhase l) 0).re = _
  rw [quaternionComplex_star, quaternionComplex_mul, quaternionOfComplexPair_re,
    complexPhase_star, complexPhase_mul]
  fin_cases k <;> fin_cases l <;> norm_num [complexPhase, phaseNeg, phaseAdd]

theorem inner_triangle_vertices (p : UnitPhase) (r s k l : Row) :
    quaternionInner (triangleVertex p r s k) (triangleVertex p r s l) = if k = l then 1 else -1 / 2 := by
  change quaternionInner (p.val r * rootQ k * star (p.val s))
    (p.val r * rootQ l * star (p.val s)) = _
  rw [rephase_inner _ _ _ _ (p.property r) (p.property s), dot_rootQ]

theorem triangleVertex_normSq (p : UnitPhase) (r s k : Row) :
    Quaternion.normSq (triangleVertex p r s k) = 1 := by
  change Quaternion.normSq (p.val r * rootQ k * star (p.val s)) = _
  simp [map_mul, Quaternion.normSq_star, rootQ_normSq, p.property]

private theorem vertex_sum_zero (p : UnitPhase) (r s : Row) :
    triangleVertex p r s 0 + triangleVertex p r s 1 + triangleVertex p r s 2 = 0 := by
  have hz : rootQ 0 + rootQ 1 + rootQ 2 = (0 : Q) := by
    apply Quaternion.ext <;> norm_num [rootQ, quaternionOfComplexPair, complexPhase]
    ring
  change (p.val r * rootQ 0 * star (p.val s)) + (p.val r * rootQ 1 * star (p.val s)) +
    (p.val r * rootQ 2 * star (p.val s)) = _
  rw [← add_mul, ← add_mul, ← mul_add, ← mul_add, hz, mul_zero, zero_mul]

private theorem vertex_sum_third (p : UnitPhase) (r s i j : Row) (hij : i ≠ j) :
    triangleVertex p r s i + triangleVertex p r s j + triangleVertex p r s (thirdRow i j) = 0 := by
  have h := vertex_sum_zero p r s
  fin_cases i <;> fin_cases j <;> try contradiction
  · exact h
  · change triangleVertex p r s 0 + triangleVertex p r s 2 + triangleVertex p r s 1 = 0
    simpa only [add_comm, add_left_comm, add_assoc] using h
  · change triangleVertex p r s 1 + triangleVertex p r s 0 + triangleVertex p r s 2 = 0
    simpa only [add_comm, add_left_comm, add_assoc] using h
  · change triangleVertex p r s 1 + triangleVertex p r s 2 + triangleVertex p r s 0 = 0
    simpa only [add_comm, add_left_comm, add_assoc] using h
  · change triangleVertex p r s 2 + triangleVertex p r s 0 + triangleVertex p r s 1 = 0
    simpa only [add_comm, add_left_comm, add_assoc] using h
  · change triangleVertex p r s 2 + triangleVertex p r s 1 + triangleVertex p r s 0 = 0
    simpa only [add_comm, add_left_comm, add_assoc] using h

private def InTriangle (p : UnitPhase) (r s : Row) (x : Q) : Prop :=
  ∃ k, x = triangleVertex p r s k

private theorem triangle_inner_eq_of_ne {p : UnitPhase} {r s : Row} {x y : Q}
    (hx : InTriangle p r s x) (hy : InTriangle p r s y) (hn : x ≠ y) :
    inner ℝ x y = -1 / 2 := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  rw [← quaternionInner_eq_inner, inner_triangle_vertices, ite_eq_right (fun h => hn (congrArg (triangleVertex p r s) h))]

private theorem normSq_zero_of_triangle (x y z : Q)
    (hx : Quaternion.normSq x = 1) (hy : Quaternion.normSq y = 1)
    (hz : Quaternion.normSq z = 1) (hxy : inner ℝ x y = -1 / 2)
    (hyz : inner ℝ y z = -1 / 2) (hzx : inner ℝ z x = -1 / 2) :
    x + y + z = 0 := by
  apply Quaternion.normSq_eq_zero.mp
  rw [← Quaternion.inner_self]
  have hyx := (real_inner_comm x y).trans hxy
  have hzy := (real_inner_comm y z).trans hyz
  have hxz := (real_inner_comm z x).trans hzx
  simp only [inner_add_left, inner_add_right, Quaternion.inner_self, hx, hy, hz,
    hxy, hyx, hyz, hzy, hzx, hxz]
  norm_num

private theorem triangle_common (p q w : UnitPhase) (r s : Row)
    (hpq : ∃ k l, triangleVertex p r s k = triangleVertex q r s l)
    (hqw : ∃ k l, triangleVertex q r s k = triangleVertex w r s l)
    (hwp : ∃ k l, triangleVertex w r s k = triangleVertex p r s l) :
    ∃ x, InTriangle p r s x ∧ InTriangle q r s x ∧ InTriangle w r s x := by
  obtain ⟨i, j, h₁⟩ := hpq
  obtain ⟨k, l, h₂⟩ := hqw
  obtain ⟨m, n, h₃⟩ := hwp
  let x := triangleVertex p r s i
  let y := triangleVertex q r s k
  let z := triangleVertex w r s m
  have hxp : InTriangle p r s x := ⟨i, rfl⟩
  have hxq : InTriangle q r s x := ⟨j, h₁⟩
  have hyq : InTriangle q r s y := ⟨k, rfl⟩
  have hyw : InTriangle w r s y := ⟨l, h₂⟩
  have hzw : InTriangle w r s z := ⟨m, rfl⟩
  have hzp : InTriangle p r s z := ⟨n, h₃⟩
  by_cases hxy : x = y
  · exact ⟨x, hxp, hxq, hxy ▸ hyw⟩
  by_cases hyz : y = z
  · exact ⟨y, hyz ▸ hzp, hyq, hyw⟩
  by_cases hzx : z = x
  · exact ⟨z, hzp, hzx ▸ hxq, hzw⟩
  have hsum := normSq_zero_of_triangle x y z (triangleVertex_normSq p r s i)
    (triangleVertex_normSq q r s k) (triangleVertex_normSq w r s m)
    (triangle_inner_eq_of_ne hxq hyq hxy) (triangle_inner_eq_of_ne hyw hzw hyz)
    (triangle_inner_eq_of_ne hzp hxp hzx)
  have hjk : j ≠ k := fun h => hxy (h₁.trans (congrArg (triangleVertex q r s) h))
  have hlast : z = triangleVertex q r s (thirdRow j k) := by
    apply add_left_cancel (a := x + y)
    rw [hsum]
    exact ((congrArg (fun a => a + y + triangleVertex q r s (thirdRow j k)) h₁).trans
      (vertex_sum_third q r s j k hjk)).symm
  exact ⟨z, hzp, ⟨_, hlast⟩, hzw⟩

private theorem triangle_score {p : UnitPhase} {r s : Row} {x : Q}
    (hx : InTriangle p r s x) : ∑ k, quaternionInner x (triangleVertex p r s k) ^ 2 = (3 / 2 : ℝ) := by
  obtain ⟨i, rfl⟩ := hx
  simp only [inner_triangle_vertices, Fin.sum_univ_three]
  fin_cases i <;> norm_num

private theorem triangle_score_pos {p q : UnitPhase} {r s : Row} {x : Q}
    (hx : InTriangle p r s x) (h : ∃ k l, triangleVertex p r s k = triangleVertex q r s l) :
    0 < ∑ k, quaternionInner x (triangleVertex q r s k) ^ 2 := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨k, l, hl⟩ := h
  have hn : 0 < quaternionInner (triangleVertex p r s i) (triangleVertex q r s l) ^ 2 := by
    rw [← hl, inner_triangle_vertices]
    split_ifs <;> norm_num
  exact lt_of_lt_of_le hn (Finset.single_le_sum (f := fun k =>
    quaternionInner (triangleVertex p r s i) (triangleVertex q r s k) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ l))

theorem no_triangle_with_pendant_of_interference_bound (shared : SharedVertexCriterion) (cap : InterferenceBound (Fin 4))
    (P : Fin 4 → UnitPhase) (hP : PhaseFamily P) : HasNoTriangleWithPendant (cosineTable P) := by
  intro r s hrs σ
  dsimp only
  intro h
  have meet (i j : Fin 4) (hij : equalOnRows (cosineTable P) r s i j) :
      ∃ k l, triangleVertex (P i) r s k = triangleVertex (P j) r s l := by
    obtain ⟨e, he | he, hEq⟩ := hij
    · have hn : e.val.1 ≠ e.val.2 := ne_of_lt e.property
      obtain ⟨k, l, hl⟩ := (shared _ _ (hP hn) r s hrs).mp hEq
      exact ⟨k, l, by simpa only [he] using hl⟩
    · have hn : e.val.1 ≠ e.val.2 := ne_of_lt e.property
      obtain ⟨k, l, hl⟩ := (shared _ _ (hP hn) r s hrs).mp hEq
      exact ⟨l, k, by simpa only [he] using hl.symm⟩
  obtain ⟨x, hx₀, hx₁, hx₂⟩ := triangle_common (P (σ 0)) (P (σ 1)) (P (σ 2))
    r s (meet _ _ h.1) (meet _ _ h.2.1) (meet _ _ h.2.2.1)
  have hp := triangle_score_pos hx₂ (meet _ _ h.2.2.2)
  have hn : Quaternion.normSq x = 1 := by
    obtain ⟨k, rfl⟩ := hx₀
    exact triangleVertex_normSq (P (σ 0)) r s k
  let f := fun u : Fin 4 => ∑ k, quaternionInner x (triangleVertex (P u) r s k) ^ 2
  have hc : ∑ u, f u ≤ 9 / 2 := cap P hP r s hrs x hn
  rw [← Equiv.sum_comp σ f, Fin.sum_univ_succ, Fin.sum_univ_three] at hc
  change f (σ 0) + (f (σ 1) + f (σ 2) + f (σ 3)) ≤ 9 / 2 at hc
  linarith [triangle_score hx₀, triangle_score hx₁, triangle_score hx₂]

theorem no_triangle_with_pendant (P : Fin 4 → UnitPhase) (hP : PhaseFamily P) :
    HasNoTriangleWithPendant (cosineTable P) :=
  no_triangle_with_pendant_of_interference_bound equal_row_cosines_iff_shared_vertex interference_bound P hP

end QuaternionicMUB.DimensionThree
