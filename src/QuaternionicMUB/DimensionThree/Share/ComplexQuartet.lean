/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.Share.Family

/-! Every triple of distinct members of the complex quartet has `σ = 1`. -/

@[expose] public section
noncomputable section
open scoped Matrix
namespace QuaternionicMUB.DimensionThree

local notation "κ" => invRootThree

-- The computations below run one generic tactic over every case of a table; some of its
-- steps are idle in some cases, so the unused-tactic linters are switched off in this file.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

theorem fourierQuartet_two_entry (m b : Fin 3) :
    (fourierQuartet 2).val m b = rootPhase (m.val ^ 2 + b.val * m.val) := by
  have h := fourierQuartet_succ_entry 1 m b
  simpa using h

theorem fourierQuartet_three_entry (m b : Fin 3) :
    (fourierQuartet 3).val m b = rootPhase (2 * m.val ^ 2 + b.val * m.val) := by
  have h := fourierQuartet_succ_entry 2 m b
  simpa using h

theorem fourierQuartet_zero_val : (fourierQuartet 0).val = 1 := fourierQuartet_zero

/-- The matrix `UᴴV` of inner products of members 0 and 1 of the complex quartet, in coordinates. -/
def quartetOverlap01 : Matrix (Fin 3) (Fin 3) (Quaternion ℝ) :=
  !![⟨(κ), 0, 0, 0⟩, ⟨(κ), 0, 0, 0⟩, ⟨(κ), 0, 0, 0⟩;
    ⟨(κ), 0, 0, 0⟩, ⟨(-κ/2), (1/2), 0, 0⟩, ⟨(-κ/2), (-1/2), 0, 0⟩;
    ⟨(κ), 0, 0, 0⟩, ⟨(-κ/2), (-1/2), 0, 0⟩, ⟨(-κ/2), (1/2), 0, 0⟩]

theorem quartet_overlap_01 :
    (fourierQuartet 0).valᴴ * (fourierQuartet 1).val = quartetOverlap01 := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, fourierQuartet_zero_val, fourierQuartet_one_entry,
      fourierQuartet_two_entry, fourierQuartet_three_entry, rootPhase, Matrix.one_apply,
      quartetOverlap01] <;> (try constructorm* _ ∧ _) <;> (try ring_nf) <;>
    (try simp only [invRootThree_sq]) <;> (try ring_nf)

/-- The matrix `UᴴV` of inner products of members 1 and 2 of the complex quartet, in coordinates. -/
def quartetOverlap12 : Matrix (Fin 3) (Fin 3) (Quaternion ℝ) :=
  !![⟨0, (κ), 0, 0⟩, ⟨(1/2), (-κ/2), 0, 0⟩, ⟨(1/2), (-κ/2), 0, 0⟩;
    ⟨(1/2), (-κ/2), 0, 0⟩, ⟨0, (κ), 0, 0⟩, ⟨(1/2), (-κ/2), 0, 0⟩;
    ⟨(1/2), (-κ/2), 0, 0⟩, ⟨(1/2), (-κ/2), 0, 0⟩, ⟨0, (κ), 0, 0⟩]

theorem quartet_overlap_12 :
    (fourierQuartet 1).valᴴ * (fourierQuartet 2).val = quartetOverlap12 := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, fourierQuartet_zero_val, fourierQuartet_one_entry,
      fourierQuartet_two_entry, fourierQuartet_three_entry, rootPhase, Matrix.one_apply,
      quartetOverlap12] <;> (try constructorm* _ ∧ _) <;> (try ring_nf) <;>
    (try simp only [invRootThree_sq]) <;> (try ring_nf)

/-- The matrix `UᴴV` of inner products of members 2 and 0 of the complex quartet, in coordinates. -/
def quartetOverlap20 : Matrix (Fin 3) (Fin 3) (Quaternion ℝ) :=
  !![⟨(κ), 0, 0, 0⟩, ⟨(-κ/2), (-1/2), 0, 0⟩, ⟨(-κ/2), (-1/2), 0, 0⟩;
    ⟨(κ), 0, 0, 0⟩, ⟨(-κ/2), (1/2), 0, 0⟩, ⟨(κ), 0, 0, 0⟩;
    ⟨(κ), 0, 0, 0⟩, ⟨(κ), 0, 0, 0⟩, ⟨(-κ/2), (1/2), 0, 0⟩]

theorem quartet_overlap_20 :
    (fourierQuartet 2).valᴴ * (fourierQuartet 0).val = quartetOverlap20 := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, fourierQuartet_zero_val, fourierQuartet_one_entry,
      fourierQuartet_two_entry, fourierQuartet_three_entry, rootPhase, Matrix.one_apply,
      quartetOverlap20] <;> (try constructorm* _ ∧ _) <;> (try ring_nf) <;>
    (try simp only [invRootThree_sq]) <;> (try ring_nf)

/-- The matrix `UᴴV` of inner products of members 1 and 3 of the complex quartet, in coordinates. -/
def quartetOverlap13 : Matrix (Fin 3) (Fin 3) (Quaternion ℝ) :=
  !![⟨0, (-κ), 0, 0⟩, ⟨(1/2), (κ/2), 0, 0⟩, ⟨(1/2), (κ/2), 0, 0⟩;
    ⟨(1/2), (κ/2), 0, 0⟩, ⟨0, (-κ), 0, 0⟩, ⟨(1/2), (κ/2), 0, 0⟩;
    ⟨(1/2), (κ/2), 0, 0⟩, ⟨(1/2), (κ/2), 0, 0⟩, ⟨0, (-κ), 0, 0⟩]

theorem quartet_overlap_13 :
    (fourierQuartet 1).valᴴ * (fourierQuartet 3).val = quartetOverlap13 := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, fourierQuartet_zero_val, fourierQuartet_one_entry,
      fourierQuartet_two_entry, fourierQuartet_three_entry, rootPhase, Matrix.one_apply,
      quartetOverlap13] <;> (try constructorm* _ ∧ _) <;> (try ring_nf) <;>
    (try simp only [invRootThree_sq]) <;> (try ring_nf)

/-- The matrix `UᴴV` of inner products of members 3 and 0 of the complex quartet, in coordinates. -/
def quartetOverlap30 : Matrix (Fin 3) (Fin 3) (Quaternion ℝ) :=
  !![⟨(κ), 0, 0, 0⟩, ⟨(-κ/2), (1/2), 0, 0⟩, ⟨(-κ/2), (1/2), 0, 0⟩;
    ⟨(κ), 0, 0, 0⟩, ⟨(κ), 0, 0, 0⟩, ⟨(-κ/2), (-1/2), 0, 0⟩;
    ⟨(κ), 0, 0, 0⟩, ⟨(-κ/2), (-1/2), 0, 0⟩, ⟨(κ), 0, 0, 0⟩]

theorem quartet_overlap_30 :
    (fourierQuartet 3).valᴴ * (fourierQuartet 0).val = quartetOverlap30 := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, fourierQuartet_zero_val, fourierQuartet_one_entry,
      fourierQuartet_two_entry, fourierQuartet_three_entry, rootPhase, Matrix.one_apply,
      quartetOverlap30] <;> (try constructorm* _ ∧ _) <;> (try ring_nf) <;>
    (try simp only [invRootThree_sq]) <;> (try ring_nf)

/-- The matrix `UᴴV` of inner products of members 0 and 2 of the complex quartet, in coordinates. -/
def quartetOverlap02 : Matrix (Fin 3) (Fin 3) (Quaternion ℝ) :=
  !![⟨(κ), 0, 0, 0⟩, ⟨(κ), 0, 0, 0⟩, ⟨(κ), 0, 0, 0⟩;
    ⟨(-κ/2), (1/2), 0, 0⟩, ⟨(-κ/2), (-1/2), 0, 0⟩, ⟨(κ), 0, 0, 0⟩;
    ⟨(-κ/2), (1/2), 0, 0⟩, ⟨(κ), 0, 0, 0⟩, ⟨(-κ/2), (-1/2), 0, 0⟩]

theorem quartet_overlap_02 :
    (fourierQuartet 0).valᴴ * (fourierQuartet 2).val = quartetOverlap02 := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, fourierQuartet_zero_val, fourierQuartet_one_entry,
      fourierQuartet_two_entry, fourierQuartet_three_entry, rootPhase, Matrix.one_apply,
      quartetOverlap02] <;> (try constructorm* _ ∧ _) <;> (try ring_nf) <;>
    (try simp only [invRootThree_sq]) <;> (try ring_nf)

/-- The matrix `UᴴV` of inner products of members 2 and 3 of the complex quartet, in coordinates. -/
def quartetOverlap23 : Matrix (Fin 3) (Fin 3) (Quaternion ℝ) :=
  !![⟨0, (κ), 0, 0⟩, ⟨(1/2), (-κ/2), 0, 0⟩, ⟨(1/2), (-κ/2), 0, 0⟩;
    ⟨(1/2), (-κ/2), 0, 0⟩, ⟨0, (κ), 0, 0⟩, ⟨(1/2), (-κ/2), 0, 0⟩;
    ⟨(1/2), (-κ/2), 0, 0⟩, ⟨(1/2), (-κ/2), 0, 0⟩, ⟨0, (κ), 0, 0⟩]

theorem quartet_overlap_23 :
    (fourierQuartet 2).valᴴ * (fourierQuartet 3).val = quartetOverlap23 := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, fourierQuartet_zero_val, fourierQuartet_one_entry,
      fourierQuartet_two_entry, fourierQuartet_three_entry, rootPhase, Matrix.one_apply,
      quartetOverlap23] <;> (try constructorm* _ ∧ _) <;> (try ring_nf) <;>
    (try simp only [invRootThree_sq]) <;> (try ring_nf)

/-- The matrix `UᴴV` of inner products of members 3 and 1 of the complex quartet, in coordinates. -/
def quartetOverlap31 : Matrix (Fin 3) (Fin 3) (Quaternion ℝ) :=
  !![⟨0, (κ), 0, 0⟩, ⟨(1/2), (-κ/2), 0, 0⟩, ⟨(1/2), (-κ/2), 0, 0⟩;
    ⟨(1/2), (-κ/2), 0, 0⟩, ⟨0, (κ), 0, 0⟩, ⟨(1/2), (-κ/2), 0, 0⟩;
    ⟨(1/2), (-κ/2), 0, 0⟩, ⟨(1/2), (-κ/2), 0, 0⟩, ⟨0, (κ), 0, 0⟩]

theorem quartet_overlap_31 :
    (fourierQuartet 3).valᴴ * (fourierQuartet 1).val = quartetOverlap31 := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, fourierQuartet_zero_val, fourierQuartet_one_entry,
      fourierQuartet_two_entry, fourierQuartet_three_entry, rootPhase, Matrix.one_apply,
      quartetOverlap31] <;> (try constructorm* _ ∧ _) <;> (try ring_nf) <;>
    (try simp only [invRootThree_sq]) <;> (try ring_nf)

/-- The 27 real parts of cyclic products of three overlaps for members 0, 1, 2 of the complex quartet. -/
def quartetTripleTable012 : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  ![![![0, (1/6), (1/6)], ![(1/6), 0, (1/6)], ![(1/6), (1/6), 0]],
    ![![(1/6), 0, (1/6)], ![(1/6), (1/6), 0], ![0, (1/6), (1/6)]],
    ![![(1/6), (1/6), 0], ![0, (1/6), (1/6)], ![(1/6), 0, (1/6)]]]

theorem quartet_triple_term_012 (a b c : Fin 3) :
    (((fourierQuartet 0).valᴴ * (fourierQuartet 1).val) a b *
        ((fourierQuartet 1).valᴴ * (fourierQuartet 2).val) b c *
        ((fourierQuartet 2).valᴴ * (fourierQuartet 0).val) c a).re =
      quartetTripleTable012 a b c := by
  rw [quartet_overlap_01, quartet_overlap_12, quartet_overlap_20]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [quartetOverlap01, quartetOverlap12, quartetOverlap20, quartetTripleTable012] <;>
    (try ring_nf) <;> (try simp only [invRootThree_sq, invRootThree_pow_three]) <;> (try ring_nf) <;>
    (try simp)

theorem quartet_share_012 :
    share (fourierQuartet 0) (fourierQuartet 1) (fourierQuartet 2) = 1 := by
  unfold share
  simp only [quartet_triple_term_012]
  simp only [Fin.sum_univ_three, quartetTripleTable012, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  norm_num

/-- The 27 real parts of cyclic products of three overlaps for members 0, 1, 3 of the complex quartet. -/
def quartetTripleTable013 : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  ![![![0, (1/6), (1/6)], ![(1/6), 0, (1/6)], ![(1/6), (1/6), 0]],
    ![![(1/6), (1/6), 0], ![0, (1/6), (1/6)], ![(1/6), 0, (1/6)]],
    ![![(1/6), 0, (1/6)], ![(1/6), (1/6), 0], ![0, (1/6), (1/6)]]]

theorem quartet_triple_term_013 (a b c : Fin 3) :
    (((fourierQuartet 0).valᴴ * (fourierQuartet 1).val) a b *
        ((fourierQuartet 1).valᴴ * (fourierQuartet 3).val) b c *
        ((fourierQuartet 3).valᴴ * (fourierQuartet 0).val) c a).re =
      quartetTripleTable013 a b c := by
  rw [quartet_overlap_01, quartet_overlap_13, quartet_overlap_30]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [quartetOverlap01, quartetOverlap13, quartetOverlap30, quartetTripleTable013] <;>
    (try ring_nf) <;> (try simp only [invRootThree_sq, invRootThree_pow_three]) <;> (try ring_nf) <;>
    (try simp)

theorem quartet_share_013 :
    share (fourierQuartet 0) (fourierQuartet 1) (fourierQuartet 3) = 1 := by
  unfold share
  simp only [quartet_triple_term_013]
  simp only [Fin.sum_univ_three, quartetTripleTable013, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  norm_num

/-- The 27 real parts of cyclic products of three overlaps for members 0, 2, 3 of the complex quartet. -/
def quartetTripleTable023 : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  ![![![0, (1/6), (1/6)], ![(1/6), 0, (1/6)], ![(1/6), (1/6), 0]],
    ![![(1/6), 0, (1/6)], ![(1/6), (1/6), 0], ![0, (1/6), (1/6)]],
    ![![(1/6), (1/6), 0], ![0, (1/6), (1/6)], ![(1/6), 0, (1/6)]]]

theorem quartet_triple_term_023 (a b c : Fin 3) :
    (((fourierQuartet 0).valᴴ * (fourierQuartet 2).val) a b *
        ((fourierQuartet 2).valᴴ * (fourierQuartet 3).val) b c *
        ((fourierQuartet 3).valᴴ * (fourierQuartet 0).val) c a).re =
      quartetTripleTable023 a b c := by
  rw [quartet_overlap_02, quartet_overlap_23, quartet_overlap_30]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [quartetOverlap02, quartetOverlap23, quartetOverlap30, quartetTripleTable023] <;>
    (try ring_nf) <;> (try simp only [invRootThree_sq, invRootThree_pow_three]) <;> (try ring_nf) <;>
    (try simp)

theorem quartet_share_023 :
    share (fourierQuartet 0) (fourierQuartet 2) (fourierQuartet 3) = 1 := by
  unfold share
  simp only [quartet_triple_term_023]
  simp only [Fin.sum_univ_three, quartetTripleTable023, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  norm_num

/-- The 27 real parts of cyclic products of three overlaps for members 1, 2, 3 of the complex quartet. -/
def quartetTripleTable123 : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  ![![![0, (1/6), (1/6)], ![(1/6), (1/6), 0], ![(1/6), 0, (1/6)]],
    ![![(1/6), (1/6), 0], ![(1/6), 0, (1/6)], ![0, (1/6), (1/6)]],
    ![![(1/6), 0, (1/6)], ![0, (1/6), (1/6)], ![(1/6), (1/6), 0]]]

theorem quartet_triple_term_123 (a b c : Fin 3) :
    (((fourierQuartet 1).valᴴ * (fourierQuartet 2).val) a b *
        ((fourierQuartet 2).valᴴ * (fourierQuartet 3).val) b c *
        ((fourierQuartet 3).valᴴ * (fourierQuartet 1).val) c a).re =
      quartetTripleTable123 a b c := by
  rw [quartet_overlap_12, quartet_overlap_23, quartet_overlap_31]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [quartetOverlap12, quartetOverlap23, quartetOverlap31, quartetTripleTable123] <;>
    (try ring_nf) <;> (try simp only [invRootThree_sq, invRootThree_pow_three]) <;> (try ring_nf) <;>
    (try simp)

theorem quartet_share_123 :
    share (fourierQuartet 1) (fourierQuartet 2) (fourierQuartet 3) = 1 := by
  unfold share
  simp only [quartet_triple_term_123]
  simp only [Fin.sum_univ_three, quartetTripleTable123, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  norm_num

/-- Every triple of distinct members of the complex quartet has `σ = 1`. -/
theorem fourierQuartet_share (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    share (fourierQuartet i) (fourierQuartet j) (fourierQuartet k) = 1 := by
  have e (U V W : Basis) (h : share U V W = 1) :
      share U V W = 1 ∧ share V W U = 1 ∧ share W U V = 1 ∧ share V U W = 1 ∧
        share U W V = 1 ∧ share W V U = 1 := by
    have h2 : share V W U = 1 := (share_rotate U V W).trans h
    have h3 : share W U V = 1 := (share_rotate V W U).trans h2
    exact ⟨h, h2, h3, (share_swap U V W).trans h, (share_swap W U V).trans h3,
      (share_swap V W U).trans h2⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := e _ _ _ quartet_share_012
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := e _ _ _ quartet_share_013
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := e _ _ _ quartet_share_023
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := e _ _ _ quartet_share_123
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk ⊢ <;> with_reducible assumption

end QuaternionicMUB.DimensionThree
