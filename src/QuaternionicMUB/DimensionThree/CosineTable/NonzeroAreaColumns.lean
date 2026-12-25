/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.CosineTable.Definitions

@[expose] public section
noncomputable section
open QuaternionicMUB
namespace QuaternionicMUB.DimensionThree

private theorem distinct_table_rows {g : Edge → Row → ℝ} (forbidden : HasNoTriangleWithPendant g)
    {r s : Row} (hrs : r ≠ s) : ∃ e, g e r ≠ g e s := by
  classical
  by_contra h
  have same (e : Edge) : g e r = g e s := by
    by_contra he
    exact h ⟨e, he⟩
  apply forbidden r s hrs (Equiv.refl _)
  exact ⟨⟨⟨(0,1), by decide⟩, Or.inl rfl, same _⟩,
    ⟨⟨(1,2), by decide⟩, Or.inl rfl, same _⟩,
    ⟨⟨(0,2), by decide⟩, Or.inr rfl, same _⟩,
    ⟨⟨(2,3), by decide⟩, Or.inl rfl, same _⟩⟩

/-- If every two columns have signed double area zero, one of the three distinct rows lies strictly
between the other two on a line. -/
private theorem strict_middle_row {g : Edge → Row → ℝ} (forbidden : HasNoTriangleWithPendant g)
    (vanish : ∀ e f, signedDoubleArea (g e) (g f) = 0) :
    ∃ σ : Equiv.Perm Row, ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      ∀ f, g f (σ 1) = t * g f (σ 0) + (1 - t) * g f (σ 2) := by
  obtain ⟨e, he⟩ := distinct_table_rows forbidden (show (0 : Row) ≠ 1 by decide)
  let a := (g e 2 - g e 0) / (g e 1 - g e 0)
  have hden : g e 1 - g e 0 ≠ 0 := sub_ne_zero.mpr he.symm
  have ha : a * (g e 1 - g e 0) = g e 2 - g e 0 := div_mul_cancel₀ _ hden
  have affine (f : Edge) : g f 2 = g f 0 + a * (g f 1 - g f 0) := by
    have harea := vanish e f
    unfold signedDoubleArea at harea
    have h : (g e 1 - g e 0) * (g f 2 - g f 0 - a * (g f 1 - g f 0)) = 0 := by
      linear_combination harea - (g f 1 - g f 0) * ha
    exact sub_eq_zero.mp (by
      linear_combination (mul_eq_zero.mp h).resolve_left hden)
  have ha₀ : a ≠ 0 := by
    obtain ⟨f, hf⟩ := distinct_table_rows forbidden (show (2 : Row) ≠ 0 by decide)
    intro hz
    exact hf (by simpa [hz] using affine f)
  have ha₁ : a ≠ 1 := by
    obtain ⟨f, hf⟩ := distinct_table_rows forbidden (show (2 : Row) ≠ 1 by decide)
    intro ho
    apply hf
    have h := affine f
    rw [ho, one_mul] at h
    linarith
  rcases lt_or_gt_of_ne ha₀ with hneg | hpos
  · have hd : 0 < 1 - a := by linarith
    refine ⟨Equiv.swap 0 1, -a / (1 - a), div_pos (by linarith) hd,
      (div_lt_one hd).2 (by linarith), ?_⟩
    intro f
    change g f 0 = -a / (1 - a) * g f 1 + (1 - -a / (1 - a)) * g f 2
    rw [affine f]
    field_simp [ne_of_gt hd]
    ring
  · rcases lt_or_gt_of_ne ha₁ with hlt | hgt
    · refine ⟨Equiv.swap 1 2, 1 - a, by linarith, by linarith, ?_⟩
      intro f
      change g f 2 = (1 - a) * g f 0 + (1 - (1 - a)) * g f 1
      rw [affine f]
      ring
    · refine ⟨Equiv.refl _, (a - 1) / a, div_pos (by linarith) hpos,
        (div_lt_one hpos).2 (by linarith), ?_⟩
      intro f
      change g f 1 = (a - 1) / a * g f 0 + (1 - (a - 1) / a) * g f 2
      rw [affine f]
      field_simp [ne_of_gt hpos]
      ring

private theorem gram_eq_of_off_diagonal (X : Row → Fin 4 → EuclideanThreeSpace)
    (unit : ∀ r i, ‖X r i‖ = 1) (σ : Equiv.Perm Row) (t : ℝ)
    (off : ∀ e : Edge,
      inner ℝ (X (σ 1) e.val.1) (X (σ 1) e.val.2) =
        t * inner ℝ (X (σ 0) e.val.1) (X (σ 0) e.val.2) +
          (1 - t) * inner ℝ (X (σ 2) e.val.1) (X (σ 2) e.val.2)) :
    Matrix.gram ℝ (X (σ 1)) = t • Matrix.gram ℝ (X (σ 0)) + (1 - t) • Matrix.gram ℝ (X (σ 2)) := by
  ext i j
  simp only [Matrix.gram_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact off ⟨(i,j), hij⟩
  · simp [unit]
  · rw [real_inner_comm (X (σ 1) j) (X (σ 1) i),
        real_inner_comm (X (σ 0) j) (X (σ 0) i), real_inner_comm (X (σ 2) j) (X (σ 2) i)]
    exact off ⟨(j,i), hji⟩

/-- Let `X` give three lists of four unit vectors of ℝ³, and assume the Gram-matrix statement
`CollinearGramAlignment` of Lemma 5. If the sum of inner products `alignment (X r) (X s) R` is at
most two for all distinct indices `r`, `s` and proper rotations `R`, and the graph of equal entries contains no
triangle joined by an edge to the fourth label (a paw), then some two columns of Gram entries have
nonzero signed double area. -/
theorem nonzero_area_columns_of_alignment (gram : CollinearGramAlignment) (X : Row → Fin 4 → EuclideanThreeSpace)
    (unit : ∀ r i, ‖X r i‖ = 1)
    (rotate : ∀ r s : Row, r ≠ s → ∀ R : EuclideanThreeSpace ≃ₗᵢ[ℝ] EuclideanThreeSpace, IsProperRotation R → alignment (X r) (X s) R ≤ 2)
    (forbidden : HasNoTriangleWithPendant (fun e r => inner ℝ (X r e.val.1) (X r e.val.2))) :
    HasNonzeroAreaColumns (fun e r => inner ℝ (X r e.val.1) (X r e.val.2)) := by
  classical
  by_contra h
  let g : Edge → Row → ℝ := fun e r => inner ℝ (X r e.val.1) (X r e.val.2)
  have vanish (e f : Edge) : signedDoubleArea (g e) (g f) = 0 := by
    by_contra harea
    exact h ⟨e, f, harea⟩
  obtain ⟨σ, t, ht₀, ht₁, off⟩ := strict_middle_row forbidden vanish
  obtain ⟨r, s, hrs, R, hR, excess⟩ := gram (X ∘ σ) (fun r i => unit (σ r) i) t ht₀ ht₁
    (gram_eq_of_off_diagonal X unit σ t off)
  exact (not_lt_of_ge (rotate (σ r) (σ s) (fun he => hrs (σ.injective he)) R hR)) excess

theorem norm_hopfImage_of_normSq_one (q : Q) (hq : Quaternion.normSq q = 1) : ‖hopfImage q‖ = 1 := by
  let n := q * qi * star q
  have hre : n.re = 0 := by
    change (q * qi * star q).re = 0
    rw [quaternion_re_mul_comm (q * qi) (star q), ← mul_assoc,
      Quaternion.star_mul_self, hq, Quaternion.coe_one, one_mul]
    rfl
  have hn : Quaternion.normSq n = 1 := by
    have hi : Quaternion.normSq qi = 1 := by norm_num [qi, Quaternion.normSq_def']
    simp [n, map_mul, Quaternion.normSq_star, hq, hi]
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  change n.imI ^ 2 + n.imJ ^ 2 + n.imK ^ 2 = (1 : ℝ) ^ 2
  simpa [Quaternion.normSq_def', hre] using hn

theorem nonzero_area_columns_of_rotation_bound (gram : CollinearGramAlignment) (rotation : RotationBound)
    (P : Fin 4 → UnitPhase) (family : PhaseFamily P) (forbidden : HasNoTriangleWithPendant (cosineTable P)) :
    HasNonzeroAreaColumns (cosineTable P) :=
  nonzero_area_columns_of_alignment gram (fun r i => hopfImage ((P i).val r))
    (fun r i => norm_hopfImage_of_normSq_one ((P i).val r) ((P i).property r)) (rotation P family) forbidden

end QuaternionicMUB.DimensionThree
