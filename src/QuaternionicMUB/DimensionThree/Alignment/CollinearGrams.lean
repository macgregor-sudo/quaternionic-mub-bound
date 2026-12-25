/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.Fourier.PhaseGeometry
public import QuaternionicMUB.DimensionThree.Alignment.GramRigidity
public import QuaternionicMUB.DimensionThree.Alignment.SimultaneousFactors
public import QuaternionicMUB.DimensionThree.Alignment.SignedRotations
public import QuaternionicMUB.DimensionThree.Alignment.ThreeVectors

/-! For three lists of four unit vectors, if the Gram matrix of list one is a strict convex combination of those of lists zero and two, then two of the three lists and a proper rotation have a sum of inner products exceeding two. -/

@[expose] public section
noncomputable section
open scoped BigOperators InnerProductSpace Matrix
namespace QuaternionicMUB.DimensionThree

/-- If the Gram matrix of `X 1` is a strict convex combination of those of `X 0` and `X 2`,
for three lists of four unit vectors, then there are lists `X r`, `X s` at distinct indices and a proper rotation `R` for which the
sum of inner products `∑ i, ⟪X r i, R (X s i)⟫`, written `alignment (X r) (X s) R`, exceeds two. -/
theorem collinear_grams_force_alignment :
    ∀ (X : Row → Fin 4 → EuclideanThreeSpace), (∀ r i, ‖X r i‖ = 1) →
    ∀ t : ℝ, 0 < t → t < 1 →
    Matrix.gram ℝ (X 1) = t • Matrix.gram ℝ (X 0) + (1-t) • Matrix.gram ℝ (X 2) →
    ∃ (r s : Row), r ≠ s ∧ ∃ R : EuclideanThreeSpace ≃ₗᵢ[ℝ] EuclideanThreeSpace, IsProperRotation R ∧ 2 < alignment (X r) (X s) R := by
  classical
  intro X hX t ht ht' hG
  by_contra noAlignment
  obtain ⟨a, S, ha, hmix, hfac⟩ := exists_simultaneous_gram_factors X t ht ht' hG
  have hid (r : Row) :
      ∃ O : EuclideanThreeSpace ≃ₗᵢ[ℝ] EuclideanThreeSpace, ∀ i, O (gramCoordinate (a r) S i) = X r i :=
    exists_isometry_of_gram_eq (Matrix.ext fun i j => (gramCoordinate_inner (a r) S i j).trans
      (hfac r i j).symm)
  choose O hO using hid
  let x : Row → Row → ℝ := fun r k => gramWeight (a r) S k
  let d : Row → ℝ := fun r => LinearMap.det (O r).toLinearEquiv.toLinearMap
  have hx (r k : Row) : 0 ≤ x r k :=
    mul_nonneg (ha r k) (div_nonneg (Real.sqrt_nonneg _) (by norm_num))
  have hn (r : Row) : ∑ k, (x r k)^2 = 1 := gramWeight_unit (X r) (a r) S (hX r) (hfac r)
  have hm (k : Row) : (x 1 k)^2 = t * (x 0 k)^2 + (1 - t) * (x 2 k)^2 :=
    gramWeight_mix (a 0) (a 1) (a 2) S t hmix k
  have hd (r : Row) : (d r)^2 = 1 := gram_isometry_det_sq (O r)
  have hc (r s : Row) (hrs : r ≠ s) (e : Row → ℝ)
      (he : ∀ k, (e k)^2 = 1) (hp : (∏ k, e k) = d r * d s) :
      (∑ k, e k * x r k * x s k) ≤ 1 / 2 := by
    obtain ⟨R, hR, hs⟩ := alignment_of_signed_rotation (X r) (X s) (a r) (a s) S (O r) (O s)
      (hO r) (hO s) e he hp
    have hl : alignment (X r) (X s) R ≤ 2 :=
      le_of_not_gt fun hgt => noAlignment ⟨r, s, hrs, R, hR, hgt⟩
    rw [hs] at hl
    change (∑ k, e k * gramWeight (a r) S k * gramWeight (a s) S k) ≤ 1 / 2
    linarith
  exact signed_alignment_bounds_incompatible x d t ht ht' hx hn hm hd hc

end QuaternionicMUB.DimensionThree
