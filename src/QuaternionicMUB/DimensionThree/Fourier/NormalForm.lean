/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.Fourier.PhaseGeometry

/-! After a unitary change sending one basis to the standard basis `QBasis.coordinate`, the
remaining bases have phased Fourier representatives, the columns of `D_p F` for a phase vector `p`. -/

@[expose] public section
noncomputable section

open scoped Matrix
open QuaternionicMUB

namespace QuaternionicMUB.DimensionThree

private def relativePhase (p q : UnitPhase) : UnitPhase :=
  ⟨relativePhases p q, fun i => by simp [relativePhases, map_mul, p.property i, q.property i]⟩

private theorem transport_phased (p q : UnitPhase) :
    (diagonalBasis p.val p.property).transport (phasedFourier q) =
      phasedFourier (relativePhase p q) := by
  apply QBasis.eq_of_mat_eq
  change (Matrix.diagonal p.val)ᴴ *
      ((diagonalBasis q.val q.property).product fourierBasis).mat =
    ((diagonalBasis (relativePhase p q).val (relativePhase p q).property).product fourierBasis).mat
  simp only [QBasis.product_mat]
  change (Matrix.diagonal p.val)ᴴ * (Matrix.diagonal q.val * fourierBasis.mat) =
    Matrix.diagonal (relativePhases p q) * fourierBasis.mat
  rw [← mul_assoc, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  rfl

/-- Multiplying both phased Fourier bases on the left by the inverse of the diagonal matrix `D_p` reduces
their unbiasedness to the autocorrelation condition on the relative phases (`FourierFlat`). -/
theorem phased_fourier_unbiased_iff_flat :
    ∀ p q : UnitPhase,
  (phasedFourier p).MutuallyUnbiased (phasedFourier q) ↔ FourierFlat (relativePhases p q) := by
  intro p q
  let D := diagonalBasis p.val p.property
  have hp : D.transport (phasedFourier p) = fourierBasis :=
    QBasis.transport_product D fourierBasis
  rw [← D.transport_mutuallyUnbiased (phasedFourier p) (phasedFourier q), hp, transport_phased]
  exact ⟨fourier_unbiased_correlations _ _, fun h => fourier_unbiased_of_correlations _ _ h.1 h.2⟩

/-- A common unitary change sends the selected basis to the standard basis `QBasis.coordinate`.
Each other basis then has a phased Fourier representative whose column `a` spans the same ray as
vector `a` of the transformed basis.
Chterental and Đoković (arXiv:0708.4051v1, §4 and the proof of Theorem 5.4) reduce every quaternionic
Hadamard matrix of order three to the Fourier matrix `√3 F`, allowing column permutations. The normal
form `D_p (√3 F) D_λ` used here is imported from `cartan-cubic-planes` and needs no column permutation. -/
theorem exists_phased_fourier_representatives {ι : Type*} :
    ∀ (B : ι → QBasis), IsMUBFamily B → ∀ i : ι,
  ∃ P : {j : ι // j ≠ i} → UnitPhase, PhaseFamily P ∧
    (∀ a, ((B i).transport (B i)).point a = QBasis.coordinate.point a) ∧
    ∀ (j : {k : ι // k ≠ i}) a, ((B i).transport (B j.val)).point a = (phasedFourier (P j)).point a := by
  classical
  intro B hB i
  have hV (j : {k : ι // k ≠ i}) :
      QBasis.coordinate.MutuallyUnbiased ((B i).transport (B j.val)) := by
    rw [← QBasis.transport_self (B i)]
    exact ((B i).transport_mutuallyUnbiased (B i) (B j.val)).mpr (hB (Ne.symm j.property))
  have hnormal (j : {k : ι // k ≠ i}) :=
    exists_phasedFourier_points ((B i).transport (B j.val)) (hV j)
  choose p hp hpoint using hnormal
  let P : {j : ι // j ≠ i} → UnitPhase := fun j => ⟨p j, hp j⟩
  refine ⟨P, ?_, fun a => congrArg (fun U : QBasis => U.point a) ((B i).transport_self), hpoint⟩
  intro j k hjk
  apply (phased_fourier_unbiased_iff_flat (P j) (P k)).mp
  exact (QBasis.mutuallyUnbiased_congr_points (hpoint j) (hpoint k)).mp
    (((B i).transport_mutuallyUnbiased (B j.val) (B k.val)).mpr
      (hB (fun h => hjk (Subtype.ext h))))

theorem coordinate_phased_unbiased (p : UnitPhase) : QBasis.coordinate.MutuallyUnbiased (phasedFourier p) := by
  let D := diagonalBasis p.val p.property
  have h := (D.product_mutuallyUnbiased QBasis.coordinate fourierBasis).mpr
    coordinate_fourier_mutuallyUnbiased
  rw [QBasis.product_coordinate] at h
  exact (QBasis.mutuallyUnbiased_congr_points (diagonalBasis_point p.val p.property)
    (fun _ => rfl)).mp h

end QuaternionicMUB.DimensionThree
