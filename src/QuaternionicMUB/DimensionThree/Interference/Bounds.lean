/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.Interference.Bessel
public import QuaternionicMUB.DimensionThree.Interference.Rotations
public import QuaternionicMUB.DimensionThree.Fourier.NormalForm

/-! The bound on the squared real inner products of a unit quaternion with the triangle vertices, and
the bound of two, under every proper rotation, on the sum of inner products of the images of two rows
under the Hopf map. -/

@[expose] public section
namespace QuaternionicMUB.DimensionThree

/-- For distinct rows `r`, `s`, a unit quaternion `x` and phase vectors whose relative phases satisfy
the autocorrelation condition, the squared real inner products of `x` with the vertices
`triangleVertex (P u) r s k`, over all `u` and `k`, sum to at most
nine halves (Proposition 2 of the paper). -/
theorem interference_bound {ι : Type*} [Fintype ι] :
    ∀ (P : ι → UnitPhase), PhaseFamily P →
    ∀ (r s : Row), r ≠ s → ∀ x : Q, Quaternion.normSq x = 1 →
      (∑ u, ∑ k, quaternionInner x (triangleVertex (P u) r s k) ^ 2) ≤ (9 / 2 : ℝ) :=
  interference_bound_of_fourier_flatness phased_fourier_unbiased_iff_flat

/-- For two distinct rows and every proper rotation `R`, the sum of inner products
`∑ u, ⟪Hopf(p^u_r), R Hopf(p^u_s)⟫`, the value of `alignment`, is at most two. -/
theorem rotation_bound :
    ∀ P : Fin 4 → UnitPhase, PhaseFamily P →
    ∀ (r s : Row), r ≠ s → ∀ R : EuclideanThreeSpace ≃ₗᵢ[ℝ] EuclideanThreeSpace, IsProperRotation R →
      alignment (fun i => hopfImage ((P i).val r)) (fun i => hopfImage ((P i).val s)) R ≤ 2 :=
  rotation_bound_of_interference_bound interference_bound

end QuaternionicMUB.DimensionThree
