/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.Fourier.PhaseGeometry
public import ThirteenPlanes.Quaternionic.Capacity

@[expose] public section
noncomputable section
open scoped BigOperators Matrix
open QuaternionicMUB
namespace QuaternionicMUB.DimensionThree

private def edgeTest (r s : Row) (x : Q) : QMat :=
  Matrix.single r s x + Matrix.single s r (star x)

private theorem edgeTest_hermitian (r s : Row) (x : Q) :
    (edgeTest r s x).IsHermitian := by
  change (edgeTest r s x)ᴴ = edgeTest r s x
  simp [edgeTest, add_comm]

private theorem rtrace_eq_re_trace (A : QMat) : rtrace A = A.trace.re := by
  simp only [rtrace, Matrix.trace, Matrix.diag, quaternion_re_sum]

private theorem rtrace_edgeTest_mul (r s : Row) (x : Q) (A : QMat) :
    rtrace (edgeTest r s x * A) = (x * A s r).re + (star x * A r s).re := by
  rw [rtrace_eq_re_trace, edgeTest, add_mul, Matrix.trace_add,
    Matrix.trace_single_mul, Matrix.trace_single_mul]
  rfl

/-- The traceless Hermitian matrix with entry `x` at `(r, s)`, `star x` at `(s, r)` and zeros
elsewhere, as a vector of the space of traceless Hermitian matrices. It is the test matrix in the
proof of the bound on the squared real inner products of `x` with the triangle vertices. -/
private def edgeHilbert (r s : Row) (hrs : r ≠ s) (x : Q) : TracelessHilbert :=
  tracelessHilbertEquiv.symm ⟨edgeTest r s x, edgeTest_hermitian r s x, by
    change rtrace (edgeTest r s x) = 0
    rw [rtrace_eq_re_trace, edgeTest, Matrix.trace_add,
      Matrix.trace_single_eq_of_ne r s x hrs,
      Matrix.trace_single_eq_of_ne s r (star x) hrs.symm]
    simp⟩

private theorem edgeHilbert_inner_self (r s : Row) (hrs : r ≠ s) (x : Q)
    (hx : Quaternion.normSq x = 1) :
    inner ℝ (edgeHilbert r s hrs x) (edgeHilbert r s hrs x) = 2 := by
  rw [tracelessHilbert_inner]
  change traceForm (matrixHilbertEquiv (matrixHilbertEquiv.symm (edgeTest r s x)))
    (matrixHilbertEquiv (matrixHilbertEquiv.symm (edgeTest r s x))) = 2
  rw [LinearEquiv.apply_symm_apply, traceForm_eq_rtrace_mul, rtrace_edgeTest_mul]
  simp only [edgeTest, Matrix.add_apply, Matrix.single_apply, hrs, hrs.symm,
    and_self, ite_false, ite_true, add_zero, zero_add]
  norm_num only [Quaternion.star_mul_self, Quaternion.self_mul_star, hx, Quaternion.re_coe]

private def edgeFrequency (r s a : Row) : Row :=
  phaseAdd (phaseProductIndex r a) (phaseNeg (phaseProductIndex s a))

private theorem edgeFrequency_bijective (r s : Row) (hrs : r ≠ s) :
    Function.Bijective (edgeFrequency r s) := by
  revert r s
  decide

/-- The `(r, s)` entry of the projection onto column `a` of the phased Fourier basis is one third
of the triangle vertex with index `edgeFrequency r s a`; for distinct rows this index runs over
all three vertices as `a` does. -/
private theorem phased_point_edge (p : UnitPhase) (r s a : Row) :
    (phasedFourier p).point a r s = (1 / 3 : ℝ) • triangleVertex p r s (edgeFrequency r s a) := by
  simp only [phasedFourier, QBasis.point, projector, phasedFourierBasis_column]
  rw [phasedFourier_column_scale]
  simp only [Pi.smul_apply, star_smul, star_trivial, smul_mul_assoc,
    mul_smul_comm, smul_smul, fourierScale_square, unscaledPhasedFourierColumn,
    star_mul, triangleVertex]
  congr 1
  have hphase :
      fourierPhaseMatrix r a * star (fourierPhaseMatrix s a) =
        quaternionOfComplexPair (complexPhase (edgeFrequency r s a)) 0 := by
    rw [fourierPhaseMatrix_complex, fourierPhaseMatrix_complex,
      quaternionComplex_star, quaternionComplex_mul, complexFourierEntry,
      complexFourierEntry, complexPhase_star, complexPhase_mul]
    rfl
  rw [← hphase]
  simp only [mul_assoc]

private theorem edgeHilbert_inner_centered (p : UnitPhase) (r s : Row) (hrs : r ≠ s)
    (x : Q) (a : Row) :
    inner ℝ (edgeHilbert r s hrs x) ((phasedFourier p).toFrame.centeredHilbert a) =
      (2 / 3 : ℝ) * quaternionInner x (triangleVertex p r s (edgeFrequency r s a)) := by
  rw [tracelessHilbert_inner]
  change traceForm (matrixHilbertEquiv (matrixHilbertEquiv.symm (edgeTest r s x)))
    (matrixHilbertEquiv (matrixHilbertEquiv.symm ((phasedFourier p).toFrame.centeredPointMatrix a))) = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, traceForm_eq_rtrace_mul,
    rtrace_edgeTest_mul]
  simp only [Frame.centeredPointMatrix, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply_ne hrs, Matrix.one_apply_ne hrs.symm, smul_zero, sub_zero]
  change (x * (phasedFourier p).point a s r).re + (star x * (phasedFourier p).point a r s).re = _
  have hstar : star ((phasedFourier p).point a r s) = (phasedFourier p).point a s r :=
    Matrix.IsHermitian.apply (QBasis.point_isHermitian (phasedFourier p) a) s r
  rw [← hstar, phased_point_edge]
  simp only [star_smul, star_trivial, mul_smul_comm, Quaternion.re_smul, quaternionInner]
  have hre (y : Q) : (x * star y).re = (star x * y).re := by
    rw [← Quaternion.re_star (x * star y), star_mul, star_star, quaternion_re_mul_comm]
  rw [hre]
  ring

/-- The bound of nine halves on the sum of the squared real inner products of a unit quaternion `x`
with the triangle vertices, for distinct rows `r`, `s`, when the relative phases satisfy the
autocorrelation condition: Bessel's inequality for the pairwise
orthogonal spaces of traceless matrices diagonal in the unbiased bases, applied to the test
matrix `edgeTest r s x`. -/
theorem interference_bound_of_fourier_flatness {ι : Type*} [Fintype ι] (phased_fourier_unbiased_iff_flat : FourierFlatnessCriterion) : InterferenceBound ι := by
  intro P hP r s hrs x hx
  let F : ι → Frame := fun u => (phasedFourier (P u)).toFrame
  have hF : IsMUBFrameFamily F := fun u v huv =>
    ((phasedFourier (P u)).mutuallyUnbiased_iff_toFrame (phasedFourier (P v))).mp
      ((phased_fourier_unbiased_iff_flat (P u) (P v)).mpr (hP huv))
  have h := centered_frame_bessel F hF (edgeHilbert r s hrs x)
  change (∑ u, ∑ a, inner ℝ (edgeHilbert r s hrs x)
    ((phasedFourier (P u)).toFrame.centeredHilbert a) ^ 2) ≤ _ at h
  simp_rw [edgeHilbert_inner_centered, mul_pow, ← Finset.mul_sum] at h
  rw [edgeHilbert_inner_self _ _ _ _ hx] at h
  have hperm (u : ι) :
      (∑ a, quaternionInner x (triangleVertex (P u) r s (edgeFrequency r s a)) ^ 2) =
        ∑ k, quaternionInner x (triangleVertex (P u) r s k) ^ 2 := by
    exact Fintype.sum_equiv (Equiv.ofBijective _ (edgeFrequency_bijective r s hrs))
      _ _ (fun _ => rfl)
  simp_rw [hperm] at h
  linarith

end QuaternionicMUB.DimensionThree
