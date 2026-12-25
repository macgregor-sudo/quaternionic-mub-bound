/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.CosineTable.Definitions

/-! Quaternion matrices, and left multiplication of phase vectors by the same phase vector, used in the trace identity for the signed double area. -/

@[expose] public section
noncomputable section
open scoped BigOperators Matrix
open QuaternionicMUB
namespace QuaternionicMUB.DimensionThree

private def spinPair (a b : ℂ) : ComplexMatrix2 := !![a, b; -star b, star a]

private theorem spinMatrix_pair (a b : ℂ) :
    spinMatrix (quaternionOfComplexPair a b) = spinPair a b := by
  have ha : (⟨a.re, a.im⟩ : ℂ) = a := Complex.ext rfl rfl
  have hb : (⟨b.re, b.im⟩ : ℂ) = b := Complex.ext rfl rfl
  change spinPair ⟨a.re, a.im⟩ ⟨b.re, b.im⟩ = _
  rw [ha, hb]

private theorem spinPair_mul (a b c d : ℂ) :
    spinPair a b * spinPair c d = spinPair (a * c - b * star d) (a * d + b * star c) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinPair, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem spinPair_star (a b : ℂ) :
    (spinPair a b)ᴴ = spinPair (star a) (-b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinPair]

theorem spinMatrix_mul (p q : Q) : spinMatrix (p * q) = spinMatrix p * spinMatrix q := by
  rw [← quaternion_parts p, ← quaternion_parts q,
    quaternionOfComplexPair_mul, spinMatrix_pair, spinMatrix_pair, spinMatrix_pair, spinPair_mul]

theorem spinMatrix_star (p : Q) : spinMatrix (star p) = (spinMatrix p)ᴴ := by
  rw [← quaternion_parts p, quaternionOfComplexPair_star,
    spinMatrix_pair, spinMatrix_pair, spinPair_star]

theorem spinMatrix_one : spinMatrix (1 : Q) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinMatrix, phaseA, phaseB, Complex.ext_iff]

theorem spinMatrix_unit (p : Q) (h : Quaternion.normSq p = 1) :
    spinMatrix p * (spinMatrix p)ᴴ = 1 := by
  rw [← spinMatrix_star, ← spinMatrix_mul, Quaternion.self_mul_star, h]
  simpa using spinMatrix_one

private theorem forward_autocorr (a : Row → ℂ) (ha : Heron.correlation a = 0) :
    a 0 * star (a 1) + a 1 * star (a 2) + a 2 * star (a 0) = 0 := by
  have h := congrArg star ha
  simp only [Heron.correlation, star_add, star_mul, star_star, star_zero] at h
  linear_combination h

theorem forwardEdge_sum_zero {p : Row → Q} (hp : FourierFlat p) :
    ∑ m, forwardEdge (fun m => spinMatrix (p m)) m = 0 := by
  have ha := forward_autocorr (phaseA p) hp.1
  have hb := forward_autocorr (phaseB p) hp.2
  have ha' := hp.1
  have hb' := hp.2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [forwardEdge, spinMatrix, Matrix.hadamard_apply, Matrix.map_apply,
      Fin.sum_univ_three, phaseA, phaseB]
  · simpa only [phaseA, starRingEnd_apply] using ha
  · simpa only [phaseB, starRingEnd_apply] using hb
  · simp only [Heron.correlation, phaseB] at hb'
    simp only [starRingEnd_apply]
    linear_combination hb'
  · simp only [Heron.correlation, phaseA] at ha'
    simp only [starRingEnd_apply]
    linear_combination ha'

theorem spinMatrix_relativePhases (p q : UnitPhase) (m : Row) :
    (spinMatrix (p.val m))ᴴ * spinMatrix (q.val m) = spinMatrix (relativePhases p q m) := by
  simp only [relativePhases, spinMatrix_mul, spinMatrix_star]

def relativeUnitPhase (p q : UnitPhase) : UnitPhase :=
  ⟨relativePhases p q, fun m => by
    simp [relativePhases, map_mul, Quaternion.normSq_star, p.property m, q.property m]⟩

theorem relativePhases_after_common_rephasing (p q t : UnitPhase) (m : Row) :
    relativePhases (relativeUnitPhase p q) (relativeUnitPhase p t) m = relativePhases q t m := by
  unfold relativeUnitPhase relativePhases
  rw [star_mul, star_star]
  calc
    (star (q.val m) * p.val m) * (star (p.val m) * t.val m) =
        star (q.val m) * ((p.val m * star (p.val m)) * t.val m) := by
          simp only [mul_assoc]
    _ = star (q.val m) * t.val m := by
      rw [Quaternion.self_mul_star, p.property m]
      simp

theorem signedDoubleArea_self (a : Row → ℝ) : signedDoubleArea a a = 0 := by
  simp [signedDoubleArea, mul_comm]

theorem zero_area_of_flat_relative (h : SignedAreaIdentity) (p q : UnitPhase)
    (hp : FourierFlat p.val) (hq : FourierFlat q.val) (hpq : FourierFlat (relativePhases p q)) :
    signedDoubleArea (cosineColumn p) (cosineColumn q) = 0 := by
  have hs := h p q hp hq
  dsimp only at hs
  simp_rw [spinMatrix_relativePhases] at hs
  rw [forwardEdge_sum_zero hpq] at hs
  simpa using hs

/-- The inner product of the images of two quaternions under the Hopf map, before unit normalization. -/
theorem arrow_inner_coordinates (p q : Q) :
    inner ℝ (hopfImage p) (hopfImage q) =
      2 * Complex.normSq (phaseA (fun _ => star p * q) 0) -
        Quaternion.normSq p * Quaternion.normSq q := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [hopfImage, qi, phaseA, dotProduct, Fin.sum_univ_three, Complex.normSq_apply,
    Quaternion.normSq_def']
  ring

theorem cosine_column_eq_relative_phase_norm (p q : UnitPhase) :
    pairCosineColumn p q = cosineColumn (relativeUnitPhase p q) := by
  funext m
  unfold pairCosineColumn cosineColumn
  rw [arrow_inner_coordinates, p.property m, q.property m, mul_one]
  rfl

theorem pairCosineColumn_comm (p q : UnitPhase) : pairCosineColumn q p = pairCosineColumn p q := by
  funext m
  exact real_inner_comm _ _

/-- Given the trace identity `SignedAreaIdentity`, two columns `g^{uv}`, `g^{uw}` with a common label have zero
signed double area when all relative phases satisfy the autocorrelation condition. -/
theorem area_vanishes_at_common_basis_of_trace_identity (h : SignedAreaIdentity) {ι : Type*}
    (P : ι → UnitPhase) (hP : PhaseFamily P) {i j k : ι} (hij : i ≠ j)
    (hik : i ≠ k) : signedDoubleArea (pairCosineColumn (P i) (P j)) (pairCosineColumn (P i) (P k)) = 0 := by
  classical
  by_cases hjk : j = k
  · subst k
    exact signedDoubleArea_self _
  rw [cosine_column_eq_relative_phase_norm, cosine_column_eq_relative_phase_norm]
  apply zero_area_of_flat_relative h _ _ (hP hij) (hP hik)
  have hr : relativePhases (relativeUnitPhase (P i) (P j)) (relativeUnitPhase (P i) (P k)) =
      relativePhases (P j) (P k) := funext (relativePhases_after_common_rephasing _ _ _)
  rw [hr]
  exact hP hjk

/-- The trace identity `SignedAreaIdentity` implies zero signed double area for every two columns whose
pairs of labels have a label in common. -/
theorem area_vanishes_on_adjacent_edges_of_trace_identity (h : SignedAreaIdentity) (P : Fin 4 → UnitPhase)
    (hP : PhaseFamily P) (e f : Edge) (ht : EdgesAdjacent e f) :
    signedDoubleArea (cosineTable P e) (cosineTable P f) = 0 := by
  have he := ne_of_lt e.property
  have hf := ne_of_lt f.property
  unfold EdgesAdjacent at ht
  unfold cosineTable
  rcases ht with h11 | h12 | h21 | h22
  · rw [← h11]
    exact area_vanishes_at_common_basis_of_trace_identity h P hP he (h11.symm ▸ hf)
  · rw [pairCosineColumn_comm (P f.val.2) (P f.val.1), ← h12]
    exact area_vanishes_at_common_basis_of_trace_identity h P hP he (h12.symm ▸ hf.symm)
  · rw [pairCosineColumn_comm (P e.val.2) (P e.val.1), ← h21]
    exact area_vanishes_at_common_basis_of_trace_identity h P hP he.symm (h21.symm ▸ hf)
  · rw [pairCosineColumn_comm (P e.val.2) (P e.val.1),
        pairCosineColumn_comm (P f.val.2) (P f.val.1), ← h22]
    exact area_vanishes_at_common_basis_of_trace_identity h P hP he.symm (h22.symm ▸ hf.symm)

end QuaternionicMUB.DimensionThree
