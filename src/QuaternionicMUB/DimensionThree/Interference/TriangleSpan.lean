/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.Interference.TrianglePlanes

@[expose] public section
noncomputable section
open QuaternionicMUB
namespace QuaternionicMUB.DimensionThree

private theorem complex_span_phase_roots :
    Submodule.span ℝ (Set.range complexPhase) = ⊤ := by
  apply top_unique
  intro z _
  let b := z.im / (Real.sqrt 3 / 2)
  have hb : b * (Real.sqrt 3 / 2) = z.im := div_mul_cancel₀ _ (by positivity)
  let a : ℝ := z.re + b / 2
  have hrepr : z = a • complexPhase 0 + b • complexPhase 1 := by
    apply Complex.ext
    · simp [a, complexPhase]
      ring
    · simpa [complexPhase] using hb.symm
  rw [hrepr]
  apply Submodule.add_mem
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)

/-- The three row-ratio vertices span the real subspace `p_r ℂ (star p_s)`. -/
theorem triangle_plane_eq_span_vertices (p : UnitPhase) (r s : Row) :
    phasePlane (p.val r) (p.val s) (p.property r) (p.property s) =
      Submodule.span ℝ (Set.range (triangleVertex p r s)) := by
  rw [phasePlane, phaseComplexSlice, LinearMap.range_eq_map, ← complex_span_phase_roots,
    Submodule.map_span, Submodule.map_span, ← Set.range_comp', ← Set.range_comp']
  rfl

end QuaternionicMUB.DimensionThree
