/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.Fourier.PhaseGeometry

/-! The real `3×6` matrix `g` of inner products of images under the Hopf map: its three rows and its six columns,
indexed by pairs of bases. -/

@[expose] public section
noncomputable section
open scoped BigOperators Matrix
open QuaternionicMUB
namespace QuaternionicMUB.DimensionThree

abbrev Edge := {p : Fin 4 × Fin 4 // p.1 < p.2}

def HasRepeatedEntry (g : Row → ℝ) : Prop := ∃ r s, r ≠ s ∧ g r = g s

/-- Two pairs of the four labels are adjacent if they have a label in common. -/
def EdgesAdjacent (e f : Edge) : Prop :=
  e.val.1 = f.val.1 ∨ e.val.1 = f.val.2 ∨ e.val.2 = f.val.1 ∨ e.val.2 = f.val.2

/-- Some two columns of `g` have nonzero signed double area. -/
def HasNonzeroAreaColumns (g : Edge → Row → ℝ) : Prop := ∃ e f, signedDoubleArea (g e) (g f) ≠ 0

def equalOnRows (g : Edge → Row → ℝ) (r s : Row) (i j : Fin 4) : Prop :=
  ∃ e : Edge, (e.val = (i,j) ∨ e.val = (j,i)) ∧ g e r = g e s

def HasNoTriangleWithPendant (g : Edge → Row → ℝ) : Prop :=
  ∀ r s : Row, r ≠ s → ∀ σ : Equiv.Perm (Fin 4),
    let adj := equalOnRows g r s
    ¬(adj (σ 0) (σ 1) ∧ adj (σ 1) (σ 2) ∧ adj (σ 2) (σ 0) ∧ adj (σ 2) (σ 3))

def repeatedPairCount (g : Edge → Row → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : Edge => HasRepeatedEntry (g e)).card

def FourEdgeCount : Prop :=
  ∀ g : Edge → Row → ℝ, (∀ e f, EdgesAdjacent e f → signedDoubleArea (g e) (g f) = 0) →
    HasNonzeroAreaColumns g → HasNoTriangleWithPendant g → repeatedPairCount g = 4

/-- The matrix `g` of four phase vectors: column `e` is `g^{uv}` for the pair `e = (u, v)`.
A phase vector is a triple of unit quaternions. -/
def cosineTable (P : Fin 4 → UnitPhase) (e : Edge) : Row → ℝ :=
  pairCosineColumn (P e.val.1) (P e.val.2)

def FourRepeatedPairs : Prop := ∀ P : Fin 4 → UnitPhase, PhaseFamily P → repeatedPairCount (cosineTable P) = 4

theorem four_repeated_pairs_of_table_geometry (table : FourEdgeCount)
    (areaProof : ∀ (P : Fin 4 → UnitPhase), PhaseFamily P → ∀ e f,
      EdgesAdjacent e f → signedDoubleArea (cosineTable P e) (cosineTable P f) = 0)
    (nonzeroArea : ∀ (P : Fin 4 → UnitPhase), PhaseFamily P → HasNonzeroAreaColumns (cosineTable P))
    (triangles : ∀ (P : Fin 4 → UnitPhase), PhaseFamily P → HasNoTriangleWithPendant (cosineTable P)) :
    FourRepeatedPairs :=
  fun P hP => table (cosineTable P) (areaProof P hP) (nonzeroArea P hP) (triangles P hP)

end QuaternionicMUB.DimensionThree
