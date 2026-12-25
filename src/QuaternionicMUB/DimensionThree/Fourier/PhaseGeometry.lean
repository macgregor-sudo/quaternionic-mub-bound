/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib
public import ThirteenPlanes.Quaternionic.NativeFloor
public import ThirteenPlanes.Quaternionic.TripleTrace
public import ThirteenPlanes.Quaternionic.ImaginaryConjugation

/-! The entries of a phase vector (a triple of unit quaternions), which multiply the rows of the Fourier matrix, their images under the Hopf map, and, for two rows `r`, `s`, the triangle with vertex set `T_rs(p) = {p_r ω^k (star p_s) : k = 0, 1, 2}`. -/

@[expose] public section
noncomputable section
open scoped BigOperators Matrix
open QuaternionicMUB
namespace QuaternionicMUB.DimensionThree

abbrev Row := Fin 3
abbrev EuclideanThreeSpace := EuclideanSpace ℝ (Fin 3)
abbrev ComplexMatrix2 := Matrix (Fin 2) (Fin 2) ℂ
abbrev UnitPhase := {p : Row → Q // ∀ m, Quaternion.normSq (p m) = 1}

def relativePhases (p q : UnitPhase) (m : Row) : Q := star (p.val m) * q.val m

/-- The autocorrelation condition on `p`: the lag-one cyclic autocorrelations of both complex
components, `α = phaseA p` and `β = phaseB p`, vanish: `∑ m, α_{m+1} (star α_m) = 0` and
`∑ m, β_{m+1} (star β_m) = 0`. -/
def FourierFlat (p : Row → Q) : Prop :=
  Heron.correlation (phaseA p) = 0 ∧ Heron.correlation (phaseB p) = 0

/-- Every relative phase `star (P u) * P v` with `u ≠ v` satisfies the autocorrelation condition,
so the bases `D_{P u} F` are pairwise mutually unbiased. -/
def PhaseFamily {ι : Type*} (P : ι → UnitPhase) : Prop :=
  Pairwise fun u v => FourierFlat (relativePhases (P u) (P v))

/-- The imaginary coordinates of `q * i * star q`. On unit quaternions this is the Hopf map. -/
def hopfImage (q : Q) : EuclideanThreeSpace :=
  let n := q * qi * star q
  WithLp.toLp 2 ![n.imI, n.imJ, n.imK]

def triangleVertex (p : UnitPhase) (r s k : Row) : Q :=
  p.val r * quaternionOfComplexPair (complexPhase k) 0 * star (p.val s)

def quaternionInner (x y : Q) : ℝ := (star x * y).re

def InterferenceBound (ι : Type*) [Fintype ι] : Prop :=
  ∀ (P : ι → UnitPhase), PhaseFamily P →
    ∀ (r s : Row), r ≠ s → ∀ x : Q, Quaternion.normSq x = 1 →
      (∑ u, ∑ k, quaternionInner x (triangleVertex (P u) r s k) ^ 2) ≤ (9 / 2 : ℝ)

def IsProperRotation (R : EuclideanThreeSpace ≃ₗᵢ[ℝ] EuclideanThreeSpace) : Prop := LinearMap.det R.toLinearEquiv.toLinearMap = 1

/-- The sum of inner products `∑ i, ⟪X i, R (Y i)⟫`. -/
def alignment (X Y : Fin 4 → EuclideanThreeSpace) (R : EuclideanThreeSpace ≃ₗᵢ[ℝ] EuclideanThreeSpace) : ℝ :=
  ∑ i, inner ℝ (X i) (R (Y i))

def RotationBound : Prop :=
  ∀ P : Fin 4 → UnitPhase, PhaseFamily P →
    ∀ (r s : Row), r ≠ s → ∀ R : EuclideanThreeSpace ≃ₗᵢ[ℝ] EuclideanThreeSpace, IsProperRotation R →
      alignment (fun i => hopfImage ((P i).val r)) (fun i => hopfImage ((P i).val s)) R ≤ 2

def CollinearGramAlignment : Prop :=
  ∀ (X : Row → Fin 4 → EuclideanThreeSpace), (∀ r i, ‖X r i‖ = 1) →
    ∀ t : ℝ, 0 < t → t < 1 →
    Matrix.gram ℝ (X 1) = t • Matrix.gram ℝ (X 0) + (1-t) • Matrix.gram ℝ (X 2) →
    ∃ (r s : Row), r ≠ s ∧ ∃ R : EuclideanThreeSpace ≃ₗᵢ[ℝ] EuclideanThreeSpace, IsProperRotation R ∧ 2 < alignment (X r) (X s) R

def spinMatrix (q : Q) : ComplexMatrix2 :=
  let a := phaseA (fun _ => q) 0
  let b := phaseB (fun _ => q) 0
  !![a, b; -(star b), star a]

def forwardEdge (M : Row → ComplexMatrix2) (m : Row) : ComplexMatrix2 :=
  (M m).hadamard ((M (m+1)).map fun z => star z)

/-- The vector `γ(p)` with `γ(α + βj)_m = 2|α_m|^2 - 1`, the `i`-component of the image of `p_m` under the Hopf map. -/
def cosineColumn (p : UnitPhase) (m : Row) : ℝ := 2 * Complex.normSq (phaseA p.val m) - 1

def signedDoubleArea (u v : Row → ℝ) : ℝ :=
  (u 1-u 0)*(v 2-v 0) - (u 2-u 0)*(v 1-v 0)

/-- The trace identity for the signed double area (twice the signed area) in terms of the relative phases. -/
def SignedAreaIdentity : Prop :=
  ∀ p q : UnitPhase, FourierFlat p.val → FourierFlat q.val →
    let P := fun m => spinMatrix (p.val m)
    let B := forwardEdge (fun m => spinMatrix (q.val m))
    let A := forwardEdge P
    let R := forwardEdge (fun m => (P m)ᴴ * spinMatrix (q.val m))
    let J : ComplexMatrix2 := !![1,0;0,-1]
    signedDoubleArea (cosineColumn p) (cosineColumn q) =
      2 * (Matrix.trace (J * (∑ m, R m) * J * ((B 0)ᴴ * A 1 - (B 1)ᴴ * A 0))).re

def HasDependentRays (U V W : QBasis) : Prop :=
  ∃ (a b c : Row) (x y z : Q), (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
    ∀ m, U.mat m a*x + V.mat m b*y + W.mat m c*z = 0

def HasZeroTripleTrace (U V W : QBasis) : Prop :=
  ∃ a b c, traceForm (jordan (U.point a) (V.point b)) (W.point c) = 0

theorem zero_triple_trace_congr_projectors {U U' V V' W W' : QBasis}
    (hu : ∀ a, U.point a = U'.point a) (hv : ∀ b, V.point b = V'.point b)
    (hw : ∀ c, W.point c = W'.point c) : HasZeroTripleTrace U V W ↔ HasZeroTripleTrace U' V' W' := by
  simp only [HasZeroTripleTrace, hu, hv, hw]

def phasedFourier (p : UnitPhase) : QBasis := phasedFourierBasis p.val p.property

def FourierFlatnessCriterion : Prop := ∀ p q : UnitPhase,
  (phasedFourier p).MutuallyUnbiased (phasedFourier q) ↔ FourierFlat (relativePhases p q)

/-- The column `g^{uv}` of a pair of phase vectors: the inner products of the images of
their entries under the Hopf map, row by row. -/
def pairCosineColumn (p q : UnitPhase) (r : Row) : ℝ :=
  inner ℝ (hopfImage (p.val r)) (hopfImage (q.val r))

def SharedVertexCriterion : Prop := ∀ p q : UnitPhase, FourierFlat (relativePhases p q) →
  ∀ (r s : Row), r ≠ s →
  (pairCosineColumn p q r = pairCosineColumn p q s ↔ ∃ k l, triangleVertex p r s k = triangleVertex q r s l)

def CoordinateTraceIdentity : Prop :=
  ∀ V W : QBasis, IsUnbiasedTriple QBasis.coordinate V W → ∀ (t r s b c : Row),
  t ≠ r → t ≠ s → r ≠ s →
  let h := fun m => star (V.mat m b) * W.mat m c
  2 * traceForm (jordan (QBasis.coordinate.point t) (V.point b)) (W.point c) =
    Quaternion.normSq (h r - h s)

end QuaternionicMUB.DimensionThree
