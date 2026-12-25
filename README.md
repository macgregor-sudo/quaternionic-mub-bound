# At most four mutually unbiased bases in quaternionic dimension three

Robert R. MacGregor · [ORCID 0009-0003-1734-8054](https://orcid.org/0009-0003-1734-8054)

Two orthonormal bases of the right quaternionic Hilbert space ℍ³ are mutually unbiased
if the squared norm of every cross-basis inner product is one third. Every set of
pairwise mutually unbiased orthonormal bases is finite and has at most four members.
There is a family of four distinct, pairwise mutually unbiased bases. The formal statement
represents an ordered basis by the columns of a quaternionic unitary matrix.

The [file `Challenge.lean`](src/QuaternionicMUB/DimensionThree/Challenge.lean) states the two
conclusions as one theorem, `QuaternionicMUB.DimensionThree.maximum_four`, without proof; the
[file `Solution.lean`](src/QuaternionicMUB/DimensionThree/Solution.lean) proves it; and the program
Comparator checks that the statement proved is the one in `Challenge.lean`, that the proof uses only the
permitted axioms, and that the Lean kernel accepts it. This
formalization accompanies [version 2 of the paper of the same title](https://hexagonmath.org/abs/2612.01010v2). The [paper-to-Lean index](docs/PAPER-COVERAGE.md)
lists the supporting results and explains where the proofs differ.

In the namespace `QuaternionicMUB.DimensionThree`, with `open scoped Matrix` and with docstrings and the
placeholder for the proof omitted, the two definitions and the statement in `Challenge.lean` are:

```lean
abbrev Basis := ↥(unitary (Matrix (Fin 3) (Fin 3) (Quaternion ℝ)))

def MutuallyUnbiased (U V : Basis) : Prop :=
  ∀ a b, Quaternion.normSq ((U.valᴴ * V.val) a b) = (1 / 3 : ℝ)

theorem maximum_four :
    (∀ S : Set Basis, S.Pairwise MutuallyUnbiased → S.Finite ∧ S.ncard ≤ 4) ∧
    (∃ B : Fin 4 → Basis, Function.Injective B ∧ Pairwise (fun i j => MutuallyUnbiased (B i) (B j)))
```

The first part asserts finiteness because `Set.ncard` assigns 0 to an infinite set.

## Sketch of proof

Suppose five mutually unbiased bases exist and choose one as the standard basis.
The vectors of each of the other four span the same right lines as the columns of a Fourier matrix whose
coordinate rows have been multiplied on the left by unit quaternions, the phases of the rows. We call such a matrix a phased Fourier matrix, and its columns a phased Fourier basis. In a fixed row, the four phases give four unit
vectors by the Hopf map, which conjugates the imaginary unit $i$ by the phase.
The six pairwise inner products form one row of a real $3\times6$ matrix whose
columns are indexed by the pairs of bases. A repeated entry in a column means that the corresponding pair of bases and the standard basis
contain a choice of vectors, one from each basis, that is linearly dependent with coefficients on the right.

Exactly four columns have a repeated entry. Since any of the five original bases
can be the standard basis, each belongs to four triples of bases that contain such a dependent choice.
Counting each of these triples once for each of its three bases gives twenty, and three does not divide
twenty. The upper bound follows. Four bases are attained by the standard basis and
the three bases with entries $\omega^{am^2+bm}/\sqrt3$ in row $m$ and column $b$, $a=0,1,2$, where
$\omega=e^{2\pi i/3}$ lies in the complex subfield $\mathbb R+\mathbb R i$ of ℍ.

We call a set of four pairwise mutually unbiased bases a quartet, and the one above the complex quartet.
Not every quartet is equivalent to it. Two families of four are
equivalent if one is carried to the other by a unitary change of coordinates, by
reordering the vectors of each basis and multiplying them on the right by unit
quaternions, and by relabelling the four bases. For three orthonormal bases with
vectors $u_a$, $v_b$, $w_c$ ($`a,b,c\in\{0,1,2\}`$), the invariant $\sigma$ is six times
the sum of the squares of the 27 numbers
$`\mathrm{Re}\bigl((u_a^*v_b)(v_b^*w_c)(w_c^*u_a)\bigr)-\tfrac19`$.
The three factors are overlaps, that is, inner products of basis vectors, and the real part of such a cyclic product of three overlaps is a three-point Bargmann
invariant. Equivalence does not change $\sigma$.
Every triple of the complex quartet has $\sigma=1$. In the one-parameter family of
Chterental and Đoković, with real parameters $s^2+t^2=3/4$, the triple of Proposition 9 of the paper has
$\sigma=1-\tfrac23t^2$, so for $t\neq0$ the quartet with these parameters is not equivalent to the complex quartet.
Classifying all families of four up to equivalence is part of Chterental and Đoković's
Problem 6.3 and is not done here.
[Example 5.5](https://arxiv.org/pdf/0708.4051v1#page=27) · [Problem 6.3](https://arxiv.org/pdf/0708.4051v1#page=28)

## Proof in Lean

Every $3\times3$ matrix of unit quaternions with orthogonal columns (a quaternionic Hadamard matrix of order three) has the form $D_p(\sqrt3F)D_\lambda$, where $F$ is the Fourier matrix and $D_p$, $D_\lambda$ are diagonal matrices of unit quaternions; we call this a normal form. Its [Lean proof](https://github.com/macgregor-sudo/cartan-cubic-planes/blob/1757cc7c89275ab7add4f8bbde4ca7171422bbc4/src/ThirteenPlanes/Quaternionic/HadamardNormalForm.lean) is imported from `cartan-cubic-planes`.
So each of the other four bases is [represented by a phased Fourier basis](src/QuaternionicMUB/DimensionThree/Fourier/NormalForm.lean), and the relative phase of two of them, with phases $p_r$ and $q_r$, has entries $\bar p_rq_r$.
Writing these entries as $\alpha_r+\beta_rj$ with $\alpha_r,\beta_r$ complex, where $j$ is the second imaginary unit of ℍ, gives the relative phase two complex components, $\alpha$ and $\beta$. The bases
are mutually unbiased exactly when the lag-one cyclic autocorrelation of each component
sequence vanishes, that is, when $\sum_m\alpha_{m+1}\bar\alpha_m=0$ and $\sum_m\beta_{m+1}\bar\beta_m=0$ for the components $\alpha$ and $\beta$, with indices modulo three; we call this the autocorrelation condition.
For columns $g,h$, plot the three points
$(g_r,h_r)$, one per row. The signed double area of the two columns is twice the signed area of the triangle with these vertices, $\sum_r(g_rh_{r+1}-g_{r+1}h_r)$ with indices modulo three.
A [trace identity](src/QuaternionicMUB/DimensionThree/CosineTable/SignedArea.lean) for it has a geometric meaning: in a pairwise unbiased family, if the two pairs labelling the
columns have a basis in common, the three points are collinear. Write $x_{ri}$ for the image under the Hopf map of the phase of basis $i$ in row $r$.
For distinct rows $r,s$ and any proper rotation $R$, the sum
$\sum_i x_{ri}\mathbin{\cdot}R x_{si}$ is at most two. This
[bound](src/QuaternionicMUB/DimensionThree/Interference/Bounds.lean) follows from
Bessel's inequality because the spaces of traceless Hermitian matrices diagonal
in the respective unbiased bases are orthogonal. If the Gram matrix of the four vectors $x_{ri}$ for one row
were a [strict convex combination of those for the other two rows](src/QuaternionicMUB/DimensionThree/Alignment/CollinearGrams.lean),
some pair of rows and some rotation would make this sum exceed two.

For two fixed distinct rows, take the four other bases as vertices.
Join a pair when its column has equal entries in those rows. This
[graph](src/QuaternionicMUB/DimensionThree/Dependence/ThreeTriangles.lean)
cannot contain a triangle with an edge to the fourth vertex. Together with the collinearity for pairs with a basis in common and
the bound for rotations, this leaves [exactly four columns with a repeated entry](src/QuaternionicMUB/DimensionThree/Incidence/RepeatedCosines.lean).
Lean counts triples for which some product of three rank-one projections has
trace with zero real part. Under pairwise unbiasedness, that trace condition (Lemma 10 of the paper) is equivalent
to [right-linear dependence of a choice of three vectors, one from each basis](src/QuaternionicMUB/DimensionThree/Dependence/RightLinearDependence.lean).
The [double count](src/QuaternionicMUB/DimensionThree/Incidence/DoubleCount.lean)
excludes five bases, and the [complex quartet](src/QuaternionicMUB/DimensionThree/Fourier/Quartet.lean)
provides the example of four bases.

For Proposition 9 of the paper, the [invariant $\sigma$ and the equivalence of families of four](src/QuaternionicMUB/DimensionThree/Share/Definitions.lean)
are defined directly from the basis matrices; the Lean name `share` for $\sigma$ is the name
used in the author's earlier paper. It is proved unchanged under a common
unitary, under reordering the vectors of each basis and multiplying them on the right by unit quaternions, and under permuting
the three bases. Each quartet of the one-parameter [family](src/QuaternionicMUB/DimensionThree/Share/Family.lean) of Chterental and Đoković is shown
to consist of unitary, pairwise unbiased bases, the [value of $\sigma$](src/QuaternionicMUB/DimensionThree/Share/FamilyShare.lean) on one of its triples is computed,
and every triple of the [complex quartet](src/QuaternionicMUB/DimensionThree/Share/ComplexQuartet.lean) has $\sigma=1$.
The two [conclusions](src/QuaternionicMUB/DimensionThree/Share/Proposition.lean) are `oneParameterQuartet_share` and
`oneParameterQuartet_not_equivalent`. They are not part of the statement in `Challenge.lean`.

The library also includes [an example of nonzero signed double area](src/QuaternionicMUB/DimensionThree/Examples/NonzeroArea.lean)
for two triples of phases whose own component autocorrelations vanish but whose
relative phase's do not, and [an example with Gram matrices of rank less than three](src/QuaternionicMUB/DimensionThree/Examples/SingularGrams.lean)
for Lemma 5 of the paper.

## Build and statement comparison

Run `lake build` from the repository root with the toolchain in `lean-toolchain`.
In Lean, import `QuaternionicMUB.DimensionThree.Solution` and use
`#check QuaternionicMUB.DimensionThree.maximum_four`. The module
`QuaternionicMUB.DimensionThree.All` also imports the two examples and the
results on $\sigma$.
The [configuration file of Comparator](comparator.json) selects `maximum_four`.
The standalone Challenge imports Mathlib only and contains the one statement
left without proof (`sorry`). The Solution gives the proof. Comparator permits the axioms
`propext`, `Classical.choice` and `Quot.sound`.

The toolchain is Lean 4.36.0 with Mathlib at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
The Lean source is licensed under Apache-2.0.
[Pinned dependencies](lake-manifest.json) · [License](LICENSE)

## Mathematical and software sources

Chterental and Đoković reduce every quaternionic Hadamard matrix of order three to the Fourier
matrix, allowing column permutations; the form $D_p(\sqrt3F)D_\lambda$ used here needs no column permutation.
They also give the dimension bound $2n+1$ for $n\geq 2$ and examples of four bases, including the
one-parameter family used in Proposition 9. Their complex example is
equivalent to the complex quartet of the Lean witness (`fourierQuartet`) by permuting
the columns, multiplying them on the right by unit quaternions and exchanging the last two bases. This equivalence is not stated in Lean.
[Section 4](https://arxiv.org/pdf/0708.4051v1#page=15) · [Proof of Theorem 5.4](https://arxiv.org/pdf/0708.4051v1#page=24) · [Theorem 5.1](https://arxiv.org/pdf/0708.4051v1#page=21) · [Example 5.5](https://arxiv.org/pdf/0708.4051v1#page=27)

Earlier AI-generated work of the author gives the autocorrelation condition for mutual unbiasedness of phased Fourier
matrices and the upper
bound of five. Its Lean package `cartan-cubic-planes` supplies the order-three
quaternionic Hadamard normal form, that autocorrelation condition, the Bessel inequality
for the spaces of traceless Hermitian matrices diagonal in the respective bases and identities for the
traces of products of three rank-one projections. The four complex bases and their overlaps are imported
from `albert-sequential-measurements`, a dependency of that package.
The registry entries are [cartan-cubic-planes](https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000073&version=1), version 1, and
[albert-sequential-measurements](https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000005&version=1), version 1, whose later
[version 2](https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000005&version=2) is not used here.
[On the planes of Cartan's cubics and the missing seven, Lemma 5.2 and Theorem B](https://hexagonmath.org/abs/2611.01171v3) · [Dependency credits](THIRD_PARTY_NOTICES.md)

The author's package [cartan-cubic-rigidity](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000130&version=1) imports version 1.0.0 of
this package for `maximum_four`. Other registered packages by the same author, none of which is used here, are
[albert-frame-triple-invariants](https://palomar-registry.org/entry?id=PALOMAR-2026-09-13-000001&version=1),
[compact-albert-recognition](https://palomar-registry.org/entry?id=PALOMAR-2026-10-16-000013&version=1),
[tight-39-code](https://palomar-registry.org/entry?id=PALOMAR-2026-10-29-000034&version=1),
[finite-quantum-memory](https://palomar-registry.org/entry?id=PALOMAR-2026-12-11-000005&version=1),
[projective-face-lattices](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000165&version=1) and
[entangled-quantum-loops](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000118&version=1).

## Versions

Version 1.0.1 has the same Lean code, toolchain and dependency pins as version 1.0.0; its comments and prose are
revised to follow version 2 of the paper. Version 1.0.0 is commit
[`12f6e508223a02fe465e4fb7f0c8e454daf720f3`](https://github.com/macgregor-sudo/quaternionic-mub-bound/tree/12f6e508223a02fe465e4fb7f0c8e454daf720f3), tag `v1.0.0`,
registered as [PALOMAR-2026-12-10-000057, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-10-000057&version=1).
In that commit `lakefile.toml` and `CITATION.cff` give the version number as 0.1.0.
Section 5 of the paper refers to that tag and commit; every declaration it names has the same name and statement here.

Except for attributed third-party material, all text and code is AI-generated under Robert MacGregor’s direction.
