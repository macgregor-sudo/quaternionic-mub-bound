# At most four mutually unbiased bases in quaternionic dimension three

Robert R. MacGregor · [ORCID 0009-0003-1734-8054](https://orcid.org/0009-0003-1734-8054)

Two orthonormal bases of the right quaternionic Hilbert space ℍ³ are mutually unbiased
if the squared norm of every cross-basis inner product is one third. Every set of
pairwise mutually unbiased orthonormal bases is finite and has at most four members.
There is an injectively indexed family of four such bases. The formal statement
represents an ordered basis by the columns of a quaternionic unitary matrix.

The [Challenge](src/QuaternionicMUB/DimensionThree/Challenge.lean) states the two
conclusions as one theorem, `QuaternionicMUB.DimensionThree.maximum_four`. The
[Solution](src/QuaternionicMUB/DimensionThree/Solution.lean) proves it. This
formalization accompanies the paper of the same title. The [paper-to-Lean index](docs/PAPER-COVERAGE.md)
lists the supporting results and explains where the proofs differ.

## Sketch of proof

Suppose five mutually unbiased bases exist and choose one as the standard basis.
Each of the other four has ray representatives given by the Fourier matrix with each
coordinate row multiplied by a unit quaternion. In a fixed row, the four phases give four unit
vectors by the Hopf map, which conjugates the imaginary unit $i$ by the phase.
The six pairwise dot products form one row of a real $3\times6$ matrix whose
columns are indexed by the pairs of bases. A repeated entry in a column means that the corresponding pair of bases and the standard basis
contain a right-linearly dependent choice of vectors, one from each basis.

Exactly four columns have a repeated entry. Since any of the five original bases
can be the standard basis, each belongs to four such triples. This counts twenty
incidences by bases and a multiple of three by triples, and three does not divide
twenty. The upper bound follows. Four bases are attained by the standard basis and
the three bases with entries $\omega^{am^2+bm}/\sqrt3$, $a=0,1,2$, where
$\omega=e^{2\pi i/3}$ lies in the complex subfield $\mathbb R+\mathbb R i$ of ℍ.

The four bases above form the complex quartet. Not every family of four pairwise
mutually unbiased bases is equivalent to it. Two families of four are
equivalent if one is carried to the other by a unitary change of coordinates, by
reordering the vectors of each basis and multiplying them on the right by unit
quaternions, and by relabelling the four bases. For three orthonormal bases with
vectors $u_a$, $v_b$, $w_c$ ($a,b,c\in\{0,1,2\}$), the invariant $\sigma$ is six times
the sum of the squares of the 27 numbers
$\operatorname{Re}\bigl((u_a^*v_b)(v_b^*w_c)(w_c^*u_a)\bigr)-\tfrac19$.
The real part of each cyclic product of three overlaps is a three-point Bargmann
invariant. Equivalence does not change $\sigma$.
Every triple of the complex quartet has $\sigma=1$. In the one-parameter family of
Chterental and Đoković, with real parameters $s^2+t^2=3/4$, one triple has
$\sigma=1-\tfrac23t^2$, so for $t\neq0$ that family is not equivalent to the complex quartet.
Classifying all families of four up to equivalence is part of Chterental and Đoković's
Problem 6.3 and is not done here.
[Example 5.5](https://arxiv.org/pdf/0708.4051v1#page=27) · [Problem 6.3](https://arxiv.org/pdf/0708.4051v1#page=28)

## Proof in Lean

The [order-three quaternionic Hadamard normal form](src/QuaternionicMUB/DimensionThree/Fourier/NormalForm.lean)
writes the relative row phases of two phased Fourier bases as $\bar p_r q_r$.
Each relative phase has two complex components. The bases
are mutually unbiased exactly when the lag-one cyclic autocorrelation of each component
sequence vanishes. The
[signed double area identity](src/QuaternionicMUB/DimensionThree/CosineTable/SignedArea.lean)
has a geometric meaning. For columns $g,h$, plot the three points
$(g_r,h_r)$, one per row. In a pairwise unbiased family, if the two pairs labelling the
columns have a basis in common, the three points are collinear. Write $x_{ri}$ for the Hopf image of the phase of basis $i$ in row $r$.
For distinct rows $r,s$ and any proper rotation $R$, the sum
$\sum_i x_{ri}\mathbin{\cdot}R x_{si}$ is at most two. This
[bound](src/QuaternionicMUB/DimensionThree/Interference/Bounds.lean) follows from
Bessel's inequality because the spaces of traceless Hermitian matrices diagonal
in the respective unbiased bases are orthogonal. If one row's Gram matrix
were a [strict convex combination of the other two](src/QuaternionicMUB/DimensionThree/Alignment/CollinearGrams.lean),
some pair of rows and some rotation would make this sum exceed two.

For two fixed distinct rows, take the four other bases as vertices.
Join a pair when its column has equal entries in those rows. This
[graph](src/QuaternionicMUB/DimensionThree/Dependence/ThreeTriangles.lean)
cannot contain a triangle with an edge to the fourth vertex. Together with the area result and
the bound for rotations, this leaves [exactly four repeated columns](src/QuaternionicMUB/DimensionThree/Incidence/RepeatedCosines.lean).
Lean counts triples for which some product of three rank-one projections has
trace with zero real part. Under pairwise unbiasedness, that trace condition (Lemma 10 of the paper) is equivalent
to [right-linear dependence of a choice of three vectors, one from each basis](src/QuaternionicMUB/DimensionThree/Dependence/RightLinearDependence.lean).
The [incidence count](src/QuaternionicMUB/DimensionThree/Incidence/DoubleCount.lean)
excludes five bases, and the [complex quartet](src/QuaternionicMUB/DimensionThree/Fourier/Quartet.lean)
provides the size-four witness.

For Proposition 9 of the paper, the [invariant $\sigma$ and the equivalence of families of four](src/QuaternionicMUB/DimensionThree/Share/Definitions.lean)
are defined directly from the basis matrices; the Lean name `share` for $\sigma$ is the name
used in the author's earlier paper. It is proved unchanged under a common
unitary, under reordering and rephasing the vectors of each basis and under permuting
the three bases. The [family](src/QuaternionicMUB/DimensionThree/Share/Family.lean) of Chterental and Đoković is shown
to be unitary and pairwise unbiased, its [value of $\sigma$](src/QuaternionicMUB/DimensionThree/Share/FamilyShare.lean) is computed,
and every triple of the [complex quartet](src/QuaternionicMUB/DimensionThree/Share/ComplexQuartet.lean) has $\sigma=1$.
The two [conclusions](src/QuaternionicMUB/DimensionThree/Share/Proposition.lean) are `oneParameterQuartet_share` and
`oneParameterQuartet_not_equivalent`. They are not part of the compared statement.

The library also includes [an example of nonzero area](src/QuaternionicMUB/DimensionThree/Examples/NonzeroArea.lean)
for two phase vectors whose own component autocorrelations vanish but whose
relative phase's do not, and [an example with singular Gram matrices](src/QuaternionicMUB/DimensionThree/Examples/SingularGrams.lean)
for Lemma 5 of the paper.

## Build and statement comparison

Run `lake build` from the repository root with the toolchain in `lean-toolchain`.
In Lean, import `QuaternionicMUB.DimensionThree.Solution` and use
`#check QuaternionicMUB.DimensionThree.maximum_four`. The module
`QuaternionicMUB.DimensionThree.All` also imports the two examples and the
results on $\sigma$.
The [comparison configuration](comparator.json) selects `maximum_four`.
The standalone Challenge imports Mathlib only and contains the one statement
placeholder. The Solution gives the proof. The comparator permits
`propext`, `Classical.choice` and `Quot.sound`.

The toolchain is Lean 4.36.0 with Mathlib at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
The Lean source is licensed under Apache-2.0.
[Pinned dependencies](lake-manifest.json) · [License](LICENSE)

## Mathematical and software sources

Chterental and Đoković give the order-three quaternionic Hadamard normal form,
the dimension bound $2n+1$ for $n\geq 2$ and examples of four bases, including the
one-parameter family used in Proposition 9. Their complex example is
equivalent to the complex quartet of the Lean witness (`fourierQuartet`) by column
permutations and phases.
[Section 4](https://arxiv.org/pdf/0708.4051v1#page=15) · [Proof of Theorem 5.4](https://arxiv.org/pdf/0708.4051v1#page=24) · [Theorem 5.1](https://arxiv.org/pdf/0708.4051v1#page=21) · [Example 5.5](https://arxiv.org/pdf/0708.4051v1#page=27)

Earlier AI-generated work of the author gives the unbiasedness condition for phased Fourier
matrices and the upper
bound of five. Its Lean package `cartan-cubic-planes` supplies the order-three
quaternionic Hadamard normal form, that unbiasedness condition and the Bessel inequality
for the diagonal subspaces. The four complex bases and their overlaps are imported
from `albert-sequential-measurements`, a dependency of that package.
[On the planes of Cartan's cubics and the missing seven, Lemma 5.2 and Theorem B](https://hexagonmath.org/abs/2611.01171v3) · [Dependency credits](THIRD_PARTY_NOTICES.md)

Except for attributed third-party material, all text and code is AI-generated under Robert MacGregor’s direction.
