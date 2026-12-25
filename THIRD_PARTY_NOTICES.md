# Dependency credits

The Lean modules here import the following packages. Their sources, licences
and notices are provided by their own repositories. The mathlib pin and the
transitive dependency pins are listed in [lake-manifest.json](lake-manifest.json).

- Mathlib supplies the real quaternions, matrices, inner product spaces and finite
  sets used in the statements and proofs. It is distributed under Apache-2.0.
  [Pinned source and licence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/LICENSE)
- Earlier AI-generated work of the author, `cartan-cubic-planes`, supplies the
  order-three quaternionic Hadamard normal form, the autocorrelation condition for mutual
  unbiasedness of phased Fourier matrices, the Bessel inequality for the spaces of traceless Hermitian
  matrices diagonal in the respective bases and identities for the traces of products of three rank-one projections. The pin
  is release v1.0.2, `1757cc7c89275ab7add4f8bbde4ca7171422bbc4`, and carries Apache-2.0.
  Its Lean sources, toolchain and Lake files are identical to those of v1.0.0,
  `38a79db212924d3f85f38d86277330d833f8c83f`, the revision recorded in the Palomar registry entry.
  [Pinned source and notices](https://github.com/macgregor-sudo/cartan-cubic-planes/tree/1757cc7c89275ab7add4f8bbde4ca7171422bbc4) · [Palomar entry (v1.0.0)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000073&version=1)
- Earlier AI-generated work of the author, `albert-sequential-measurements`, supplies
  the complex basis matrices and exact squared overlaps through
  `QutritMutuallyUnbiasedBases`. The pin is `10e5ca8ce341a1cb3a812569d3081005a40007c8`
  and carries Apache-2.0.
  [Pinned source and notices](https://github.com/macgregor-sudo/albert-sequential-measurements/tree/10e5ca8ce341a1cb3a812569d3081005a40007c8) · [Palomar entry](https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000005&version=1)

Except for attributed third-party material, all text and code is AI-generated under Robert MacGregor’s direction.
