# A Koszul complex with one extra generator as a cone

Module `StacksFrontier.RingTheory.Koszul.Cone`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a functional φ on a module E over a commutative ring R and an element f of R, adjoining an R-summand with coefficient f gives a Koszul complex isomorphic to the cone of multiplication by f on the original complex.

## Cone and comparison

In `Stacks.MappingCone.NatIndexed`, `coneComplex` takes a chain map g : A ⟶ B of ℕ-indexed complexes. The cone starts with B₀ in degree zero. In degree n + 1 its terms are B in degree n + 1 and A in degree n, taken in direct sum. Its differential is (b, a) ↦ (d_B b + g a, −d_A a), with only the first component in the map into degree zero. `mulByF` gives scalar multiplication on a complex, and `phiPrime` is the functional (e, r) ↦ φ(e) + fr on E × R.

`Stacks.MappingCone.NatIndexed.koszulComplex_phiPrime_iso_cone` asserts the existence of an isomorphism from the cone of `mulByF` on `Koszul.complex φ` to `Koszul.complex (phiPrime φ f)` with prescribed components. Its forward component `thetaLin` includes the unshifted exterior power of E and wedges the shifted part on the left with (0, 1). `Koszul.seqComplex_snoc_iso_cone` says the complex of `Fin.snoc` with final element a is isomorphic to the cone of multiplication by a on the original sequence complex. It states existence as `Nonempty` of the isomorphism type.

The degreewise inverse uses the projection to E and the projection after contraction by the second coordinate. The graded Leibniz rule gives the sign on the shifted differential, and `Koszul.complexLinearEquiv` transports the comparison to the free module of the appended sequence.

The local cone orders the target before the shifted source. Mathlib's `HomologicalComplex.homotopyCofiber` orders the shifted source first; the file cites the block description of its differential for Tag 0627.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0628](https://stacks.math.columbia.edu/tag/0628) | `koszulComplex_phiPrime_iso_cone` |  |
| [0629](https://stacks.math.columbia.edu/tag/0629) | `seqComplex_snoc_iso_cone` |  |
| [0627](https://stacks.math.columbia.edu/tag/0627) | `HomologicalComplex.homotopyCofiber.d_fstX` | first projection of the mapping-cone differential |
| [0627](https://stacks.math.columbia.edu/tag/0627) | `HomologicalComplex.homotopyCofiber.d_sndX` | second projection of the mapping-cone differential |
| [0627](https://stacks.math.columbia.edu/tag/0627) | `HomologicalComplex.homotopyCofiber.inlX_d` | restriction to the first summand |
| [0627](https://stacks.math.columbia.edu/tag/0627) | `HomologicalComplex.homotopyCofiber.inrX_d` | restriction to the second summand |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Koszul/Cone.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
