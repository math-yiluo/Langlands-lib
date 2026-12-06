# Perfectness through polynomial resolutions and Tor dimension

Module `StacksFrontier.RingTheory.PseudoCoherentMap.PerfectPresentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file characterizes perfect algebras `A → B`, for `A` and `B` in one universe, by projective resolutions over polynomial presentations and by finite Tor dimension over `A`.

## Criteria for perfectness

- `Algebra.perfect_iff_exists_finite_projective_resolution`: `B` is perfect over `A` exactly when some surjection `α : P → B` from a finite-variable polynomial `A`-algebra makes `B` a `P`-module with a bounded resolution by finite projective `P`-modules. `Algebra.Perfect.exists_finite_projective_resolution` gives such a resolution over every surjective finite polynomial presentation of a perfect algebra.
- `Algebra.perfect_iff_pseudoCoherent_and_exists_flat_roof` (Stacks 068Y): perfectness is pseudo-coherence together with a bounded complex of flat `A`-modules joined to `B` in degree zero by a roof of quasi-isomorphisms. `Algebra.perfect_iff_pseudoCoherent_and_moduleHasFiniteTorDimension` gives the same criterion with finite Tor dimension read off a certified derived tensor product on any model of the derived category, and `Algebra.Perfect.moduleHasFiniteTorDimension` is its forward half.
- `RingHom.polynomial_fibre_globalDimension_le`: every fibre of `A[x₁, …, xₙ]` over a prime of `A` has global dimension at most `n`, being a polynomial ring over the residue field; `RingHom.ringGlobalDimension_le_of_ringEquiv` transports a global dimension bound along a ring isomorphism. `RingHom.restrictScalarsSingleIso` identifies the restriction to `A` of `B` in degree zero over an `A`-algebra mapping onto `B` with `B` in degree zero over `A`.

A bounded projective resolution over `P` becomes a bounded flat complex after restriction to `A`, since `P` is flat over `A`. In the reverse direction the proof applies Stacks 068X: the Tor amplitude over `A` and the bound on the global dimension of the fibres of `P` give perfectness of `B` over `P`, hence a finite resolution by finite projective `P`-modules.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [068Y](https://stacks.math.columbia.edu/tag/068Y) | `_root_.Algebra.perfect_iff_pseudoCoherent_and_exists_flat_roof` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/PseudoCoherentMap/PerfectPresentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 13 are kept. The 1 left out are not needed by the results for which the extract is made: `Algebra.Perfect.of_flat_of_finitePresentation`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
