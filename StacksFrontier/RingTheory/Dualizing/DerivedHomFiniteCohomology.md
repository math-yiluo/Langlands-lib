# Finite cohomology of derived Hom

Module `StacksFrontier.RingTheory.Dualizing.DerivedHomFiniteCohomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Main results

- `Dualizing.derivedHom_finiteCohomology` (Stacks Tag 0G4H): let `A` be a Noetherian ring and `K`, `L` objects of `D(A)` all of whose cohomology modules are finite. If `L` has finite injective dimension, every cohomology module of `RHom_A(K, L)` (derived Hom of `derivedHomAdjunctionOverRing A`) is finite.
- `Dualizing.finite_homology_homComplexR`: the statement on models. Over a Noetherian ring, if `F` is a complex with finite cohomology and `J` a K-injective complex concentrated in degrees `[a, b]` with finite cohomology, the Hom complex `Hom^•(F, J)` has finite cohomology.

The model statement is proved degree by degree. Because `J` vanishes above `b`, the degree-`i` cohomology of `Hom^•(F, J)` is unchanged when `F` is replaced by its truncation `τ≤n F` for `n = b − i + 2`. That truncation is bounded above with finite cohomology, hence quasi-isomorphic to a bounded-above complex of finite free modules; `J` is quasi-isomorphic to a bounded complex of finite modules. The Hom complex of these two models has finite terms, so finite cohomology, and the projective Hom comparison identifies it with the original in `D(A)`.

The main theorem moves to the `ULift A` side of the scalar equivalence: `Dualizing.exists_scalarModel_isKInjective` represents an object of injective amplitude `[a, b]` by a K-injective complex of `ULift A`-modules concentrated in `[a, b]`, derived Hom is then computed by the Hom complex, and finiteness is carried back by restriction of scalars. `Dualizing.scalarComplexEquivalence`, `Dualizing.scalarFactors`, `Dualizing.isStrictlyGE_mapHomologicalComplex` and `Dualizing.isStrictlyLE_mapHomologicalComplex` are the supporting transports.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0G4H](https://stacks.math.columbia.edu/tag/0G4H) | `derivedHom_finiteCohomology` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 5 I App.7.3 | `derivedHom_finiteCohomology` | affine case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DerivedHomFiniteCohomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
