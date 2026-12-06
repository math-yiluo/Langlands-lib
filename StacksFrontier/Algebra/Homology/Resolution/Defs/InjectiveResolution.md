# Injective resolutions of cochain complexes

Module `StacksFrontier.Algebra.Homology.Resolution.Defs.InjectiveResolution`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`CochainComplex.InjectiveResolution K` packages an integer-indexed cochain complex `I` that is bounded below on terms, injectivity of every `I.X n`, and a quasi-isomorphism `ι : K ⟶ I`. Here bounded below means that the terms below some integer vanish; it is recorded by `CochainComplex.plus`. The injectivity and quasi-isomorphism fields are available as instances.

The definition assumes a category with zero morphisms and homology, not an abelian category or enough injectives. It does not assert that a resolution exists. This is a resolution of a complex, not Mathlib's injective resolution of an object.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [013I](https://stacks.math.columbia.edu/tag/013I) | `InjectiveResolution` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 2 VIII 1.3 | `InjectiveResolution` |  |
| SGA | 4½ Etat_0 3.1.8 | `InjectiveResolution` | injective case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/Resolution/Defs/InjectiveResolution.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
