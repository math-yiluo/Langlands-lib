# Testing the global-sections comparison on K-injective resolutions

Module `StacksFrontier.AlgebraicGeometry.AffineVanishingUnbounded`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme `X` over a commutative ring `A`, `isIso_globalSectionsComplexComparison_iff` tests the comparison from termwise `A`-linear global sections of a complex `K` to its derived global sections: for a quasi-isomorphism `K ⟶ I` with `I` K-injective, the comparison is invertible exactly when termwise global sections sends that map to a quasi-isomorphism. The proof uses the naturality square of the right derived functor's unit and invertibility at `I`. In particular, the comparison is automatically invertible at a K-injective complex itself.

## Bounded-below case and the affine criterion

`isIso_globalSectionsComplexComparison_of_plus_of_rightAcyclic` proves invertibility when the terms of `K` are right acyclic for global sections and the complex is bounded below. A bounded-below resolution by injectives is K-injective, and the criterion of Tag 05T8 shows that global sections preserves this quasi-isomorphism. The needed acyclic-object facts are that every object embeds in an injective and that a short exact sequence with first two objects acyclic stays short exact under global sections and has acyclic quotient. The file also gives preservation of finite limits and countable products by `globalSectionsOver`. The derived-limit statement (Tag 08U1) and the separate independence-of-resolution lemma announced in the module docstring are not in this file.

On `Spec R`, `isIso_globalSectionsComplexComparison_tilde_iff` gives the equivalent criterion for all complexes obtained by termwise sheafification of `R`-module complexes. If global sections sends every K-injective resolution of such a complex to a quasi-isomorphism, then `isIso_derivedTildeGlobalSectionsAdjunction_unit_app_of_quasiIso` proves that the derived Spec–global-sections adjunction unit is invertible. This last theorem takes the resolution criterion as a hypothesis.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 11.5.4 | `isIso_globalSectionsComplexComparison_of_plus_of_rightAcyclic` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineVanishingUnbounded.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 16 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isDerivedLimit_map_derivedGlobalSectionsOver`, `AlgebraicGeometry.isIso_globalSectionsComplexComparison_iff_of_quasiIso`, `AlgebraicGeometry.quasiIso_mapHomologicalComplex_globalSectionsOver_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
