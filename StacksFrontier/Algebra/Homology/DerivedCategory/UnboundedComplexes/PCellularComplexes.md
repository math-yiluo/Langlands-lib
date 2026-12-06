# Cellular models for unbounded cochain complexes

Module `StacksFrontier.Algebra.Homology.DerivedCategory.UnboundedComplexes.PCellularComplexes`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be an abelian category and P a class of objects. A complex is P-cellular (`IsPCellular P`) if it is presented by a sequential colimit of strictly bounded-above complexes with terms in P, with each stage bounded by its index and inducing cohomology isomorphisms through that degree; `cellular P` is the class of their homotopy images up to isomorphism, and `cellularLocalizerMorphism P` its inclusion. If P contains zero, is closed under binary biproducts and covers objects by epimorphisms, `exists_sequence_quasiIso_truncLE` (Stacks 06XX) gives compatible P-resolutions of the canonical truncations. Exact sequential colimits make their colimit quasi-isomorphic to the original complex (`quasiIso_of_isColimit_of_quasiIso_truncLE`). The class `cellular P` thus supplies left resolutions (`hasLeftResolutions_cellularLocalizerMorphism`) and its inclusion is a left derivability structure (`isLeftDerivabilityStructure_cellularLocalizerMorphism`).

An additive functor that sends acyclic bounded-above P-complexes to acyclic complexes preserves quasi-isomorphisms between bounded-above P-complexes provided P is closed under the biproducts used in the mapping cone (`quasiIso_mapHomologicalComplex_of_isStrictlyLE`). The remaining comparison lemmas pass degreewise cohomology after applying the functor (`homF`) across equalities in the localization. They also construct common bounded-above P-resolutions and refinements (`exists_common_resolution`, `exists_refinement`) so that the comparison diagrams commute in the derived category; they do not require those diagrams to commute as maps of complexes. The acyclicity of the functor on P-cellular complexes, which the module docstring mentions, is not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Etat_0 3.1.9 | `exists_sequence_quasiIso_truncLE` | special case |
| SGA | 4½ Etat_0 3.1.9 | `exists_common_resolution` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/UnboundedComplexes/PCellularComplexes.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 22 are kept. The 1 left out are not needed by the results for which the extract is made: `StacksDraft.UnboundedLeftDerivedFunctor.acyclic_mapHomologicalComplex_of_isPCellular`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
