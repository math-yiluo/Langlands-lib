# Flatness under inverse image of sheaves of modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackFlatInverseImage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `Φ` be a functor between categories of sheaves of sets. The theorem `Stacks.Sheaves.ToposPullback.isFlat_pullbackModuleObj_of_isFlat` says that the induced inverse image of a flat module sheaf `G` over a commutative ring sheaf `O` is flat over the inverse-image ring sheaf. It assumes that `Φ` preserves finite limits, epimorphisms, and, for each relation length `n`, the coproduct of the sheaves of factorizations indexed by finite free rank. This applies in particular to a topos inverse-image functor when the stated site hypotheses hold.

## Main results

- `Stacks.SheafOfModules.isFlat_iff_isLocallySurjective_relationOfFactorization_freeUniverse` expresses flatness by local surjectivity of the map sending a finite-free factorization to its relation, for every length `n`.
- In `Stacks.Sheaves.RelationSheaf`, `epi_sigmaDesc_factorizationToRelation_of_isLocallySurjective` and `isLocallySurjective_relationOfFactorization_of_epi` identify that local surjectivity with epimorphy of the map from the coproduct of the factorization sheaves to the relation sheaf. They use the section descriptions of relations and factorizations, with restrictions respecting the former by `relationSheafSectionsEquiv_naturality`. The lemma `hasColimitsOfShape_discreteNat` constructs the requisite countable coproducts by sheafifying presheaf colimits.

To prove preservation of flatness, translate the criterion of Tag 08FC to the epimorphism just described. The relation and factorization sheaves are formed by finite limits; preservation of those limits and of the indicated coproducts and epimorphisms transports the epimorphism. Translate back to local surjectivity.

## Watch for

- The site object and morphism universes and the section universe are independent on each side. The theorem assumes sheafification for sets, weak sheafification and the local-bijectivity characterization for abelian groups, and that forgetting commutativity, forgetting the ring structure to sets, and forgetting the abelian-group structure to sets preserve the sheaf condition.
- The conclusion is over the inverse-image coefficient ring, not over a new structure ring by extension of scalars. The module docstring also describes the latter step and the full ringed-topos pullback theorem, which are not proved here.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 V 1.7.1 | `isFlat_pullbackModuleObj_of_isFlat` | A' = u⁻¹A |
| SGA | 4 VI 8.6.4 | `isFlat_pullbackModuleObj_of_isFlat` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackFlatInverseImage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 6 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Sheaves.RingedToposModules.isFlat_inverseImageModules_of_isFlat`, `Stacks.Sheaves.RingedToposModules.isFlat_pullbackModules`, `Stacks.Sheaves.RingedToposModules.isFlat_pullbackModules_maxSectionUniverse`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 6 others belong to declarations left out.
