# Global sections of internal Hom as a group of morphisms

Module `StacksFrontier.AlgebraicGeometry.InternalHomCoherent.TopSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For modules G, M on a scheme X, `internalHomSectionsTopMapAddEquiv` is an additive isomorphism between the morphisms G ⟶ M and the global sections of the internal Hom `(sheafHomFunctor X G).obj M`. No finiteness or quasi-coherence hypothesis is imposed.

A section of the internal Hom over an open is a morphism on the slice site over that open. Restriction along the inclusion of the top open, an isomorphism of schemes, is fully faithful (`restrictFunctorTopFullyFaithful`), hence so is passage to the slice site over the top open (`overFunctorTopFullyFaithful`). `topOverForget` is that passage followed by the forgetful functor to presheaves of modules; it is additive (`topOverForget_additive`), and its hom-set bijection, which sends a morphism to its image on the slice site, is the isomorphism.

The naturality of the comparison in the target, and the comparison named in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/InternalHomCoherent/TopSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 5 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Algebraization.internalHomSectionsTopEquiv`, `Stacks.Algebraization.internalHomSectionsTopEquiv_map`, `Stacks.Algebraization.internalHomSectionsTopEquiv_mapAddEquiv`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
