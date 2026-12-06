# Short exactness of internal Hom in a termwise split first variable

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.TermwiseSplitShortExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a ringed site with weak sheafification of abelian sheaves, `Stacks.Cohomology.InternalHom.internalHom_shortExact_first` states that a short complex of complexes of module sheaves that splits in every degree gives a short exact sequence after applying internal Hom into a fixed complex K, with the order reversed; the vanishing of the composite is part of the conclusion. The induced short complex is termwise split by the internal-Hom splitting result, and termwise split short complexes are short exact. The module docstring also announces the corresponding statement in the covariant variable, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/TermwiseSplitShortExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.InternalHom.internalHom_shortExact_second`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
