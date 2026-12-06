# Exact restriction of scalars

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.ModulesOnACategory.PullbackPreservesQuasiCoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring homomorphism `ψ : R ⟶ S`, restriction of scalars preserves finite limits (`restrictScalarsPreservesFiniteLimits`) and finite colimits (`restrictScalarsPreservesFiniteColimits`), since it is the identity on underlying abelian groups. `dRestrictScalars ψ : D(S) ⥤ D(R)` is its descent to the derived categories as an exact functor, without a resolution.

The module docstring announces derived pullback along a morphism of ringed topoi and its preservation of cartesian objects; none of that is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/PullbackPreservesQuasiCoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 3 are kept. The 22 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
