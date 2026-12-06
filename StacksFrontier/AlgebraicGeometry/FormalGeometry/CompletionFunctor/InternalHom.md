# Internal sheaf Hom as an endofunctor

Module `StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFunctor.InternalHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a fixed module G on X, `sheafHomFunctor` denotes the module endofunctor F ↦ ℋom(G,F). It is the existing functor in the second argument of internal Hom on the site of opens of X, expressed in the category of modules on the scheme. Its preservation of sequential limits, the internal Hom of two coherent modules as a coherent module, and the comparison of the completed internal Hom with the internal Hom into a limit, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalGeometry/CompletionFunctor/InternalHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 1 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
