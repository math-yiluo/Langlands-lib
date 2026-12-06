# Sheafification of abelian presheaves on scheme opens

Module `StacksFrontier.AlgebraicGeometry.Meromorphic.IdealTimesModule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On the site of opens of a scheme, sheafification of presheaves of abelian groups exists, and a morphism becomes an isomorphism after sheafification exactly when it is locally bijective. The two local instances, of `HasSheafify` and `GrothendieckTopology.WEqualsLocallyBijective`, apply the essentially small site results to the open site. Both instances are local to the file; they impose no Noetherian or coherence assumptions. The product of the ideal of denominators of a regular meromorphic section with a coherent module, its two canonical injections and the bounds on the supports of their cokernels, which the module docstring describes, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Meromorphic/IdealTimesModule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 44 declarations of the source file 2 are kept. The 42 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
