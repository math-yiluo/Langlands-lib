# Tensor products of finite locally free sheaves

Module `StacksFrontier.AlgebraicGeometry.Perfect.VectorBundleKGroup`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Scheme.Modules.tensorObjRingedSpace` forms the tensor product of two module sheaves by sheafifying their sectionwise tensor product on the underlying ringed space of the scheme. The instance `isFiniteLocallyFree_tensorObj` proves that the result is finite locally free when both factors are. The proof uses stability of flatness and finite presentation under tensor product and the criterion characterizing finite local freeness by these two properties. The docstring cites Tag 0FDK for this instance. The module docstring announces the Grothendieck ring `K₀(Vect(X))` of vector bundles and its ring structure, which are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 IV 12.7 | `Scheme.Modules.tensorObjRingedSpace` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Perfect/VectorBundleKGroup.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 47 declarations of the source file 2 are kept. The 45 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 9 others belong to declarations left out.
