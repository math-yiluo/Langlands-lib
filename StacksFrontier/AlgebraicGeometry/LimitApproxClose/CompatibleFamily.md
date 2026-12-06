# Compatible families of elements in ring fibre products

Module `StacksFrontier.AlgebraicGeometry.LimitApproxClose.CompatibleFamily`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F : K ⥤ CommRingCat be a diagram of rings over a preorder K with a stage k₀ below every stage. `transportedFam` carries a family f₀ : Fin n → F.obj k₀ to every stage by the transition maps. `map_transportedFam` shows that the result is compatible with the transition maps, and `app_transportedFam` that a cocone τ from F to a constant ring sends it to τ.app k₀ (f₀ l).

Over any category K, take such a cocone τ to R, a ring map s : B ⟶ R, and elements g l of B and f k l of F.obj k with τ.app k (f k l) = s (g l). `famMk` is the element (g l, f k l) of the fibre product B ×_R F.obj k, with components `fst_famMk` and `snd_famMk`. `diagramMap_famMk` shows that these elements are compatible with the transitions of fibre products when the f k l are.

The inverse image of the union of standard opens along the spectra of the cocone legs, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxClose/CompatibleFamily.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.StageSubalgebra.preimage_SpecMap_ringCocone_iSup_basicOpen`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
