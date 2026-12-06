# Closed points under immersions into schemes over a field

Module `StacksFrontier.AlgebraicGeometry.Intersection.ProperIntersections.PreimageDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If Z is locally of finite type over a field k, via s : Z ⟶ Spec k, and `j : T ⟶ Z` is an immersion, `isClosed_singleton_image_of_isImmersion` shows that a closed point x of T maps to a closed point of Z. The immersion is an embedding with locally closed image, so the image of the singleton {x} is locally closed in Z. As Z is a Jacobson space, a locally closed singleton in it is closed. The immersion need not be closed.

The dimension bounds of Stacks Tag 0AZN for inverse images under regular immersions and local complete intersection morphisms, and the other results announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Intersection/ProperIntersections/PreimageDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 42 declarations of the source file 1 are kept. The 41 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
