# Separatedness descends along a surjective universally closed map

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Proper.SeparatedDescent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Suppose a scheme separated over a base maps over that base to a target by a surjective universally closed morphism. Then the target is separated over the base (`stacks_isSeparated_of_surjective_universallyClosed`, Tag 09MQ; the schemes are objects of `Over S` and the hypotheses are on the underlying morphism `f.left`). The induced map on self-fibre-products is universally closed. Surjectivity identifies the image of the source diagonal under that map with the image of the target diagonal; hence the target diagonal, a preimmersion, has closed image and is a closed immersion.

The module docstring also announces the absolute form, for separatedness of a scheme; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Proper/SeparatedDescent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.isSeparated_of_surjective_universallyClosed`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.isSeparated_of_surjective_universallyClosed` is `AlgebraicGeometry.stacks_isSeparated_of_surjective_universallyClosed` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
