# Pulling back stalkwise Koszul exactness along flat maps

Module `StacksFrontier.AlgebraicGeometry.RegularIdealSheaf.FlatBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of locally ringed spaces, `HasFlatStalks` asserts flatness of each stalk ring map. `pullbackSections h U f` are the images under `h^♯` of sections `f` over `U`, as sections over `h⁻¹U`; by `germFamily_pullbackSections` their germs are the images of the original germs under the stalk maps. The Koszul complex after scalar extension is the Koszul complex of the images of the sequence. Since the scalar extension is flat it preserves vanishing of the specified homology groups.

`isKoszulSequenceExactOn_pullbackSections` concludes that stalkwise Koszul exactness in any specified degrees passes to the family on the inverse-image open. A flat morphism of schemes has flat stalk maps (`hasFlatStalks_of_flat`). The module docstring announces flat base change for Koszul-regular, H₁-regular and quasi-regular ideal sheaves (Stacks tag 067P) through the inverse image ideal sheaf; those results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RegularIdealSheaf/FlatBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 9 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 3 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
