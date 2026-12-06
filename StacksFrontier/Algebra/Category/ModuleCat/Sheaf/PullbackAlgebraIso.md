# Pullback of the structure sheaf as a module

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackAlgebraIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ Y` be a morphism of ringed spaces in universes `RingedSpace.{u,u}`. The comparison `Stacks.PullbackAlgebra.unitComparison` is the canonical map from the pullback of `𝒪_Y`, as a module over itself, to `𝒪_X`. The instance `isIso_unitComparison` makes it an isomorphism; `pullbackUnitIso` bundles it and `pullbackUnitIso_hom` identifies its forward map with the comparison.

The finality instance `final_opensMap` proves that inverse image on opens is final: every open of `X` lies in the inverse image of the top open of `Y`, and each object of the corresponding comma category maps to this choice. This gives the isomorphism by the general comparison theorem for a final functor.

For any open `U` of `Y` and `a ∈ 𝒪_Y(U)`, `pullbackUnitIso_hom_pullbackUnit` sends the pullback-unit image of `a` over `f⁻¹U` to `f♯(a)`, by the section formula for the pullback adjunction. The module docstring discusses tensor powers and algebras, for which no comparison is proved here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackAlgebraIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 6 are kept. The 18 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
