# Unit morphisms as global sections

Module `StacksFrontier.AlgebraicGeometry.SectionRingGeometric.GlobalSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a site with terminal object `T`, `sectionsEquivObj` is a bijection between the compatible section families of a presheaf of modules and its value at `T`. Its inverse restricts along the unique maps to `T`. `unitHomAddEquiv` identifies morphisms from the free rank-one sheaf with those sections, by evaluation at `1`.

For a commutative structure sheaf, weak sheafification of abelian presheaves and `WEqualsLocallyBijective`, `tensorUnitHomAddEquiv` composes that equivalence with precomposition by the unit comparison isomorphism. `schemeGlobalSectionsAddEquiv` takes `T = ⊤` in the open site of a scheme and gives `(𝟙_ X.Modules ⟶ F) ≃+ Γ(F, ⊤)` for every module `F`. No multiplicative comparison is asserted: the module docstring announces the transport of the commutative section ring to these global sections, which is not in the file.

## References

Stacks Project, Tag 01CV and Tag 01CU.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionRingGeometric/GlobalSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SectionRingGeometric.gradedGlobalSectionsAddEquiv`, `Stacks.SectionRingGeometric.gradedGlobalSectionsCommRing`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
