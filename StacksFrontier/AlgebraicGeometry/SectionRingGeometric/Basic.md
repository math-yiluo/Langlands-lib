# Trivial self-braiding of invertible modules

Module `StacksFrontier.AlgebraicGeometry.SectionRingGeometric.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`IsLocallyCyclic` requires each site object to have a covering sieve on whose members the section module is cyclic. Over a commutative ring, `braiding_eq_id_of_cyclic` proves that the flip on `M ⊗ M` is the identity for cyclic `M`: both orders of a pure tensor are the same multiple of the tensor square of a generator.

For a commutative ringed site with weak sheafification of abelian presheaves and `WEqualsLocallyBijective`, `braiding_eq_id_of_isLocallyCyclic` gives the identity self-braiding of a sheaf with locally cyclic underlying presheaf. Sectionwise equality on covers descends using sheaf separatedness, and the localized braiding is obtained from the presheaf braiding along sheafification.

Local triviality gives local cyclicity for invertible sheaves on a ringed space whose stalks are local rings (`isLocallyCyclic_val_of_isInvertible`). For local stalk rings, `hasTrivialSelfBraiding` gives the self-braiding instance, specialized to schemes by `schemeHasTrivialSelfBraiding`. `natTensorPow_eq_tensorPow` compares nonnegative tensor powers with the corresponding integer powers. The local instance `tensorRightAdditive` makes tensoring on the right in sheaves of modules additive, and `schemeBraidedCategory`, `schemePreadditive` and `schemeTensorRightAdditive` provide the braided, preadditive and additivity structures for `X.Modules`. Trivial self-braiding is an input to commutativity of the section ring; the module docstring also announces the monoidal preadditive structure on presheaves of modules and the commutative section rings themselves, which are not in the file.

## References

Stacks Project, Tag 01CV, Tag 01CU, and Tag 0B8M.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionRingGeometric/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 21 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.SectionRingGeometric.presheafMonoidalPreadditive`, `Stacks.SectionRingGeometric.presheafMonoidalPreadditiveStructure`, `Stacks.SectionRingGeometric.schemeSectionCommRing`, `Stacks.SectionRingGeometric.sectionCommRing`, `Stacks.SectionRingGeometric.unitModuleSectionCommRing`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
