# Power torsion and flat base change

Module `StacksFrontier.RingTheory.Localization.Glueing.IdealPowerTorsion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R → S` be a ring map and `I` an ideal of `R`. An `R`-module `M` is `I`-power torsion (`IsIPowerTorsion R M I`) when every element is killed by some positive power of `I`; `IPowerTorsion.unitMap R S M` is `m ↦ m ⊗ 1 : M → M ⊗[R] S`.

`IPowerTorsion.baseChange_bijective_iff_quotientMap_bijective`: for `S` flat over `R`, the map `m ↦ m ⊗ 1` is bijective for every `I`-power torsion module if and only if `R/I → S/IS` is bijective. One direction takes `M = R/I`; for the other, bijectivity passes through extensions by flatness, is shown for modules killed by `I`, then by induction for modules killed by `Iⁿ`, and finally deduced for `M` from the cyclic submodules `R·m`, each killed by some `Iⁿ`.

`IPowerTorsion.baseChange_equiv_of_quotientMap_bijective`: if moreover `I` is finitely generated and `R/I → S/IS` is bijective, then
- the `I`-primary component of every `M` is isomorphic to the `IS`-primary component of `S ⊗[R] M` by `m ↦ 1 ⊗ m` (`IPowerTorsion.primaryComponent_baseChange_equiv`);
- extension of scalars is bijective on `Hom_R(M, N)` when `M` or `N` is `I`-power torsion (`IPowerTorsion.hom_baseChange_bijective`, `IPowerTorsion.moduleCatHom_baseChange_bijective`);
- there is an equivalence between the full subcategories of `I`-power torsion `R`-modules and `IS`-power torsion `S`-modules whose functor is extension of scalars up to isomorphism; essential surjectivity uses `IPowerTorsion.extendRestrictScalarsAdj_counit_app_bijective`.

The primary-component statement rests on `IPowerTorsion.torsionBySet_baseChange_eq_bot`: having no nonzero element killed by `I` is preserved by flat base change when `I` is finitely generated, via `IPowerTorsion.bigPhi_baseChange_injective`. The file also has the identification `IPowerTorsion.tensorModuleCatEquiv` of extension of scalars on `ModuleCat` with `S ⊗[R] M`.

The module docstring also lists `exists_directSum_quotient_resolution`, which is in `StacksFrontier.Algebra.Module.IPowerTorsion.Resolution`, not here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Localization/Glueing/IdealPowerTorsion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
