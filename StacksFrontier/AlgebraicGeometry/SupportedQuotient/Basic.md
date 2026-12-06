# Quotient by sections supported outside an open

Module `StacksFrontier.AlgebraicGeometry.SupportedQuotient.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be a scheme, `V ⊆ X` an open with inclusion `j`, and `F` an `𝒪_X`-module. The file describes the quotient of `F` by its sections supported in `Vᶜ` (Stacks Tag 084L for the submodule). All declarations except the last two are in the namespace `AlgebraicGeometry.Scheme.Modules`.

- `supportedSectionsObj Z F` and `supportedSectionsι Z F`: the submodule of sections supported in a subset `Z`, as an `𝒪_X`-module, and its inclusion into `F`, a monomorphism (`mono_supportedSectionsι`).
- `mem_supportedSectionsSubmodule_compl_iff_restrict_eq_zero` and `mem_supportedSectionsSubmodule_compl_iff_unit_app_eq_zero`: a section over `U` is supported in `Vᶜ` exactly when it restricts to zero on `U ⊓ V`, exactly when the unit `F ⟶ j_* j^* F` of the restriction adjunction kills it. Hence `supportedSectionsι_compl_comp_unit`, and `isLimit_kernelFork_supportedSectionsι_compl`: the inclusion is a kernel of that unit.
- `supportedQuotientToRestriction`: the map from the cokernel of the inclusion to `j_* j^* F` induced by the unit (`cokernel_π_comp_supportedQuotientToRestriction`); it is a monomorphism (`mono_supportedQuotientToRestriction`), by exactness. Consequently the unit of the quotient is a monomorphism (`mono_unit_app_cokernel_supportedSectionsι_compl`), the quotient has no nonzero section supported in `Vᶜ` (`supportedSections_compl_cokernel_eq_zero`), and the quotient map becomes an isomorphism after restriction to `V` (`isIso_restrictFunctor_map_cokernel_π`).
- `comp_eq_zero_iff_restrictFunctor_map_eq_zero`: if `q : A ⟶ B` has monomorphic restriction to `V` and the unit at `B` is a monomorphism, then `f ≫ q = 0` exactly when the restriction of `f` to `V` is zero.
- `exists_cokernelSupportedSectionsIso`: if `q : F ⟶ Q` is an epimorphism whose restriction to `V` is a monomorphism and the unit at `Q` is a monomorphism, there is an isomorphism from the quotient to `Q` under which the quotient map is `q`. Both maps have the same kernel by the previous lemma, and `Stacks.Abelian.isoOfEpiSameKernel` gives the isomorphism.
- `mono_unit_app_of_supportedSections_eq_zero`: the unit at `F` is a monomorphism when `F` has no nonzero section supported in `Vᶜ`.
- `map_mem_supportedSectionsSubmodule`: morphisms preserve supported sections. Having no nonzero section supported in a subset `Z` passes to submodules (`supportedSections_eq_zero_of_mono`), and to the restriction and the pullback along an open immersion, for the preimage of `Z` (`supportedSections_eq_zero_of_restrict`, `supportedSections_eq_zero_of_pullback`).
- `stacks_isIso_restrictFunctor_map_pullback_map`: if `q` becomes an isomorphism over `V`, its pullback along any `f : X ⟶ Y` becomes one over `f⁻¹(V)`. `stacks_isIso_restrictFunctor_map_of_le`: becoming an isomorphism over `V` passes to smaller opens.
- `Stacks.Abelian.isoOfEpiSameKernel`, with `isoOfEpiSameKernel_fac`: in an abelian category, two epimorphisms `p`, `q` out of `A` such that `f ≫ p = 0 ↔ f ≫ q = 0` for every `f` into `A` have isomorphic targets, the isomorphism carrying `p` to `q`.

The module docstring states the universal property with the hypotheses that `q` restricts to an isomorphism on `V` and that `Q` has no sections supported in `Vᶜ`; `exists_cokernelSupportedSectionsIso` takes the monomorphism hypotheses above instead.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SupportedQuotient/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 24 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.mono_unit_app_of_iso`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.Scheme.Modules.isIso_restrictFunctor_map_of_le` is `AlgebraicGeometry.Scheme.Modules.stacks_isIso_restrictFunctor_map_of_le` here; `AlgebraicGeometry.Scheme.Modules.isIso_restrictFunctor_map_pullback_map` is `AlgebraicGeometry.Scheme.Modules.stacks_isIso_restrictFunctor_map_pullback_map` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
