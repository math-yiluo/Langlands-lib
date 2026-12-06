# Dévissage on an irreducible closed support

Module `StacksFrontier.AlgebraicGeometry.CoherentDevissage.IrreducibleSupportCriterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`property_of_irreducible_support` (Tag 01YH): let X be a Noetherian scheme, Z₀ ⊆ X closed and irreducible with generic point ξ, and P a property of `𝒪_X`-modules such that

1. in every short exact sequence of coherent modules, if two of the three terms have P then so does the third;
2. P holds for `i_* I` for every closed immersion `i : Z ⟶ X` with Z integral and range strictly inside Z₀, and every quasi-coherent ideal I of `𝒪_Z`;
3. there is a coherent G with P G, support equal to Z₀, and stalk `G_ξ` killed by the maximal ideal of `𝒪_{X,ξ}` and of length one over it.

Then P holds for every coherent module supported in Z₀.

`property_terminal_of_property`: a property satisfying (1) that holds for one coherent module G holds for the zero module, by the sequence `G ⟶ G ⟶ 0`. `coherent_pushforward_ideal` (alias): `i_*` of a quasi-coherent ideal along a closed immersion into a locally Noetherian scheme is coherent. The file also registers, locally, the complete lattice of submodules of a module and the weak Serre class of coherent modules.

Proof outline, through private lemmas:

- A coherent module supported in Z₀ but not at ξ has support strictly inside Z₀, so the fixed-support form of the ideal-pushforward criterion and (2) give P for it.
- A quasi-coherent ideal on an integral scheme is zero or equal to the structure sheaf near the generic point; a nonzero coherent one is supported everywhere, so its direct image is supported on the range of i.
- `coherent_submodule_inf`: the intersection of two coherent submodules of a coherent module is coherent.
- For i with range Z₀, Tag 01YE embeds `i_*` of a finite coproduct of copies of one ideal into G, isomorphically near ξ. A nonzero summand `i_* A` maps injectively into the simple stalk `G_ξ`, hence bijectively, so the cokernel misses ξ and P holds for `i_* A`. For another nonzero quasi-coherent ideal I, both inclusions of `I ⊓ A` have cokernels missing ξ, which transfers P to `i_* I`; zero ideals are handled by P on the zero module.
- The ideal-pushforward criterion, applied to "P holds, or the support is not inside Z₀", concludes.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01YH](https://stacks.math.columbia.edu/tag/01YH) | `property_of_irreducible_support` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 5.3.4 | `coherent_submodule_inf` | intersection clause |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CoherentDevissage/IrreducibleSupportCriterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 45 declarations of the source file 39 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.IrreducibleSupportDevissage.epi_stalk_surjective`, `Stacks.AlgebraicGeometry.IrreducibleSupportDevissage.isLocallySurjective_toSheaf_of_epi`, `Stacks.AlgebraicGeometry.IrreducibleSupportDevissage.supp_of_mono`, `Stacks.AlgebraicGeometry.IrreducibleSupportDevissage.supp_pushforward_ideal_eq_range`, `Stacks.AlgebraicGeometry.IrreducibleSupportDevissage.support_middle_subset`, `Stacks.AlgebraicGeometry.IrreducibleSupportDevissage.support_shortExact`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
