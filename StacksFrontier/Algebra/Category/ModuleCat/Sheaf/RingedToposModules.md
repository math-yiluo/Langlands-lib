# Inverse and direct image of modules over the inverse-image ring

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposModules`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of topoi `f : Sh(C) ⟶ Sh(D)` and a sheaf of rings `O` on the target, `Stacks.Sheaves.RingedToposModules.inverseImageModules` sends an `O`-module sheaf to an `f⁻¹O`-module sheaf. The functor `directImageModules` takes direct image and restricts scalars along the unit `O ⟶ f_*f⁻¹O`. The isomorphism `inverseImageModuleSheafIso` identifies the underlying sheaf of sets of the inverse image with the inverse image of the underlying sheaf. The result `inverseImageAdjDirectImageModules` exhibits these functors as an adjoint pair.

## Main definitions and proof

- `ofSheafHom` and `homEquivSubtype` identify module morphisms with set-sheaf morphisms compatible with addition and scalar multiplication. The lemma `homEquiv_binary_iff` relates compatibility with binary operations for a map and its adjunct, using the binary-product comparisons of the adjunction. Inverse image preserves these products, so the adjunction of set sheaves induces `toposModulesHomEquiv`; naturality gives the module adjunction.
- For a map θ of presheaves of commutative rings whose endpoints are sheaves as presheaves of rings (read as sheaves of rings by `commRingSheaf`, and θ by `commRingSheafMap`), `extendScalars` sheafifies the sectionwise tensor product. The adjunction `extendRestrictScalarsAdjunction` follows by composing the presheaf change-of-rings adjunction with sheafification and using the full faithfulness of the inclusion of sheaves.
- If a sheaf of rings has commutative sections, `inverseImageCommRingPresheaf` gives a presheaf of commutative rings after applying a finite-product-preserving functor of set sheaves: symmetry of the multiplication map implies commutativity of the transported operations on sections.

## Watch for

The inverse/direct image adjunction assumes on both sites that forgetting rings and abelian groups to sets preserves the sheaf condition; the section universes of the two sites are independent. Change of rings instead assumes weak sheafification of abelian groups and the local-bijectivity characterization of maps inverted by sheafification. The module docstring also announces morphisms of ringed topoi and the pullback–pushforward adjunction of Tag 03D7 for them; they are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03D3](https://stacks.math.columbia.edu/tag/03D3) | `toposModulesHomEquiv` | the canonical bijection `Hom_{f⁻¹O}(f⁻¹G, F) = Hom_O(G, f_*F)` itself |
| [03D3](https://stacks.math.columbia.edu/tag/03D3) | `inverseImageAdjDirectImageModules` | the bijection as an adjunction, hence natural in both variables |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposModules.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 71 declarations of the source file 43 are kept. The 28 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 9 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
