# Tensoring with the dual and mapping into sheaf-hom

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorDualSheafHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let 𝒪 be a presheaf of commutative rings whose underlying presheaf of rings is a sheaf on (C, J). For sheaves of 𝒪-modules E and F, the file constructs (in the namespace `Stacks.SheafOfModules`) the natural map from the sheaf tensor product F ⊗ E^∨ to the sheaf-hom from E to F.

`rankOneHomSection` sends a section f of F and a dual section λ of E over U to the map g ↦ λ(g) · f on the slice over U, restricting f to the domain of g. Linearity in both inputs and compatibility with restriction give the presheaf map `tensorDualHomPresheaf` out of the pointwise tensor product. The sheafification adjunction gives `tensorDualToSheafHom`.

If E has a finite dual basis (eᵢ, λᵢ) over U, `bijective_tensorDualHomPresheaf_app_of_finiteDualBasis` proves bijectivity there for arbitrary F. The inverse sends a local homomorphism a to the sum of a(eᵢ) ⊗ λᵢ. The two inverse identities follow from the dual-basis expansion for sections of E and for sections of its dual. If such bases are supplied on a family covering the terminal sheaf, they restrict along arrows into members of the family. This gives local injectivity and surjectivity (`isLocallyInjective_tensorDualHomPresheaf`, `isLocallySurjective_tensorDualHomPresheaf`). Then `isIso_sheafify_map_tensorDualHomPresheaf` gives an isomorphism after sheafification, and the sheafification counit yields `isIso_tensorDualToSheafHom`.

The sheaf comparison assumes weak sheafification of abelian groups and that it inverts exactly locally bijective maps. The rings and modules are in universe `max u v` for a site of object universe `u` and morphism universe `v`. The hypothesis is explicit finite dual bases for E on a covering family. The module docstring also lists the formula of the map on local pure tensors and a version with the per-object local-summand hypothesis of Tag 0FNY, and says that the main result carries a Tag 08JJ attribute; none of these is in this file. This is the module-level step in the proof of Tag 08JJ, not an assertion about derived duals or complexes.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 5.4.2 | `isIso_tensorDualToSheafHom` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorDualSheafHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 19 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.isIso_tensorDualToSheafHom_of_localSummand`, `Stacks.SheafOfModules.rankOneHomSection_self`, `Stacks.SheafOfModules.sheafHomEval_self`, `Stacks.SheafOfModules.sheafHomEval_zero`, `Stacks.SheafOfModules.tensorDualHomPresheaf_self`, `Stacks.SheafOfModules.tensorDualToSheafHom_self`, `Stacks.SheafOfModules.tensorDualToSheafHom_toTensorSheafSection`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
