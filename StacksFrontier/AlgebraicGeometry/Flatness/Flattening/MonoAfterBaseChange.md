# Injectivity and short exactness after base change of affine schemes

Module `StacksFrontier.AlgebraicGeometry.Flatness.Flattening.MonoAfterBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X and S be affine, with f : X → S and a map α between quasi-coherent modules on X. If its map on global sections is universally injective over Γ(S,⊤), `mono_pullback_map_of_universallyInjective_of_isAffine` shows that α stays monic on X ×_S T for any T → S. The proof covers X ×_S T by the open charts Spec(Γ(X,⊤) ⊗ Γ(T,W)), for W an affine open of T: on such a chart the pullback of α is the associated sheaf of the extension of scalars of its map of sections, and extending scalars from Γ(X,⊤) is the same as tensoring over Γ(S,⊤) with Γ(T,W). Universal injectivity makes that extension of scalars injective, the associated-sheaf functor preserves finite limits and so turns it into a monomorphism, and monomorphy is detected on the cover through stalks.

The theorem `shortExact_map_pullback_of_universallyInjective_of_isAffine` gives the resulting preservation of a short exact sequence with such a first map, since pullback is already right exact. Public helpers show that the stalk of the underlying presheaf of abelian groups is exact (`Scheme.Modules.presheafStalk_preservesFiniteLimitsAndColimits`, by Stacks Tag 01AG), that a module with zero such stalk at x has no support at x (`Scheme.Modules.notMem_supp_of_presheafStalk_isZero`), and that a map which is monic on all these stalks is monic (`Scheme.Modules.mono_of_presheafStalk_mono`). The statements for a general source and base, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Flattening/MonoAfterBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 30 declarations of the source file 28 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.mono_pullback_map_of_universallyInjective`, `AlgebraicGeometry.shortExact_map_pullback_of_universallyInjective`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
