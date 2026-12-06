# The affine tilde criterion and restriction to an open subscheme

Module `StacksFrontier.AlgebraicGeometry.Scheme.FunctorialityQuasiCoherent.Basic.SliceRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of modules M on Spec R, the counit `M.fromTildeΓ` from the sheaf associated to its global sections is invertible exactly when, for every f : R, restriction Γ(M, ⊤) → Γ(M, D(f)) is a localization at the powers of f. The two directions are separate theorems. `isLocalizedModule_restrict_of_isIso_fromTildeΓ` assumes `[IsIso M.fromTildeΓ]` and transports, along the counit, the corresponding fact for an associated sheaf, which comes from the section formula for `tilde`. Conversely, `isIso_fromTildeΓ_of_isLocalizedModule_restrict` takes the localization property for every f as a hypothesis. The counit's component on each basic open compares two localizations of the same module, so it is invertible there; a morphism of sheaves on Spec R that is invertible on every basic open is invertible, by stalks.

The file also compares sheaves of modules on the slice site of an open U of a scheme X with sheaves of modules on the open subscheme U. Under Mathlib's equivalence `Scheme.Modules.overEquiv U`, here `overRestrictEquiv`, the slice restriction `M.over U` corresponds to the geometric restriction (`overRestrictIso`) and to the pullback along the inclusion of U (`overRestrictPullbackIso`).

That a quasi-coherent sheaf on Spec R satisfies the localization hypothesis is not proved here. The module docstring announces that slice presentations transport along the identification; that transport is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 9.6.2 | `isLocalizedModule_tilde_restrict` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Scheme/FunctorialityQuasiCoherent/Basic/SliceRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 11 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
