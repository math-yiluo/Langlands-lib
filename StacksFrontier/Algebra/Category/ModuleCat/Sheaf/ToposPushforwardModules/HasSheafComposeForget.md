# Forgetting commutativity preserves the sheaf condition

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPushforwardModules.HasSheafComposeForget`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On any site, forgetting commutativity turns a sheaf of commutative rings into a sheaf of rings, with no size condition between the site and the universe of sections.

## Main definitions and results

- `AlgebraicGeometry.preservesLimitsOfSize_forget₂_commRingCat_ringCat`: `forget₂ CommRingCat RingCat` preserves limits of every size. It creates limits, and a limit of commutative rings exists exactly when the limit of the underlying types does.
- `Stacks.hasSheafCompose_forget₂_commRingCat J`: for any site `J` and any universe of sections, `J.HasSheafCompose (forget₂ CommRingCat RingCat)`, obtained from the previous result by Mathlib's `hasSheafCompose_of_preservesLimitsOfSize`.
- `Stacks.SheafOfModules.Tensor.ringSheaf R`: for a sheaf of commutative rings `R`, the sheaf of rings `R ⋙ forget₂ CommRingCat RingCat`; sheaves of `R`-modules are `SheafOfModules (ringSheaf R)`.
- Instances: the section rings of `ringSheaf R` are commutative; modules over a section ring of `R` and over the corresponding section ring of `ringSheaf R` are identified in both directions; presheaves of modules over `ringSheaf R` get the objectwise monoidal and symmetric structure of `PresheafOfModulesOfCommRing`.

## Watch for

- `hasSheafCompose_forget₂_commRingCat` is a `theorem`, not an `instance`, on purpose: several structures of the library carry their own witness of the class, and the file's notes say a global instance would put a second term of the class in scope. Use it with `letI` or `haveI` where a witness is wanted.
- `ringSheaf` uses the unrestricted theorem, so the section universe `w` stays independent of the site universes.

## References

Tag 03AD.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPushforwardModules/HasSheafComposeForget.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 8 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.Tensor.ringSheafPresheafTensorLeftPreservesColimits`, `Stacks.SheafOfModules.Tensor.ringSheafPresheafTensorRightPreservesColimits`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
