# Evaluating the tensor pairing with the inverse power

Module `StacksFrontier.AlgebraicGeometry.PicardBaseChange.MulIsomorphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a site with a sheaf of commutative rings and additive weak sheafification and locally bijective weak equivalences, `Stacks.SheafOfModules.Invertible.toSheafify_tensorProductIso` says that isomorphisms of the two factors carry the sheafified image of a pure tensor to the image of the tensor of its two transported sections. This is naturality of the sheafification unit on the tensor presheaf.

For invertible L, `mulNegOneIso` identifies `L ⊗ L^{⊗ -1}` with the structure sheaf by first identifying L with its first power. Its value on the sheafified image of `s ⊗ t` is `sectionMulNegOne` (`mulNegOneIso_toSheafify`). The module docstring announces the multiplication clause of Tag 0CDX (the product `Γ(X, L) ⊗ Γ(X, L^{⊗ -1}) → Γ(X, 𝒪_X)` is an isomorphism when `L` becomes trivial after a faithfully flat base change of a quasi-compact quasi-separated `X`) and the pulled-back multiplication; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PicardBaseChange/MulIsomorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 3 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
