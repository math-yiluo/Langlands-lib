# Additivity of sheaf direct images

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardRightExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let v : (C,J) ⥤ (D,K) be a continuous functor. `CategoryTheory.Functor.additive_sheafPushforwardContinuous` gives additivity of the direct image from K-sheaves to J-sheaves with values in a preadditive category. For ring sheaves S on C and R on D and a map φ : S ⟶ v_*R, `Stacks.SheafOfModules.PushforwardRightExact.additive_pushforward` gives additivity of the direct image of R-modules as S-modules.

Both proofs use that addition of maps is pointwise; restriction along the opposite functor reindexes the same underlying components, and restricting scalars leaves their addition unchanged. Neither result assumes almost cocontinuity or sheafification. The exactness and site-of-elements results described in the docstring are not proved in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PushforwardRightExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 39 declarations of the source file 2 are kept. The 37 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 4 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
