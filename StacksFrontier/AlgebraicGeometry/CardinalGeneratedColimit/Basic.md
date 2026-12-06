# Spanning families and quasi-coherent submodules

Module `StacksFrontier.AlgebraicGeometry.CardinalGeneratedColimit.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On an affine open `U` of a scheme X, `Stacks.AlgebraicGeometry.CardinalGeneration.gsOfSpanningFamily` turns a family `t : ι → Γ(M, U)` spanning `Γ(M, U)` over `Γ(X, U)`, for a quasi-coherent module M, into generating sections of the restriction `M|_U`, indexed by exactly ι (`gsOfSpanningFamily_I`). The construction transports the family to the associated module on `Spec Γ(X, U)`, uses its generating sections there, and transports them back.

In `Stacks.AlgebraicGeometry.GabberColimit`, let F be a quasi-coherent module and N a compatible family of submodules of the sections of F over the affine opens. N cuts out a subsheaf `compatibleModule F N hN` whose sections are the sections of F lying locally in N; `mkSection` and `valSection` pass between the two descriptions. By `isLocallyIn_iff_mem`, over an affine open lying locally in N is membership in N. `isLocalizedModule_compatibleModule` shows that the sections over a basic open `X.basicOpen a` of an affine open U are the localization away from `a` of the sections over U: compatibility identifies the submodule there with the localization of the submodule over U. The affine localization criterion then gives `isQuasicoherent_sheafSubmodule`.

The module docstring also announces the colimit assertion of Tag 077N, its reduction to every section of `F` being a section of some bounded quasi-coherent subobject, and the generation bound for the subsheaf spanned by a family of bounded spans; those results are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CardinalGeneratedColimit/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 29 declarations of the source file 15 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
