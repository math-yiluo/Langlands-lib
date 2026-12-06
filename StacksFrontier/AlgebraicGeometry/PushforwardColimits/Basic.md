# Affine pushforward preserves colimits of quasi-coherent diagrams

Module `StacksFrontier.AlgebraicGeometry.PushforwardColimits.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ S` be affine and `D` an objectwise quasi-coherent diagram of modules on `X`, with the required colimits of its shape. `preservesColimit_pushforward_comp_restrictFunctor` proves preservation after restricting the pushforward to any affine open `V ⊆ S`. The preimage is affine; the open-base-change comparison rewrites the composite as restriction to `f⁻¹(V)` followed by direct image between affine schemes. Both preserve the colimit under the given hypotheses.

`preservesColimit_pushforward_of_isAffineHom` uses this to show that the colimit comparison for `f_*` restricts to an isomorphism on every affine open of `S`. Since these opens cover `S`, the comparison itself is invertible. Colimits are formed in the ambient module categories, with quasi-coherence imposed on the diagram objects. The module docstring also announces a coproduct form of the result, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PushforwardColimits/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.PushforwardColimits.isIso_coproductComparison_pushforward`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
