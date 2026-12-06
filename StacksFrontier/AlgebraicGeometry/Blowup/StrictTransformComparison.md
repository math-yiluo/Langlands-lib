# Strict transforms under equivalent blowup presentations

Module `StacksFrontier.AlgebraicGeometry.Blowup.StrictTransformComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ S, let b' : S' ⟶ S and b'' : S'' ⟶ S, and let e : S' ≅ S'' be an isomorphism over S (`e.hom ≫ b'' = b'`), with ideal sheaves E on S' and E' on S'' such that `E'.comap e.hom = E`. `Stacks.StrictTransform.baseChangeIso` identifies X ×_S S' with X ×_S S'' by the identity on X and e on the second factor, and commutes with both projections. It carries the exceptional preimage of E' and its open complement back to those of E, so `map_ideal` shows that the defining ideal of the strict transform of X for b' (the kernel of the inclusion of the exceptional complement) maps to the one for b''. `schemeIso` is the resulting isomorphism of the strict transforms of X, obtained by lifting through the closed immersion; it commutes with the closed immersions into the base changes (`schemeIso_hom_subschemeι`).

For a sheaf of modules F on X, `pullbackFstIso` identifies the pullback of pr_X^* F along `baseChangeIso` with pr_X^* F, and `sheafIso` identifies the pullback along `baseChangeIso` of the strict transform of F for b'' with the one for b'. It is built by `Stacks.Abelian.isoOfEpiSameKernel` from the two quotient maps, which kill the same morphisms (`comp_map_π_eq_zero_iff`): both become isomorphisms over the exceptional complement, and neither target has nonzero sections supported on the exceptional preimage.

In `Stacks.Blowup` this is applied to `AlgebraicGeometry.blowUpIso ℐ`, the isomorphism over S from the relative Proj of the Rees algebra sheaf to the glued blowup; `comap_exceptionalIdeal_blowUpIso_hom` checks the condition on the exceptional ideals. `blowUpPullbackIso`, `strictTransformIso` and `strictTransformSheafIso` are the resulting identifications; `strictTransformIso` commutes with the closed immersions and with the projections to the blowup. `pullbackStrictTransformModuleIso` identifies the pullback of `strictTransformModule f ℐ ℱ` along `strictTransformIso` with the pullback of the general strict transform of ℱ along the closed immersion of the general strict transform of X.

The module docstring also announces that the `Stacks.Blowup` strict transforms are the general ones by definition, the compatibility of `sheafIso` with the quotient maps, and the compatibility with the projections to X; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/StrictTransformComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 38 declarations of the source file 27 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
