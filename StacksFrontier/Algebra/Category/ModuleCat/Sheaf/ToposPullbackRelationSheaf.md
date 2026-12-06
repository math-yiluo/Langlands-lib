# The sheaf of finite relations and its inverse image

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPullbackRelationSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of rings `R`, a sheaf of left `R`-modules `M` and a length `n`, `relationAmbient` is the sheaf of sets `Rⁿ × Mⁿ`. The generalized element `relationContract` is the sum ∑ᵢ aᵢ • xᵢ of the scalar products of the coordinate projections; `sections_relationContract` computes this expression on sections. The sheaf `relationSheaf` is the equalizer of this contraction and constant zero. Its inclusion `relationIota` is mono and `relationLift` factors maps whose contraction vanishes.

## Main results

- For a finite-product-preserving functor Φ between the categories of sheaves of sets, `relationAmbientComparison` identifies Φ of the ambient product with the ambient product of the transported ring and module. The inverse comparison carries the image of the contraction to the new contraction (`inv_comp_map_relationContract`); the zero map also corresponds (`inv_comp_map_zero`). The contraction comparison follows by transporting the formula for each summand.
- `relationEqualizerIso` identifies the new relation sheaf with the equalizer of the two mapped arrows. The two maps are lifts of the ambient comparison and its inverse, and are inverse by equalizer extensionality.
- If Φ also preserves finite limits, the comparison map `relationSheafComparison` from the new relation sheaf to Φ of the original relation sheaf is an isomorphism (`isIso_relationSheafComparison`, bundled as `relationSheafIsoPullback`), using preservation of the equalizer. Its inverse commutes with the ambient inclusions through the ambient comparison.

The sites and section universes may be independent. No sheafification is assumed; the relevant forgetful functors on the two sites are assumed to send sheaves to sheaves. The result is an isomorphism of sheaves, not a statement that sections of an inverse image come from sections over a fixed object of the original site.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackRelationSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 38 declarations of the source file 36 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Sheaves.ToposPullback.hom_comp_relationCoeff`, `Stacks.Sheaves.ToposPullback.hom_comp_relationElt`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
