# The sheaf of finite-rank factorizations and its inverse image

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPullbackFactorizationSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of rings `R`, a sheaf of left `R`-modules `M`, and natural numbers `n` and `l`, the ambient sheaf of sets `factorizationAmbient` is `Rⁿ × (Mˡ × (Rⁿ)ˡ)`. Its coordinates are the coefficients aᵢ, generators tₖ and matrix entries Bₖᵢ. The morphism `factorizationContract` collects the row expressions ∑ᵢ Bₖᵢaᵢ; `factorizationElt` gives the module element ∑ₖ Bₖᵢ • tₖ for each i. The lemmas `sections_factorizationRow` and `sections_factorizationElt` identify these expressions on sections over any object of the site.

## Main definitions and results

- `Stacks.Sheaves.RelationSheaf.factorizationSheaf R M n l` is the equalizer of the contraction and the constant-zero map to `Rˡ`. Each row is zero after the inclusion `factorizationIota` (`factorizationIota_comp_factorizationRow`), by taking its projection in the equalizer equation.
- A finite-product-preserving functor Φ between categories of sheaves of sets carries the ambient product to the corresponding product for the transported ring and module (`pullbackRingSheaf J Φ R` and `pullbackModuleObj J Φ R M`), by the isomorphism `Stacks.Sheaves.ToposPullback.factorizationAmbientComparison`. Theorems `inverseImageRingElt_factorizationRow` and `inverseImageModuleElt_factorizationElt` identify the row and module expressions after transport, using compatibility with sums, multiplication and the scalar action.
- `factorizationSheafComparison` maps Φ of the factorization sheaf into the factorization sheaf for the transported ring and module. It is constructed by lifting the transported ambient inclusion into the target equalizer. `factorizationSheafComparison_comp_factorizationIota` identifies the resulting map on the ambient coordinates.

## Watch for

`factorizationSheafComparison` is only a morphism; the file does not show that it is an isomorphism. It uses preservation of finite products, not preservation of equalizers. The underlying ring and additive-group forgetful functors are assumed to send the relevant sheaves to sheaves. The zero used in the defining equation is the zero of the ring of generalized elements, not a categorical zero morphism.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackFactorizationSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 38 declarations of the source file 35 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Sheaves.ToposPullback.comp_piLift`, `Stacks.Sheaves.ToposPullback.map_factorizationContract_comp_piComparison`, `Stacks.Sheaves.ToposPullback.map_factorizationZero_comp_piComparison`.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
