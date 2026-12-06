# Comparing integer iterates of autoequivalences

Module `StacksFrontier.CategoryTheory.Equivalence.PowIntertwiner`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Definitions

Let `e, e′` be autoequivalences of categories `A, B`, and let `R : A ⥤ B` be a functor with a family of isomorphisms `R(eM) ≅ e′(RM)`. `Stacks.Equivalence.powIntertwineObj` constructs `R(e^nM) ≅ (e′)^n(RM)` for every `n ∈ ℤ`. This is an objectwise comparison; no naturality of the given family is assumed and no natural isomorphism is asserted.

## Construction

`Stacks.Equivalence.inverseIntertwineObj` gives `R(e⁻¹N) ≅ e′⁻¹(RN)`: the unit for e′ at `R(e⁻¹N)`, followed by e′⁻¹ applied to the inverse of the supplied comparison at `e⁻¹N` and the image under R of the counit for e. `Stacks.Equivalence.powNatIntertwineObj` iterates the comparison for natural exponents, reducing `n + 2` to `n + 1` at the object `eM` and pushing the comparison at M through the `(n + 1)`st iterate of e′. Negative exponents use that natural-number construction on the two quasi-inverses, with `inverseIntertwineObj` as the comparison.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Equivalence/PowIntertwiner.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Equivalence.powIntertwineObj_neg_one`, `Stacks.Equivalence.powIntertwineObj_one`, `Stacks.Equivalence.powIntertwineObj_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
