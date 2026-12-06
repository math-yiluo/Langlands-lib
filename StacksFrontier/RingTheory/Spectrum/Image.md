# Vanishing of a product of linear factors

Module `StacksFrontier.RingTheory.Spectrum.Image`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In the namespace `Stacks.Spectrum.PolynomialQuotientImage`, for a commutative ring `R`, numbers `d i` and elements `α i j ∈ R` (`i : Fin n`, `j : Fin (d i)`):

- `factoredPoly d α i` is the polynomial `∏ⱼ (Xᵢ − C (α i j))` in `MvPolynomial (Fin n) R`; `factoredPoly_def` states this formula.
- `exists_eq_of_factoredPoly_eq_zero`: if a ring homomorphism `φ` from `MvPolynomial (Fin n) R` to a domain kills every `factoredPoly d α i`, then for each `i` there is a `j` with `φ (C (α i j)) = φ (Xᵢ)`. The proof applies `φ` to the product and uses that a domain has no zero divisors.

The comments of the file state Stacks 0532, on the image of `Spec` of a quotient of `R[T₁, …, Tₙ]` in `Spec R`, and Stacks 07M3; neither is proved in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Spectrum/Image.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 3 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
