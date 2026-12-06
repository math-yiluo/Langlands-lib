# Divided power polynomials over the even subalgebra

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.EvenVariableDividedPowers.EvenPolynomial`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring B, the one-variable algebra `EvenVariableAlgebra B` (sums Σ bₙT⁽ⁿ⁾ with binomial multiplication) is compared with the divided power algebra `DividedPowerAlgebra B (Unit →₀ B)`; names are in `DividedPowers.TateResolution`.

- `evenPolynomialDPAEquiv` is the B-linear equivalence matching the basis T⁽ⁿ⁾ (`evenPolynomialBasis`) with the basis of divided powers `dp B n` of the generator (`dividedPowerPolynomialBasis`). Checking products on monomials (`evenPolynomialDPAEquiv_map_mul`) makes it a ring equivalence `evenPolynomialDPARingEquiv`; `evenPolynomial_mul_comm` gives the instance `evenPolynomialCommRing`.
- `dividedPowerPolynomialAugmentation_evenPolynomialDPAEquiv`: the augmentation of the image of x is its constant coefficient. `dividedPowerPolynomialIdeal_mem_iff_augmentation_mem`: an element lies in I·P plus the augmentation ideal exactly when its augmentation lies in I.

Private auxiliaries then take B to be the even subalgebra of a strictly graded-commutative A carrying a `DividedPowerStructure`, and d even and positive: they identify the even part of the extension by a variable of degree d with this one-variable divided power algebra, an element of that even part being positive even exactly when its constant coefficient is positive even in A. Under the identification the ideal carrying the canonical divided powers of the divided power polynomial algebra corresponds to the positive even part of the extension.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/EvenVariableDividedPowers/EvenPolynomial.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 49 declarations of the source file 47 are kept. The 2 left out are not needed by the results for which the extract is made: `DividedPowers.TateResolution.evenPolynomialDividedPowers`, `DividedPowers.TateResolution.evenPolynomialPositiveIdeal`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
