# Extensionality for power series maps into separated rings

Module `StacksFrontier.RingTheory.MvPowerSeries.HomExt`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Maps from formal power series rings to an adically separated ring are determined by their restrictions to constants and their values on the variables, provided those values belong to the ideal of separation.

For commutative rings `R` and `S` with `IsHausdorff I S` for an ideal `I` of `S`, `powerSeries_hom_ext` proves this for ring homomorphisms from `PowerSeries R`. Under the same target hypothesis, `mvPowerSeries_hom_ext` proves it for `MvPowerSeries (Fin n) R` when the maps agree on every variable and each common value lies in `I`.

In one variable, subtracting the constant term gives a multiple of the variable. Induction then puts the difference of the two evaluations in every power of `I`, and separatedness makes it zero. The multivariate proof is an induction on `n`: it splits off a variable via `MvPowerSeries.finSuccEquiv` and applies the one-variable result, with the induction hypothesis giving agreement on the coefficient ring.

The ideal-membership condition supplies the extra factor of `I` at each step.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/MvPowerSeries/HomExt.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
