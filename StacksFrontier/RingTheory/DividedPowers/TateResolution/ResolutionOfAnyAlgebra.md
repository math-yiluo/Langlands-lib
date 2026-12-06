# Every commutative algebra admits a Tate resolution

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.ResolutionOfAnyAlgebra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_tateResolution`: for commutative rings `R` and `S` in one universe and an `R`-algebra structure on `S`, there are a type `σ` in that universe and a surjective `R`-algebra map `φ : MvPolynomial σ R →ₐ[R] S` with `Nonempty (Resolution R S σ φ)`.

The proof takes the tautological presentation with one variable `X_s` for each `s ∈ S`, sent to `s`, and applies `tateResolution` to it. No finiteness or Noetherian hypothesis on `R` or `S` is needed, and the presentation and resolution may be infinite. This is the existence part of Stacks Project Tag 09PN.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/ResolutionOfAnyAlgebra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
