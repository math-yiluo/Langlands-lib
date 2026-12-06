# Relative dimension functions and codimension one

Module `StacksFrontier.AlgebraicGeometry.Chow.DimensionFunction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `C = (S, δ)` be a Chow situation, with locally Noetherian universally catenary base S and dimension function `δ`, and let `p : X → S` be locally of finite type. `Stacks.Chow.deltaDimensionFunction` chooses the induced dimension function on X; `deltaDimensionFunction_apply` gives its value at x as `relativeDimension C.dimensionFunction p x`, that is δ(p(x)) + trdeg κ(x)/κ(p(x)), with the transcendence degree viewed as an integer. This uses the existence theorem for the relative dimension function over a universally catenary base.

If X is integral with scheme `δ`-dimension equal to the image of n ∈ ℤ in `EInt`, and x has coheight one in the specialization order, `deltaDimension_closure_singleton_eq_sub_one` gives `dim_δ closure({x}) = n − 1`. It applies the coheight-one dimension-drop theorem to the induced dimension function, with the pointwise identification from `deltaDimensionFunction_apply`.

The module docstring also announces the cycle of a Weil divisor on such an X and its delta-dimension n − 1; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/DimensionFunction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Chow.weilDivisorAlgebraicCycle_mem_cyclesOfDimension_sub_one`, `Stacks.Chow.weilDivisorCycleOfDeltaDimension`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
