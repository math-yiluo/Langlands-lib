# Čech cocycles as compatible local fractions

Module `StacksFrontier.RingTheory.LocalCohomology.SectionsIso.Kernel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring, `f : Fin r → R` and `M` an `R`-module. `cechTermOneEquiv` identifies the degree-one term of the Čech complex of `f` and `M` with the product of the localizations `M_{f_i}`, indexing its summands by singletons through `cardOneEquiv`. `cechComponentTwo_cechD_one` computes the component of `d¹ x` at a two-element set `{a, b}`: the images of the coordinates `x_a` and `x_b` in `M_{f_a f_b}`, added with the signs `cechSign {a} b` and `cechSign {b} a`. These signs are opposite and each is its own inverse, so the component vanishes exactly when the two images agree.

`mem_ker_cechD_one_iff` proves that a cochain lies in the kernel of `cechD f M 1` exactly when its tuple lies in `cechCompatible f M`, i.e. any two coordinates have equal images in `M_{∏ i ∈ t, f i}` for every `t` containing both indices; agreement over a larger `t` follows from agreement over `{a, b}` by composing transition maps. `kerCechDOneEquivCechCompatible` restricts `cechTermOneEquiv` to a linear equivalence from that kernel onto the compatible tuples.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/SectionsIso/Kernel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
