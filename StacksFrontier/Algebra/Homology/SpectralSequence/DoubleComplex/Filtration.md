# Weight filtration of a double complex totalization

Module `StacksFrontier.Algebra.Homology.SpectralSequence.DoubleComplex.Filtration`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `K` be a `ℤ × ℤ`-indexed double cochain complex in an abelian category, with total complex `Tot(K)`, and write `Kⁱʲ` for the term `(K.X i).X j`. For a decidable predicate `P` on bidegrees, `totalProjector P n` acts on `Totⁿ` as the identity on the summands `Kⁱʲ` (`i + j = n`) satisfying `P` and as zero on the others. The total differential restricts on `Kⁱʲ` to `d₁ + (-1)ⁱ d₂` through the summand inclusions (`ι_total_d`). Checking on these inclusions proves that the projector is idempotent and, for `P` closed under raising either coordinate, compatible with the differential (`totalProjector_d`). `subcomplexOfSubobjects` is the subcomplex cut out by a family of subobjects stable under the differential.

For a weight `w i j` nondecreasing in each coordinate, `totalFiltration` is the filtration of `Tot(K)`, indexed by `ℤᵒᵖ`, whose step `p` is the image of the projector onto `{w ≥ p}`. The steps decrease in `p`; `totalFiltration₁` takes `w` to be the first coordinate.

If `Kⁱʲ` is the only summand of `Totⁿ` of weight `p`, `zeroPageObjectIso` identifies the page-zero quotient `Z₀/(D₀ ⊓ Z₀)` at `(p, n)` with `Kⁱʲ`, through the projection onto that summand (`π_zeroPageObjectIso_hom`). Here `Z₀` is the step `p` (`cycles_zero_stepSubobject`) and `D₀ ⊓ Z₀` the step `p + 1` (`boundaries_inf_cycles_zero_stepSubobject`); the projector for step `p` is the one for step `p + 1` plus the projection-inclusion of `Kⁱʲ`, and general lemmas on cokernels of images of idempotents (`imageRetraction`, `cokernelIsoOfComplement`, `cokernelIsoOfProjectors`) give the isomorphism. This is a quotient calculation; no spectral sequence object appears.

The module docstring also announces the filtration by the second coordinate and the characterization of the steps as the least subobjects containing the relevant summands; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/SpectralSequence/DoubleComplex/Filtration.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 55 declarations of the source file 50 are kept. The 5 left out are not needed by the results for which the extract is made: `HomologicalComplex₂.isLeast_totalFiltration_aux`, `HomologicalComplex₂.isLeast_totalFiltration₁`, `HomologicalComplex₂.isLeast_totalFiltration₂`, `HomologicalComplex₂.totalFiltration₂`, `HomologicalComplex₂.totalProjector_le_of_forall`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
