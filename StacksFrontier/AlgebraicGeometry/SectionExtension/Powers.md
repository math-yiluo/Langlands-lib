# Powers and restriction of homogeneous sections

Module `StacksFrontier.AlgebraicGeometry.SectionExtension.Powers`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Homogeneous sections of tensor powers of an `𝒪_X`-module `L` can be raised to powers in the graded section ring. Under a scalar relation on an open, taking the same power of both sections raises the scalar by that exponent.

`Stacks.SectionExtension.powSec` takes a degree-d section a to a degree-dk section for each natural number k. It starts with the identity of the monoidal unit and multiplies on the right by a at each successor. The degree dk is indexed so that the successor rule needs no transport.

For arbitrary module morphisms, `resTop_app` makes restriction commute with applying the morphism, and `resTop_app_of_res_eq` transports scalar identities by linearity. For an invertible L, `resTop_globalSection_powSec` shows that if s restricts to f • a on U, for a and s of the same degree, then sᵏ restricts to fᵏ • aᵏ there. The proof inducts using the section product as a module morphism and commutes the factors to apply the inductive hypothesis. It works on any open U.

For invertible L, `nvLocus_powSec_succ` identifies the locus of a successor power with the intersection of the preceding locus and that of a. `nvLocus_powSec` consequently preserves the locus for k ≥ 1, conditional on `h1`, the equality of loci at k = 1. `nvLocus_powSec_one` in the ample extension file proves that base case.

## References

Stacks Project, Tag 01PW and Tag 01CV.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionExtension/Powers.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
