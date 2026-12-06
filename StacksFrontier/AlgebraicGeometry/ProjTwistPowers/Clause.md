# A basis of nonvanishing opens from positive powers of the Proj twist

Module `StacksFrontier.AlgebraicGeometry.ProjTwistPowers.Clause`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a nonnegatively graded commutative ring generated over `A₀` by `A₁`. `exists_pos_degree_basicOpen` finds a standard open of positive degree inside any open neighbourhood of a point of `Proj A`: take an element whose basic open contains the point and lies in the open, select a homogeneous component of it not vanishing at the point, then multiply by a degree-one element surviving there. `whereInvertible_one_eq_top` uses the degree-one cover to show that the invertible locus for degree one is the whole scheme.

On that locus `mem_nonvanishingLocus_degreeSection_iff_of_eq` reads the fibrewise nonvanishing of the section of `𝒪(d)` associated to homogeneous a as membership in `D₊(a)`. `nonvanishingLocusDegreeSection` proves the resulting equality of loci on all of Proj, for each degree d; this statement, quantified over all graded rings generated in degree one, is the proposition `NonvanishingLocusDegreeSection`. `projOneBasisClause_of_nonvanishingLocusDegreeSection` assumes that proposition, transports the sections from `𝒪(d)` to `𝒪(1)^(⊗d)` and applies the positive-degree basic-open basis; `projOneBasisClause` supplies that proposition, proving the basis assertion under degree-one generation.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 2.6.3 | `nonvanishingLocusDegreeSection` | special case |
| EGA | II 3.3.3 | `nonvanishingLocusDegreeSection` | affine base Y = Spec A |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjTwistPowers/Clause.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
