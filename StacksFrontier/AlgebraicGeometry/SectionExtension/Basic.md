# Section ratios and nonvanishing bases

Module `StacksFrontier.AlgebraicGeometry.SectionExtension.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module L on a scheme X, a ratio of global sections on a nonvanishing open lets one express smaller basic opens using global sections of tensor powers of L.

## Results

- `Stacks.SectionExtension.IsSectionRatio` is the proposition that for every global section s of a positive tensor power and every function g on its nonvanishing open, there are global sections t and σ of a common nonnegative tensor power with σ nowhere vanishing there and t restricting to g • σ.
- `resTop U t` is the restriction of a global section `t` to `U`.
- `nonvanishingOpen_inf_eq_basicOpen` proves that for global sections t and σ of any invertible module, if σ is nowhere vanishing on U and t restricts to g • σ there, then the intersection of U with the nonvanishing open of t is the basic open of g. Its pointwise form `mem_nonvanishingLocus_iff_isUnit_of_res_eq` checks where the germ of g is a unit.
- `exists_tensorPow_section_nonvanishingLocus_eq` realizes a homogeneous section-ring element as a section of the corresponding integer tensor power with the same locus. `exists_powNonvanishingOpen_eq_inf` then realizes an intersection of two such opens using the product section.
- Under `IsSectionRatio`, `exists_powNonvanishingOpen_eq_basicOpen` realizes every basic open within the nonvanishing open of a positive-degree section as another positive-degree nonvanishing open, by multiplying the numerator by the original section.
- Under the same premise and ampleness, `isBasisNonvanishing_of_isSectionRatio` shows that the nonvanishing opens form a topological basis. It refines the affine nonvanishing cover with basic opens. `isBasisAffineNonvanishing_of_isSectionRatio` obtains the affine basis from it by the imported fact that the affine nonvanishing opens then form a basis too (Tag 01PX).

## Scope

The hypothesis `h : IsSectionRatio X L` is assumed in the reductions. It asks for a weakened structure-sheaf version of surjectivity in Tag 01PW, with a flexible denominator in place of a power of s. The predicate imposes no quasi-compactness or quasi-separatedness on X and applies to nonaffine opens too. The two basis results are the implications from clause (1) to clauses (3) and (4) of Tag 01Q3. The module docstring also announces the equivalence of ampleness with these basis properties, which is not in the file.

## References

Stacks Project, Tag 01PW, Tag 01Q3, Tag 01PX, Tag 01PV, Tag 01CY, and Tag 01CV. EGA I, Section 6.8.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionExtension/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 9 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SectionExtension.isAmple_iff_isBasisAffineNonvanishing`, `Stacks.SectionExtension.isAmple_iff_isBasisNonvanishing`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
