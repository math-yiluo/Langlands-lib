# An affine basis from nonvanishing loci of common-degree twists

Module `StacksFrontier.AlgebraicGeometry.CommonDegreeTwist.AffineSectionBasis`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `Y` be an open of `Proj S` with a finite cover by standard opens of a single positive degree `d`. The abbreviation `restrictedTwist` restricts the twist to `Y`, and `restrictedDegreeSection` restricts the section defined by a homogeneous element. For `f` of degree `nd`, `nonvanishingLocus_restrictedDegreeSection` identifies the nonvanishing locus of that section with `D₊(f) ∩ Y` as an open of `Y`. The proof pulls the nonvanishing locus back along the open immersion and uses `mem_nonvanishingLocus_degreeSection_iff'`: on the invertible locus `W_d`, the section of `𝒪(nd)` attached to `f` is nonvanishing exactly on `D₊(f)`. That lemma transports the corresponding result of another file through `mem_nonvanishingLocus_sectionsOfTop_iff'`, which says that on any scheme the library's two definitions of the nonvanishing locus (`Stacks.Ample.nonvanishingLocus` and `Stacks.SheafOfModules.nonvanishingLocus`) agree.

`isBasis_affineNonvanishing_restrictedTwist` says that affine nonvanishing loci of sections of the restricted twists in positive multiples of `d` form a basis. For a point in a given open, choose a standard open `D₊(r)` about the point inside it, a homogeneous component `p` of `r`, of degree `i`, not vanishing at the point, and a member `D₊(g)` of the degree-`d` cover containing the point. Then `(pg)^d` is homogeneous of degree `(d + i)d` and `D₊((pg)^d) = D₊(p) ∩ D₊(g)`; its preimage in `Y` is affine and gives the desired basis neighbourhood.

These are the nonvanishing and affine-basis calculations of Tag 01MW. The common-degree cover is an input. The module docstring also announces the basis statement without affineness and the existence of a common degree for a quasi-compact open (Tag 01MW as stated); neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CommonDegreeTwist/AffineSectionBasis.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 7 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.CommonDegreeTwist.exists_degree_forall`, `Stacks.AlgebraicGeometry.CommonDegreeTwist.isBasis_nonvanishing_restrictedTwist`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
