# A well-founded criterion for singular-point blowup chains

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.SingularPointBlowupChain`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`SingularPointBlowupChain` records a finite chain of blowups at singular closed points, with every stage satisfying a specified property P. Chains may be empty, and one can prepend a blowup at a singular closed point of a scheme satisfying P to a chain on that blowup (`SingularPointBlowupChain.prepend`).

Suppose stages carry a multiset `M W` of elements of a type with a well-founded relation `r`. An empty measure must give regularity, and at a nonempty measure some singular closed-point blowup must preserve P and replace one entry by finitely many `r`-smaller ones (`Relation.CutExpand r`). Then `exists_singularPointBlowupChain_isRegular_of_wellFounded` constructs a chain ending at a regular scheme, by well-founded induction on that relation, which is well-founded by `WellFounded.cutExpand`. The decrease is an input rather than a claim about all surfaces.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/SingularPointBlowupChain.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
