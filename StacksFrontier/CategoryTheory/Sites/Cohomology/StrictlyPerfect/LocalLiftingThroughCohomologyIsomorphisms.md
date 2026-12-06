# Local lifting through cohomology isomorphisms

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.LocalLiftingThroughCohomologyIsomorphisms`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be a ringed site (universes of objects, morphisms and sections independent), U an object whose slice topology admits sheafification of abelian groups with `WEqualsLocallyBijective`, and E a complex of O|_U-modules that is strictly perfect and zero in degrees below a. Suppose f:G→F is an isomorphism on cohomology in degrees above a and an epimorphism in degree a. Then `exists_coveringSieve_lift_homotopy_general` shows that any map E→F locally factors through f up to cochain homotopy, along every arrow in a covering sieve of U.

Indeed, the mapping cone of f has zero cohomology in degrees at least a. The composite from E to that cone thus becomes null-homotopic after restriction, and exactness of Hom applied to the restricted cone triangle in the homotopy category gives the lift.

The module docstring also names an instance of this result at diagonal universes (Stacks 08FQ) as the main result; that instance is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/LocalLiftingThroughCohomologyIsomorphisms.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.exists_coveringSieve_lift_homotopy`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
