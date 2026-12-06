# Comparing sheaf cohomology with hypercohomology

Module `StacksFrontier.AlgebraicGeometry.Duality.CohomologyHypercohomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The isomorphism `rightDerivedCompRestrictScalarsIso` moves restriction of scalars past the right derived functors of an additive functor to modules, using exactness of restriction of scalars. For f : X → Spec A with A commutative and any models of D(𝒪_X) and D(A), `rightDerivedGlobalSectionsIsoDerivedCohomology` identifies ordinary right derived global sections in degree `n` with degree-`n` cohomology after placing the sheaf in degree zero and applying derived global sections.

Over a field k, with the locally small models, `cohomologyOverFieldFunctorIsoDerivedCohomology` gives Hⁿ(X, −) ≅ Hⁿ(RΓ(X, (−)[0])) as functors to k-vector spaces, and `cohomologyOverFieldLinearEquivDerivedCohomologyOverField` gives the corresponding linear equivalence on each sheaf. Naturality identifies the linear maps induced by a morphism of sheaves on the two sides (`cohomologyOverFieldIsoDerivedCohomologyOverField_naturality`). The module docstring also lists a correspondence between maps Hⁿ(X, ℱ[0]) → k and k-linear functionals on Hⁿ(X, ℱ); it is not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 6.2.1 | `cohomologyOverFieldFunctorIsoDerivedCohomology` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/CohomologyHypercohomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 8 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Duality.derivedCohomologyOverFieldDualAddEquiv`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
