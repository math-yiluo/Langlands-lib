# Differential graded algebra and module data, and property (P)

Module `StacksFrontier.Algebra.DifferentialGraded.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.DifferentialGraded.DGAlgebra` records an integer-graded algebra over a commutative ring with a linear differential. `Stacks.DifferentialGraded.DGModule` records a right module via the opposite algebra, a compatible base-ring action, a grading by additive subgroups and a base-linear differential. The separate lawfulness predicates `DGAlgebra.IsLawful` and `DGModule.IsLawful` require degree +1, square zero and the signed Leibniz rule on homogeneous elements; module lawfulness also requires an internal direct sum grading compatible with the action.

## Main definitions

- `GradedHom` preserves the right action and grading. `Hom` also commutes with the differentials; identities, composition and the isomorphisms `Iso` (with an inverse linear map) use the underlying linear maps.
- A `DGSubmodule` is a differential-stable right submodule; `DGSubmodule.toDGModule` gives it the inherited differential and the grading by intersections, and `DGSubmodule.incl` is its inclusion as a homomorphism. Its separate lawfulness condition requires that this grading be internal. `directSum` uses coordinatewise grading and differential; `shift` regrades the same module by n ↦ n+k and multiplies the differential by (−1)ᵏ. `free` is the algebra as a right module over itself, and `shiftFree A k` is its shift A[k].
- `IsAdmissibleMono`, `IsAdmissibleEpi` and `AdmissibleSES` use splittings that respect the grading and right action but need not commute with the differentials.
- `PropertyPFiltration` records an exhaustive increasing sequence of lawful differential graded submodules, with admissible inclusions and all successive quotients, including the bottom stage, isomorphic to sums of shifts of the regular module. The quotient maps are surjective with the specified kernels. Carriers and the indices of the shifts may live in independent universes.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 100 declarations of the source file 98 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.DifferentialGraded.DGModule.dAddHom`, `Stacks.DifferentialGraded.DGModule.dAddHom_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
