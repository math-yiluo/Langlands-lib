# Gorenstein blowup sequences from dualizing complexes

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.GorensteinBlowupSequence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a Noetherian normal Nagata local domain of dimension two defining a rational singularity and admitting a dualizing complex. `exists_singularPointBlowupChain_isGorenstein_of_isDualizingComplex` assumes that, for every rational singularity situation `S` and every dualizing module `ω` of its ring, the relative dualizing complex of `ω` on the blowup of `S` in its maximal ideal is a dualizing complex. It then gives a finite sequence of blowups at singular closed points with normal stages, `Y ⟶ Spec A`, whose endpoint `Y` is Gorenstein ([Stacks, Tag 0BBV]).

Two auxiliary results are used:

- `Dualizing.exists_isDualizingRingModule_of_isMaximalCohenMacaulay`: a Noetherian local ring that is maximal Cohen–Macaulay over itself and has a dualizing complex has a dualizing module ([Stacks, Tag 0AWS]); the dualizing complex has cohomology in a single degree.
- `AlgebraicGeometry.stalkAlgebraOfSpec_injective`: for a domain `A`, an integral scheme `X` and a dominant quasi-compact `f : X ⟶ Spec A`, the map `A ⟶ 𝒪_{X,x}` is injective.

The proof obtains a dualizing module over `A` by Cohen–Macaulayness and represents it by a nonzero ideal `J`. It chooses a chain along which `J` becomes principal at the singular points, shows the chain is a modification, and uses at each point the quotient of the stalk's tensor product with the dualizing module to prove the endpoint Gorenstein.

The module docstring also announces that the structure sheaf of a Gorenstein scheme is a dualizing complex and that the endpoint has an invertible dualizing module; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/GorensteinBlowupSequence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 4 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_isDualizingModule_isInvertible_of_isGorenstein`, `AlgebraicGeometry.exists_singularPointBlowupChain_isDualizingModule_isInvertible_of_isDualizingComplex`, `Stacks.Duality.isDualizingComplex_unit_of_forall_affine`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
