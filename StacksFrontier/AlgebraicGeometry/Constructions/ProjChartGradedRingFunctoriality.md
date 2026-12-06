# Functoriality of the morphisms from graded sections

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjChartGradedRingFunctoriality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Given an ℕ-graded ring map `ϕ : A → B` and graded sections `ψ` indexed by the homogeneous pieces of B, taking values in powers of an invertible module, `comap` precomposes the data with `ϕ`. Its covering open is contained in that of `ψ` (`coveringOpen_le`), properly in general since `ϕ` need not be surjective. The rings, their piece types and the scheme lie in one universe, as Mathlib's `Proj.map` requires. For a positive-degree homogeneous `f ∈ A`, `lift_comp_awayMap` compares the local ring maps by sending a homogeneous fraction `x/f^n` to the fraction with numerator `ϕ(x)` and denominator `ϕ(f)^n`.

Under the additional ideal containment `B₊ ⊆ ϕ(A₊)B`, the induced morphism `Proj B → Proj A` is defined, and `chartToProj_comp_projMap` gives compatibility on each nonvanishing open. By gluing, `homOfLE_glued_comp_projMap` gives the identity on the smaller covering open. The lemma `homOfLE_glued_comp_projInclusionMap` specializes this to restriction between affine opens `Z ⊆ V` of a base for a graded sheaf algebra, with `projInclusionMap : Proj 𝒜(Z) → Proj 𝒜(V)`. The equality of nonvanishing opens at a single element that the docstring cites is not stated in the file; it holds by definition and is used as such.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjChartGradedRingFunctoriality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 6 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjChartGradedRingFunctoriality.comap_toFun`, `Stacks.AlgebraicGeometry.ProjChartGradedRingFunctoriality.nonvanishingOpenAt_comap`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
