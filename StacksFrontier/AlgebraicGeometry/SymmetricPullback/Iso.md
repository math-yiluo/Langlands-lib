# Symmetric powers commute with pullback

Module `StacksFrontier.AlgebraicGeometry.SymmetricPullback.Iso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `f : X ⟶ Y` of ringed spaces and a sheaf `F` of `𝒪_Y`-modules, let `A` and `B` be symmetric algebras of `F` and `f^*F`, specified by their respective degree-one generators and the predicate `IsSymmetricAlgebra`. `Stacks.RingedSpace.pullbackSymmetricPieceIso` gives `f^*A_n ≅ B_n` for every `n ∈ ℤ`. The carrier, ring, and module universes coincide.

The pulled-back graded algebra `f^*A` is itself a symmetric algebra of `f^*F` (`isSymmetricAlgebra_pullbackGradedAlgebra`, from another file). Uniqueness between universal objects gives the degreewise isomorphisms; the resulting maps preserve products of homogeneous local sections (`pullbackSymmetricPieceIso_mul`) and the unit (`pullbackSymmetricPieceIso_one`).

The module docstring also announces that the isomorphism carries the pulled-back degree-one generator to the generator, and a specialization to the constructed symmetric algebras; neither is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01CI](https://stacks.math.columbia.edu/tag/01CI) | `pullbackSymmetricPieceIso` | symmetric algebra |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 1.7.5 | `pullbackSymmetricPieceIso` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SymmetricPullback/Iso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.RingedSpace.pullbackSymmetricPieceIsoOfRingedSpace`, `Stacks.RingedSpace.pullbackSymmetricPieceIso_generator`, `Stacks.RingedSpace.pushforwardGen`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
