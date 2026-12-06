# Symmetric powers under pullback of scheme modules

Module `StacksFrontier.AlgebraicGeometry.SymmetricPullback.Scheme`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme morphism `g : X → Y` and an `𝒪_Y`-module F, `Stacks.SymmetricAlgebra.pullbackSheafifiedPieceIso` gives `g^*Sym^nF ≃ Sym^n(g^*F)` for the pieces of the sheafified symmetric algebras, indexed by `n ∈ ℤ`. Given `E′ ≃ g^*E`, `pullbackSheafifiedPieceIsoOfIso` instead compares the pullback of the pieces of `Sym E` with those of `Sym E′`.

Both are the ringed-space comparison `Stacks.RingedSpace.pullbackSymmetricPieceIso` of another file (Tag 01CI), applied to the universal property of the sheafified symmetric algebra; in the second case that universal property is first transported along the given isomorphism. For quasi-coherent `E, E′`, `Stacks.RelativeProj.symmetricSituationPullbackPieceIso` specializes this to the graded algebras used in the projective-bundle data. This is a comparison of graded pieces, not a Cartesian-square theorem for the relative Proj. The module docstring also announces compatibility of these isomorphisms with the generator, multiplication and unit, which are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 4.1.3 | `symmetricSituationPullbackPieceIso` | (E) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SymmetricPullback/Scheme.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 3 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.SymmetricAlgebra.pullbackSheafifiedPieceIsoOfIso_generator`, `Stacks.SymmetricAlgebra.pullbackSheafifiedPieceIso_generator`, `Stacks.SymmetricAlgebra.pullbackSheafifiedPieceIso_mul`, `Stacks.SymmetricAlgebra.pullbackSheafifiedPieceIso_one`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
