# Lifting a finite stalk basis to local sections

Module `StacksFrontier.AlgebraicGeometry.FreeStalkBasis.LocalRank`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.SheafOfModules.exists_sections_germ_basis_of_nonempty_stalkBasis`: on a ringed space X, if the stalk ℰ_x of a sheaf of modules has an 𝒪_{X,x}-basis indexed by Fin n, there are an open W ∋ x and sections a : Fin n → ℰ(W) such that c ↦ ∑_j c_j • germ_x(a_j) is a bijection (Fin n → 𝒪_{X,x}) → ℰ_x. Each basis vector is a germ of a section on some neighbourhood; restrict all of them to a common smaller neighbourhood.

`nonempty_stalkBasis_of_isFiniteLocallyFreeOfRank`: on a scheme, the stalk at x of a finite locally free module of rank n has a basis indexed by Fin n. The stalk is finite and free over the local ring 𝒪_{X,x}, and its rank is the fibre rank, which is n.

`exists_germ_basis_of_isFiniteLocallyFreeOfRank` combines the two. The bijectivity concerns the stalk at x only; nothing is said about nearby points. The rank-one forms announced in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FreeStalkBasis/LocalRank.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_germ_basis_of_isFiniteLocallyFreeOfRank_one`, `AlgebraicGeometry.exists_germ_basis_unit`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
