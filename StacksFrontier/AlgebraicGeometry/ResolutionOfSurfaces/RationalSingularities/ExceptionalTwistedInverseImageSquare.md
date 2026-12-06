# Twisted inverse image around the exceptional square

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.ExceptionalTwistedInverseImageSquare`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.Duality.twistedInverseImageSquareIso`: for a commutative square `g ≫ j = i ≫ f` of quasi-compact quasi-separated morphisms of schemes `i : E ⟶ X`, `f : X ⟶ B`, `g : E ⟶ Z`, `j : Z ⟶ B`, with `X`, `Z` and `B` quasi-compact, the composites of twisted inverse images along the two paths are isomorphic, `f^× ⋙ i^× ≅ j^× ⋙ g^×`. Both are right adjoints of the derived pushforward along the common composite, so the proof compares the two adjunctions and takes the canonical isomorphism of right adjoints. It does not require a Cartesian square or invoke a base-change theorem for twisted inverse image.

`twistedInverseImageExceptionalSquareIso` is the case of the square formed by the exceptional immersion, the blowup morphism, the closed point and the exceptional curve over the residue field in a rational singularity situation; `exceptionalSquare_comm` is the commutativity of that square and `compactSpace_blowUpScheme` the quasi-compactness of the blowup.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/ExceptionalTwistedInverseImageSquare.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
