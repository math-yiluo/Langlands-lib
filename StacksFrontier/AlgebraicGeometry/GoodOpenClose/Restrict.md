# Invertible sheaves from a trivializing cover of an open

Module `StacksFrontier.AlgebraicGeometry.GoodOpenClose.Restrict`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let U be an open subscheme of X and M a sheaf of 𝒪_X-modules. Sectionwise trivializations of M over ambient opens covering U give invertibility of the pullback of M to U.

- `trivRestrictEquiv` transports the linear equivalence on sections over an image open to one on the corresponding open of U. `trivRestrict` packages these equivalences over the preimage of an ambient trivializing open, with naturality under restriction.
- `isInvertible_of_iso` transports invertibility along an isomorphism of sheaves of modules on a ringed site. It assumes weak sheafification for abelian groups and the `WEqualsLocallyBijective` condition.
- `isInvertible_restrictFunctor_of_trivialization` proves invertibility of the restriction given a covering family of opens of U and sectionwise trivializations there.
- `isInvertible_pullback_of_trivializing_cover` takes a cover by opens Yᵢ of U, opens Vᵢ of X carrying trivializations of M, and inclusions of Yᵢ in the preimages of Vᵢ. It gives invertibility of the pullback along U ⟶ X.

Transport of each trivialization uses the section and scalar identifications for an open inclusion. The restriction theorem applies `Stacks.SheafDescent.isInvertible_of_trivialization`. The final step uses `Scheme.Modules.restrictFunctorIsoPullback` and invariance under isomorphism, proved via the equivalence of tensoring by an invertible module.

The cover index is in the scheme universe. In `isInvertible_of_iso` the objects and morphisms of the site, the rings and the modules all lie in one universe. A `Stacks.SheafDescent.Trivialization` supplies compatible linear equivalences with the structure sheaf on all subopens of the trivializing open.

The file cites Stacks Project Tag 0B8M and Tag 01CS.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GoodOpenClose/Restrict.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
