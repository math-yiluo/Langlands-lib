# Affine quotient models for restricted closed immersions

Module `StacksFrontier.AlgebraicGeometry.ConormalAlgebra.AffineIdentification`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `i : Z ⟶ X` and an affine open `U` of `X`, suppose the restriction over `U` is a closed immersion. The theorem `exists_affineModel_of_isClosedImmersion_restrict` presents `Z ×_X U` over `U` as the spectrum of a quotient of `Γ(X,U)`. It applies the affine classification of closed immersions to the restriction and transports the identification from the inverse-image open to the fibre product. `exists_affineModel_of_resLE` gives the same statement for the alternative restriction map.

Given such a model, `morphismRestrict_isoSpec_hom_eq` describes the scheme map on the inverse-image open. `exists_iso_appLE_quotientMk` then identifies `Γ(X,U) → Γ(Z,i⁻¹(U))` with the quotient homomorphism followed by an isomorphism. The proof takes global sections of the scheme comparison and uses naturality of the identification of sections of an affine spectrum with its ring. In particular the section map is surjective by `surjective_appLE_of_affineModel`, through `surjective_of_commSq`, which transports surjectivity across a commuting square of rings with invertible vertical sides. The file establishes the affine model and section map, not an identification of conormal and cotangent modules: the ideal-sheaf definitions, the coborder statements, the kernel of the section map and the computation of Tag 01R3 (2) that the module docstring announces are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ConormalAlgebra/AffineIdentification.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 6 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
