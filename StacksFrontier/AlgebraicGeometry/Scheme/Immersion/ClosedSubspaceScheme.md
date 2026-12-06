# Scheme structures on closed subspaces

Module `StacksFrontier.AlgebraicGeometry.Scheme.Immersion.ClosedSubspaceScheme`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A closed immersion of locally ringed spaces into a scheme has a source that is itself a scheme. Over each affine open of the target, its inverse image is the spectrum of a quotient.

For a closed immersion `i : Z ⟶ X.toLocallyRingedSpace` and an affine open `U` of `X`, `exists_ideal_iso_quotient_of_isAffineOpen` gives an ideal of `Γ(X, U)` and an isomorphism from the pullback of `Z` to `U` with the spectrum of the quotient. Under the canonical affine identification of `U`, the pullback projection corresponds to the spectrum of the quotient map. The proof identifies `Z` with the closed subspace cut out by its kernel ideal, pulls that ideal back along the open inclusion and the affine isomorphism, and applies the affine classification of closed immersions. The closed-immersion hypothesis is the class `IsClosedImmersion` on the underlying sheafed-space map `i.toShHom`; its field `kernel_locallyGenerated` supplies the local generators of the kernel ideal that this proof uses.

`exists_scheme_of_isClosedImmersion` uses these spectra as affine neighborhoods of points of `Z`. The bundled `sourceScheme` has underlying locally ringed space equal to `Z`, and `sourceSchemeHom` is the original map viewed as a scheme morphism.

`exists_scheme_of_closedSubspace` specializes the result to a closed subspace cut out by a locally generated ideal. The definitions `closedSubscheme` and `closedSubschemeInclusion` give the scheme with that underlying locally ringed space and its inclusion into X; that this inclusion is a closed immersion of schemes is not proved in the file, although its docstring calls it one. This construction takes an explicit monomorphism of module sheaves `J ⟶ 𝒪_X` and a witness `hJ` that local generator data exist.

## References

Stacks Project, Tag 01IN for the scheme and affine-local quotient results, Tag 01HN for closed subspaces, Tag 01HQ for inverse-image ideals and Tag 01IH for the affine classification.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01IN](https://stacks.math.columbia.edu/tag/01IN) | `exists_ideal_iso_quotient_of_isAffineOpen` | affine_local_quotient |
| [01IN](https://stacks.math.columbia.edu/tag/01IN) | `exists_scheme_of_isClosedImmersion` | source_is_scheme |
| [01IN](https://stacks.math.columbia.edu/tag/01IN) | `exists_scheme_of_closedSubspace` | closed_subspace_is_scheme |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Scheme/Immersion/ClosedSubspaceScheme.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 11 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.ClosedImmersion.closedSubschemeInclusion_isClosedImmersion`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
