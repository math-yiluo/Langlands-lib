# Reducing geometric irreducibility after shrinking to a domain base

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.ReductionToDomainBase`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

To spread geometric irreducibility from a generic fibre to a nonempty open of an irreducible base, it suffices to handle an integral source over the spectrum of a domain with geometrically reduced generic fibre.

## Main definitions and results

- `GeometricallyIrreducibleAfterShrinkingOverDomain` is the proposition for a quasi-compact morphism locally of finite type from an integral scheme to the spectrum of a domain. It assumes flatness, finite presentation, and a geometrically irreducible and geometrically reduced generic fibre, and asserts geometric irreducibility over a nonempty open of the base.
- `exists_open_geometricallyIrreducible_of_universalHomeomorphismCover` starts with a quasi-compact morphism `f : X ⟶ Y` locally of finite type, `Y` irreducible, with geometrically irreducible generic fibre. It assumes an open map `a : Y′ ⟶ Y` with dense range from an integral affine scheme and a universal homeomorphism `r` from a reduced `X′` to `Y′ ×_Y X`. The composite `X′ ⟶ Y′` must be flat and of finite presentation with geometrically reduced fibres over the generic points of `Y′`. Given the domain-base proposition, it finds a nonempty open on which `f` is geometrically irreducible.
- `geometricallyIrreducibleAfterShrinking_of_overDomain` obtains such a cover, with `X′` the reduction of the pullback, from the theorem on making the generic fibre geometrically reduced, and deduces the general shrinking assertion `GeometricallyIrreducibleAfterShrinking` from the domain case. The helper `geometricallyIrreducible_morphismRestrict_iff_forall` identifies geometric irreducibility of `f ∣_ V` with geometric irreducibility of the fibres of `f` over the points of `V`.

Geometric irreducibility of the generic fibre survives the residue field extension and the universal homeomorphism. Flatness and finite presentation make `X′ ⟶ Y′` open, so its irreducible generic fibre makes the reduced source integral. Presenting `Y′` as the spectrum of its global sections lets the proof apply the domain case, then push the open forward along `a`.

Both reduction theorems take `H`, the domain-base case of the shrinking theorem, as a hypothesis. This file proves Step A of Tag 0559. The cover comes from Tag 0550, the fibre comparisons use Tag 054P and Tag 054M, and source irreducibility uses the generic-point case of Tag 004Z.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/ReductionToDomainBase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
