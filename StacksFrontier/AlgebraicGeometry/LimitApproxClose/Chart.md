# Localizing a subalgebra on a standard open

Module `StacksFrontier.AlgebraicGeometry.LimitApproxClose.Chart`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a ℤ-subalgebra of a commutative ring R and r an element of R. `HasAwayNumerators A r` asks for a finite set of elements generating the localization R_r as a ℤ-algebra, each of which, multiplied by a power of r, becomes the image of an element of A. By `HasAwayNumerators.mono` the condition survives enlarging A. When r lies in A, `HasAwayNumerators.surjective_awayMap` shows that the map A_r ⟶ R_r of localizations is surjective, since each generator is a numerator from A divided by a power of r, and `HasAwayNumerators.bijective_awayMap` adds injectivity, which holds because A ⟶ R is injective.

For an arbitrary ring map φ : B' →+* R' and q in B', `basicOpen_ι_comp_SpecMap_eq` takes a ℤ-algebra isomorphism e between B'_q and R'_{φ q} compatible with the localization maps and factors the composite D(φ q) ⟶ Spec R' ⟶ Spec B' as the isomorphism D(φ q) ≅ Spec R'_{φ q} of `basicOpenIsoSpecAway`, then Spec of e, then Spec of the localization map of B'. When the map B'_q ⟶ R'_{φ q} is bijective, `awayAlgEquivOfBijective` is the resulting isomorphism and `awayAlgEquivOfBijective_algebraMap` its compatibility with the localization maps. Under that bijectivity, `isOpenImmersion_basicOpen_ι_comp_SpecMap` shows that the composite is an open immersion and `opensRange_basicOpen_ι_comp_SpecMap` that its image is the standard open D(q) of Spec B'.

`HasAwayNumerators.isOpenImmersion_basicOpen_ι_comp_SpecMap_val` and `HasAwayNumerators.opensRange_basicOpen_ι_comp_SpecMap_val` specialize these to the inclusion of A in R: if r lies in A and `HasAwayNumerators A r` holds, then D(r) ⊆ Spec R maps into Spec A by an open immersion with image the standard open D(r) of Spec A. This image computation is what the one-affine-open step of Tag 07RN needs for the finite-type open models of Tag 01Z7. Without the chart condition it can fail: for ℤ[x] ⊆ ℤ[x, 1/x] and r = 1, the image of Spec ℤ[x, 1/x] in Spec ℤ[x] is D(x), not all of Spec ℤ[x].

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxClose/Chart.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
