# Changing the representatives of twisted classes

## Overview

The geometric side of the simple twisted trace formula is a sum over `Γ`-twisted conjugacy classes. Each class contributes the volume of its principal quotient times a twisted orbital integral. The Library computes the classes from a chosen representative of each class (`ContributingTwistedClasses`, `SimpleTraceGeometricExpansion`). In a comparison of trace formulas one often wants representatives with an extra property, for example a representative whose twisted norm already lies in a given subgroup. This module shows that the choice does not matter. Any other choice of one representative in each class is again a family of contributing twisted classes, and the geometric expansion holds for the new representatives with the same value.

## Setting

`G` is a group, `Γ` a subgroup, `θ : G →* G` an endomorphism and `f : G → ℂ`. `IsTwistedConjugate Γ θ γ γ'` (from `TwistedOrbital`) means `h⁻¹ γ θ(h) = γ'` for some `h ∈ Γ`. `ContributingTwistedClasses Γ θ f` (from `CompactTwistedTraceGeometry`) is a finite family of points of `Γ`. The points lie in pairwise distinct `Γ`-twisted classes, some twisted conjugate `twistedConj θ x (r j)` of each point is not a zero of `f`, and every point of `Γ` with this property is `Γ`-twisted conjugate to one of them.

For the expansion, `G` is moreover a topological group with its Borel σ-algebra, and `μG` is a left-invariant measure on `G`. `SimpleTraceGeometricExpansion Γ θ μG f t r` (from `SingleOrbitSimpleTrace`) says the following for every choice of right-invariant measures `μC j` on the twisted centralizers `C j` of the points `r j` that are finite on compacts and positive on open sets, together with compatible quotient measures `νC j` on `C j \ G` and `νD j` on `(Γ ∩ C j) \ C j`. Each volume `νD j (univ)` is finite, each twisted orbit function of `f` is `νC j`-integrable, and `t = ∑ j, vol((Γ ∩ C j) \ C j) · O_{r j}(f)`.

## Results

- `exists_twistedConj_ne_zero_of_isTwistedConjugate`: if some twisted conjugate of `γ` is not a zero of `f` and `γ'` is `Γ`-twisted conjugate to `γ`, then some twisted conjugate of `γ'` is not a zero of `f`.
- `ContributingTwistedClasses.reselect r r' h` (definition): for a family `r` of contributing twisted classes and points `r' j` of `Γ` with `r' j` a `Γ`-twisted conjugate of `r.representative j` for every `j`, the family with the same number of classes and representatives `r' j`. `reselect_count` and `reselect_representative` record its count and representatives.
- `SimpleTraceGeometricExpansion.of_isTwistedConjugate`: if `SimpleTraceGeometricExpansion Γ θ μG f t r` holds and `r' j` is a `Γ`-twisted conjugate of `r j` for every `j`, then `SimpleTraceGeometricExpansion Γ θ μG f t r'` holds.
- `SimpleTraceGeometricExpansion.reselect`: the same statement for the representatives of `ContributingTwistedClasses.reselect`.

## Proofs

`exists_twistedConj_ne_zero_of_isTwistedConjugate`: if `twistedConj θ g γ = γ'` and `f (twistedConj θ x γ) ≠ 0`, then `twistedConj θ (g⁻¹ x) γ' = twistedConj θ x γ` by `twistedConj_mul`.

`ContributingTwistedClasses.reselect`: the new points are pairwise in distinct classes because twisted conjugacy is symmetric and transitive. Each new point contributes by the previous lemma. Every contributing point is conjugate to some `r j`, hence to `r' j`.

`SimpleTraceGeometricExpansion.of_isTwistedConjugate`: take admissible measure data at the points `r' j`. The Library theorem `exists_isCompatible_of_isTwistedConjugate` (from `TwistedOrbitalTermInvariance`), applied to the conjugacy from `r' j` back to `r j`, gives admissible measure data at `r j` with the same principal volume. It also gives the same integrability of the twisted orbit function and the same twisted orbital integral of `f`. The quotient σ-algebras at the points `r j` are taken to be the Borel ones. The expansion for `r` with these data then gives the finiteness of the volumes, the integrability and the value `t` for `r'` term by term. `SimpleTraceGeometricExpansion.reselect` is the special case `r := r.representative`, since the representatives of the reselected family are `r'` by definition.

## Origin

Internal to the Library. That the geometric side of the trace formula does not depend on the choice of class representatives is standard (the orbital integral and the volume of the principal quotient are class invariants, as used throughout Clozel (1991, §4)). The statements here are derived for the Library's formulation of the simple twisted trace formula from `exists_isCompatible_of_isTwistedConjugate`.
