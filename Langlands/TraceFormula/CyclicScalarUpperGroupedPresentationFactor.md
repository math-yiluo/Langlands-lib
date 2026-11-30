# The grouped trace factor of a fixed Weil summand at an arbitrary finite place

Let `L/K` be a finite extension of number fields in one universe with a `K`-automorphism
`σ`, `W` the Weil restriction of `GL_{r+1}` from `L` to `K`, `D` fixed scalar cuspidal
spectra (`CyclicScalarCuspidalSpectra K L r σ`) and
`C : CyclicScalarFactoredSpectra K L r σ mF mL D` factored spectra on them (module
`CyclicScalarFactoredSpectra`), for prescribed measures `mF a`, `mL w` on `GL_{r+1}` of the
infinite completions of `K` and `L`. The adelic quotient of `L` is assumed compact (an
instance hypothesis). The finite measure of `C` at a finite place `v` of `K` is
`weilSpectralFiniteHaar K L (r+1) v`, the pullback to the scheme local points `W(K_v)` of
the normalized measure `finiteWeilProductHaar K L (r+1) v` on `GL_{r+1}(K_v ⊗_K L)`.

## Statement

`CyclicScalarUpperGroupedPresentationFactorStatement` concerns a twist-fixed upper summand
`Q` of `D` (a member of `D.twisted` fixed by `D.perm`), a cuspidal operator realization `R`
over `L` with a spectral presentation `P`, a linear map `Φ` from the space of `R` to the
full cuspidal space of `W`, and a finite place `v` of `K`. No condition is put on the
number of places of `L` above `v`. Write `τ_v` for the tensor product, over the places `w`
of `L` above `v`, of the presented local components `P.localComponent w`, as a
representation of `GL_{r+1}(K_v ⊗_K L)` through the coordinate maps
`finiteWeilCoefficient K L v w : K_v ⊗_K L → L_w` (the Library's
`tensorPullbackRepresentation`). The premises are:

- `Φ` is the quotient class map: it sends each form of the realization to the class of its
  continuous function on the quotient (`IsWeilFormClass`);
- the range of `Φ` lies in the summand `Q`;
- for every place `w` of `L` above `v`, the presented local component
  `P.localComponent w` is irreducible and admissible.

The conclusion: `τ_v` is admissible and has a `σ`-intertwiner `B` (`SigmaIntertwiner` for
the local Galois action `localGalois K L σ` of `σ` on `K_v ⊗_K L`) such that for every
Schwartz–Bruhat function `φ` on `GL_{r+1}(K_v ⊗_K L)`, the twisted trace of the local
factor `(C.upper Q).ρ v` against the local twist factor `(C.twist Q).A v` on the pullback
`weilSpectralFiniteTest K L r v φ` of `φ` to the scheme local points, for
`weilSpectralFiniteHaar`, equals the twisted trace of `τ_v` against `B` on `φ` for
`finiteWeilProductHaar K L (r+1) v`.

The theorem `cyclicScalarUpperGroupedPresentationFactor` proves the statement.

At a place with a single place of `L` above it the tensor product has one factor, and the
statement `CyclicScalarUpperPresentationFactorStatement` of the module
`CyclicScalarPresentationFactors` gives the same identification for that single component.
The present form applies in particular at a place of `K` that splits completely in `L`,
where the local group of `W` is a product of several copies of `GL_{r+1}(K_v)` and the
local factor of the summand is the tensor product of the components above `v`.

## Proof

`weilLocalTensor_admissible_irreducible` shows that `τ_v` is admissible and irreducible.
The summand `Q` is closed, so it contains the closure of the range of `Φ`. The theorem
`weilCuspidalGroupedFactorEquiv` (module `WeilCuspidalGroupedFactorIdentification`) is
applied to that closure: its isotypy hypothesis, that every smooth irreducible
representation of `W(K_v)` occurring in the closure through a nonzero equivariant map is
equivalent to `(C.upper Q).ρ v`, is the local uniqueness clause recorded in the trace
factors `C.upper Q`, since an occurrence in the closure is an occurrence in `Q`. This
gives an equivalence between `(C.upper Q).ρ v` and the external tensor product of the
components read through `finiteWeilPointCoordinates`, which
`tensorPullbackRepresentation_eq_external` rewrites as `τ_v` pulled back along the local
point comparison `localPointsHomeomorph`. Then `localPointsEquiv_twist` carries the local
twist of `W(K_v)` to the entrywise Galois action, and `localFactorTwistedTraceCoordinates`
conjugates the twist factor `(C.twist Q).A v` to an intertwiner `B` of `τ_v` and
transports the twisted trace, exactly as in the proof for a place with one place above.

## Origin

The statement is internal to the Library's models. It is the identification, at a finite
place, of the local factor of a `σ`-stable cuspidal representation of `GL_{r+1}(𝔸_L)` in
the factorization of the twisted trace over the places of the base field, used in the
comparison of trace formulas of Arthur–Clozel, *Simple Algebras, Base Change, and the
Advanced Theory of the Trace Formula* (1989), Chapter 1, §6.3, proof of Theorem 6.2,
printed pp. 55–57; the completion coordinates at a place of `K` are those of Chapter 1,
§5, printed pp. 48–50. The decomposition of the local factor as a tensor product over the
places above is Flath, *Decomposition of representations into tensor products* (1979),
Theorem 1 and §2, which enters through the Library lemmas named above.
