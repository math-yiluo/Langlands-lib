# From open orbits to special orbital convergence

`specialOrbitalReduction` proves `SpecialOrbitalReductionStatement`.
Its conclusion is `SpecialOrbitalStatement` under the descent and measure
statements and the seven hypotheses in `SpecialOrbitalReduction`. The proof
does not require a rational prenorm or strong regularity.

## Properness

Fix a Tamagawa volume `dx` and choose the inner form `Y` witnessing its
measure condition. Descent identifies the open embeddings in that condition
with the maps `Y.orbitSpace` from the stabilizer quotients. Their ranges
cover the special space. The measure statement also supplies `dx.Regular`.

On each quotient the endpoint map factors through its closed image.
The factorization is proper by `SpecialOrbitMapStatement`, and the inclusion
of the image is a closed embedding, hence proper. Continuity on these open
charts gives continuity on the whole space. For a compact set \(K\) in the
adelic group, `SpecialOrbitFinitenessStatement` gives a finite set \(T\) of
charts covering the preimage. Writing \(p\) for the endpoint and \(j_x\) for
the charts gives

\[
 p^{-1}(K) = \bigcup_{x\in T} j_x\big((p\circ j_x)^{-1}(K)\big).
\]

Each term is compact. The compact preimage criterion on the adelic group
now proves properness of \(p\). `SpecialEndpointLogStatement` puts all
endpoint logarithms in one translate of the range of `splitDifference`.
This is precisely the extra input to `Kappa.proper_centre_mul`, which uses
split regularity to deduce properness of \((z,a)\mapsto z\,p(a)\).

## Weights

At each endpoint choose witnesses of the finite and real sign predicates
using `SpecialLocalSignStatement`. By uniqueness, every finite place where
the chosen sign differs from one belongs to the exceptional set of
`SpecialSignSupportStatement`. This proves finite support and supplies the
two families in `OrbitalSign.HasSign`. Any other witnesses agree pointwise
with the chosen families, so their products agree too.

`SpecialOrbitSignStatement` transports both families unchanged between
any two points of a chart. Product uniqueness gives equality of the sign
values there, and openness gives local constancy. For each character, the
continuity in `SpecialOrbitCharacterStatement` descends through the quotient
map `Y.orbitMap`. The open cover then gives continuity of the pairing.
Together these facts make the complex weight continuous.

## Integrands

For a test function \(f\), `Kappa.comp_of_isProperMap` gives continuity
and compact support of \(f\circ p\). For each permitted Haar measure on
the fixed positive centre, `Kappa.fixedAverage_comp` gives the same two
properties for the pullback of `fixedAverage dz f` using properness of
the two-variable map. Multiplying either pullback by the continuous weight
preserves both properties. Since `dx.Regular` gives a Borel measure finite
on compact sets, the two weighted integrands are integrable.
