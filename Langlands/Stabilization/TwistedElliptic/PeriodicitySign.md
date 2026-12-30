# Invariance of the sign of a translated endpoint

This is the normal-embedding calculation of `AdelicEndpointLocalProof`
applied to every finite place of a translation trivial at infinity. We use
the sign predicates in `OrbitalSign`, retaining their existence conditions.

Given a normal closed embedding \(j:G\to B\) intertwining \(\theta\) and
\(\varphi\), assume \(j(d)=x^{-1}j(p)\varphi(x)\) over a field of
characteristic zero. Conjugation by \(x\) restricts to an automorphism of
\(G\) intertwining the twisted adjoints at \(d\) and \(p\). This identifies
their fixed subgroups and hence the neutral components. After extension to
the algebraic closure, the inverse automorphism carries a Borel pair
preserved at \(p\) to one preserved at \(d\). Thus a finite sign witness at
\(p\) gives quasi-semisimplicity at \(d\). Neutral reductivity and
`exists_hasFiniteSign` supply a witness there. The neutral-component
isomorphism and `HasFiniteSign.eq_of_iso` show that the signs agree.

Projection to each completion respects the conjugacy equation. At infinity
the two endpoints have the same component by `Periodicity.infinite_eq`.
These facts transport every witness for `HasSign`, keeping the same
functions of places and the same product. Applying the argument to the
inverse translating element gives equality of the predicates. Unfolding
`OrbitalSign.value` now also handles the case of no witnesses.
