# Signed orbital Poisson summation from localization and disintegration

`orbitalPoissonReduction` proves `OrbitalPoissonReductionStatement`.
It implements the summation step of Labesse (2001), §3.3, Theorem 3.9,
in the notation of Labesse (2004), V.2, pp. 524–525. Its hypotheses are
the statements listed in `PoissonInputs`. They include the approximation,
arithmetic, character, sign, measure and regularity results used below.
The conclusion is `OrbitalPoissonStatement` for the given resolution,
coset measure, elliptic measures, representatives and test.

## Detection

For an ambient class $x$, `Kappa.detects_of_approximation` uses an
adelic point realizing $x/c$ for a diagonal correction $c$. The defining
projections of $c$ show that its image under `ambientToClasses` is one.
A character matching the trivial character on actual points therefore
annihilates the image of every $x$. This gives detection without requiring
the real abelianization map to be onto.

## A nonempty matching fibre

Fix a match $\kappa$. Let $\phi$ denote its signed integrand with the
averaged test $f^0$. Write $D(e)$ for the density obtained by summing
the orbit integrals of $\phi$ at obstruction $e\in E$, and $m$ for the
compatible Haar measure on $E$.

Detection and the character description of $E$ identify the matching
fibre with $\widehat E$ by translation of $\kappa$. `twist_integrand`
shows that the translated character inserts the value of $\chi\in
\widehat E$ on the obstruction. By weighted disintegration its integral is
$$
  \int_E \chi(e)D(e)\,dm(e).
$$
The density is continuous and has an open subgroup of periods.
`character_sum` applies `period_inversion` and reindexes the resulting
`HasSum` to obtain the full Fourier sum $m(E)D(1)$ and its summability.

On the rational side `trivial_at` applies the translation law for
the pairing to each stabilizer, where multiplication by $\omega(g)$
fixes the pairing. On the orbit of a localized representative $l(k)$,
the initial pairing is one because its projected class is trivial.
The pairing at a translate by $g$ is therefore $\omega(g)$.
`integrand_at` combines this with sign invariance and uniqueness of
the endpoint. Pulling the orbit measure back to the rational quotient
in `piece_at` identifies the piece $J_k$ of $D(1)$ with the ordinary
orbital integral times the sign at $r(k)$.

Localization is onto the neutral orbits with finite nonempty fibres.
The one through $k$ has size $b_k=b(r(k))$. The volume formula reads
$m(E)t=\tau(r(k))b_k d$, and the index statement gives $d\ne 0$.
For the signed rational summand $A_k=\tau(r(k))J_k$ this yields
$$
 b_k A_k = (t/d)\,m(E)J_k.
$$
The pieces of $D(1)$ are finitely supported by disintegration.
`sum_over_fibres` pulls this support back through the finite fibres
and sums the displayed equality after division by the fibre size.
`rational_sum` thus gives `HasSum` with value $(t/d)m(E)D(1)$,
which is the required multiple of the Fourier sum.

## An empty matching fibre

The Fourier family is summable with sum zero. On the rational side
`Kappa.Poisson.empty_fibre` uses the kernel criterion, compact incidence
and the transport of ordinary orbital integrals to prove summability
and cancellation on each localization fibre. `PoissonCancellation`
gives this argument in detail. This case needs no choice of a matching
character and retains the same normalization.
