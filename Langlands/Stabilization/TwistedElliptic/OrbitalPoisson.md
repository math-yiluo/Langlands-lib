# Poisson summation within a stable class

The last displayed identity in the proof of Labesse (2004), Theorem
V.2.1, p. 525, applies Labesse (2001), Theorem 3.9, pp. 428–429.
`OrbitalPoissonStatement` gives the specialization including the
character, with the rational sign still in the sum.

Fix a rational elliptic twisted point \(p\). For each class
\(k\in\ker[H^1(F,I_p)\to H^1(F,G)]\) choose a rational elliptic
representative \(r(k)\) with that transporter invariant. The target is
\[
 \sum_k \tau(I_{r(k)})e(I_{r(k)})O_{r(k),\omega}(f^0)
 =
 \frac{\tau(G)}{d(I_p,G)}
 \sum_{\kappa\in\mathfrak K(I_p,G;F),\ [\kappa]=\omega}
 O_p^\kappa(f^0).
\]
Here \(t=\tau(G)\) is specified by the covolume of the ambient
Tamagawa measure. `R.d` is the degree-one cokernel order.
The orbital integrals use the respective quotient and homogeneous
measures. The statement requires summability on the character side
and a `HasSum` on the rational side. In particular an empty character
fibre gives a zero sum on the rational side.

## Reindexing the characters

`Matching` tests the bracket on adelic points. `Detects`, also part
of the statement, asks that a global character testing trivially there
annihilate the full image of ambient abelianized cohomology. The converse
follows from the definition of the annihilator.

`twist_matches` proves that multiplication by an annihilator character
preserves a match. `div_matches` proves that the quotient of two matches
has trivial restriction. Given `Detects` and one match, `matchEquiv`
combines these facts into an equivalence with `R.K₁` by multiplication
and division. `fourierSum_eq` reindexes the sum along this equivalence.
This identifies the index set used for Fourier inversion on the compact
group \(\mathfrak E(I_p,G;\mathbb A_F/F)\) when a match exists.

`signedTerm_eq` specializes `OrbitalSign.value_eq` to a rational
representative. Under uniqueness and rational reciprocity its sign
factor drops out, leaving exactly the summand in the regrouped
rational expansion.
