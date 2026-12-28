# The weighted split torus sum at a fixed radius

This module combines the outside coefficients of Arthur, *A stable trace
formula I*, §3, (3.7)–(3.10) and Lemma 3.2, with the discrete coefficient
and an ordinary ambient Hecke test on the split diagonal Levi of
$\mathrm{SL}_2$. The measure on $X_L=\mathfrak a\cap L^\perp$ may be any
additive Haar measure. Assume `HasCocharacterBasis` for the Cartan frame of
the discrete component $D$ and maximal compactness of its infinite compact.

For the supported classes at radius $t$, `radiusPairing` computes

$$
\sum_{π\in D.\mathrm{support}(t)} a_{\mathrm{disc}}(π)
\int_{X_L} r(π,x)\,\widehat f(ψ_π,x)\,dν(x).
$$

Here $ψ_π$ is `orbitCharacter`, the transform is `testTransform`, and the
Lean integrand includes the constant discrete coefficient. `radiusWeight`
uses `outsideAt` at the exceptional set $V$. `changeWeight` uses one
`changeTerm` for $V\subseteq T$, including its splitting measure factor.
Both use the zero extension at ramified orbits from `OutsideSplitTest`.

The split torus has no proper rational parabolic. Thus
`DiscreteComponent.finiteProfiles_of_noProperParabolic` applies, and its
main term gives `main_profiles`. By `finite_visibleOrbits` the sum reduces
to a finite set independent of the weight (`radiusPairing_finite`). For
each of the two weights, `radiusWeight_absolute` and `changeWeight_absolute`
prove summability of the integrals of the norm, integrability of the sum,
and agreement of the integral of the sum with `radiusPairing`. They use
`integrable_outsideAt` and `integrable_changeTerm` respectively, with the
smoothness and compact support of the ambient test supplied by
`TestCompacts.isTest`.

Finally `radiusPairing_split` multiplies `testIntegral_split` by each
discrete coefficient and interchanges the finite visible sum with the two
finite Levi sums. This gives the change of places for the weighted integral
at fixed $t$. It does not sum over radii or identify a test on the Levi with
a local weighted character of the ambient semisimple group.
