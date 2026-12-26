# Restriction of rational characters through twist coinvariants

For the map of rational character groups in Kottwitz–Shelstad (1999),
§6.4, p. 99, following (6.4.13), consider restriction from $G$ to the
[stable centralizer](StableCentralizer.md) $I$ of $p\theta$. We use
the scheme-theoretic $I$ of Labesse (2004), II.1.4, including its central
factor. The lemma here concerns the restriction homomorphism itself.
Identification of its cokernel with the image of a cohomological boundary
map is a separate step.

`characterTwist` is pullback by $\theta$ on $X_F^*(G)$, with inverse
pullback by $\theta^{-1}$. `Centralizer.stableι_adjoint` proves that
$\operatorname{Int}(p)\circ\theta$ fixes the inclusion of $I$ by applying
`stable_le_full` on every test scheme. Inner conjugation acts trivially
on a rational character by `DominantMultiple.innerIso_hom_comp_character`.
Thus the restrictions of $\theta^*\chi$ and $\chi$ agree.

`Centralizer.restriction` descends this map to
$X_F^*(G)_{\theta^*}\to X_F^*(I)$ using `twistPowers_ker`, which identifies
the coinvariant relations with the image of $\theta^*-1$.
`restriction_mk` computes the map on representatives. Surjectivity of
the coinvariant projection gives `restriction_range`, so the original
and descended maps have the same cokernel. Both character groups retain
all torsion. The proof of the factorization needs only the inclusion in
the fixed group and works for every rational $p$ in characteristic zero.
