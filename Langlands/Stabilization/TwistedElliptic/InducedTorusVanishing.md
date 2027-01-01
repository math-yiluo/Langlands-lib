# Vanishing of two first cohomology groups of an induced torus

Let $T$ be an induced torus over a number field $F$ and let $\Gamma$ be
the absolute Galois group. `InducedTorusVanishingStatement` asserts
vanishing of continuous $H^1$ for each of the discrete $\Gamma$-modules

* $T(\overline F)$ with its natural action,
* $C_T=T(\mathbb A_{\overline F})/T(\overline F)$ with the action
  `Adelic.classAction T` from [AdelicCohomology](AdelicCohomology.md).

For either module the assertion is at the level of representatives.
Every locally constant $c$ satisfying $c(\sigma\tau)=c(\sigma)\sigma c(\tau)$
has the form $c(\sigma)=x(\sigma x)^{-1}$ for a single $x$.

The first assertion is Hilbert 90 for induced tori. The second is the
permutation lattice case of the finite level Tate–Nakayama bound in
[`Adelic.ClassBounds.models`](AmbientClassFiniteProof.md). The pair of
assertions isolates the two obstructions to correcting lifts in central
extensions by induced tori, first modulo diagonal points and then on
the diagonal itself.
