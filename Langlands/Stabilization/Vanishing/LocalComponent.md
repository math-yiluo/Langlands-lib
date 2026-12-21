# Restriction of a local component character

In James Arthur, *A stable trace formula I. General expansions*, §9, p. 118, the local character for $L_i$ has domain $\pi_0(Z(\widehat L_{i,\mathrm{sc}})^{\Gamma_i})$. It is evaluated on points fixed under the global Galois action. The proof of Lemma 9.3, pp. 126–127, uses that the resulting character kills the identity component of the globally fixed centre. `LocalComponentStatement` formulates this step for complex dual tori in common coordinates. It applies to any character on the indicated local component group.

Let $H$ be a based datum, $s$ an action of $\Gamma$ by based automorphisms, $\delta\colon\Delta\to\Gamma$ a group homomorphism, and $i$ a `DualTorusPlacement` into the dual torus for $D$. In the application $\delta$ restricts local Galois automorphisms to a global algebraic closure. No injectivity of $\delta$ is used. The placement is specified by a surjection of character lattices, so it embeds the complex dual torus. The group `i.fixedCenter s` is the image of the pinned fixed centre, defined by the coroot equations and the $s$-fixed point condition.

* `unplace` inverts the embedding on this subgroup.
* `localPoint` views the resulting point as fixed for $s\circ\delta$.
* `restrictLocalCharacter` composes `localPoint`, the local component projection `pinnedComponent`, and the given multiplicative character into $\mathbb C^\times$.

The statement says that placing the localized point in the ambient torus recovers the initial point. On the identity component `dualNeutral` the local component class is the identity, so every restricted character has value one there. Both component constructions use the topology of evaluation in complex torus coordinates. No global product relation or Levi correspondence is assumed in this assertion.
