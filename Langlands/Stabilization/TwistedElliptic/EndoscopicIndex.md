# Rational components and the endoscopic orbit

Labesse, *Stable twisted trace formula* (2004), Proposition IV.3.5 and Corollary IV.3.6, pp. 519–520, compares the weight of an admissible pair with the weights of its stable conorm classes. The first identity in IV.3.5 is `SpecialData.index_factor` in `SpecialIndex`.

## The geometric assertion

For a geometric point $p$ of the endoscopic group, `Components` selects the cosets of $I_p$ represented by elements $y$ of the full centralizer satisfying $y\sigma(y)^{-1}\in I_p$ for every Galois element. Here $I_p$ is `stableGroup p`. For a rational point in the central form the central twist cancels in conjugation. The number of these cosets is `index`, Labesse's $\widetilde\iota_{H^*}(p)$. `classIndex` evaluates it at a representative of a stable class.

For an admissible triple with conorm $\gamma$, write $W=\operatorname{Aut}(E,\gamma)$, $K$ for its inner subgroup and $J$ for the restriction of the Weyl group of $I_\gamma$ to $W$. `EndoscopicIndexStatement` asserts $J\le K$ and bijections

$$W/J\simeq\operatorname{Fix}_{I_{\delta^*}\backslash G^*_{\delta^*}}(\kappa^*)^{\rm rat},\qquad K/J\simeq (I_\gamma\backslash H^*_\gamma)(F).$$

The first target is `SpecialData.Fix`, the rational cosets that preserve the character. The statement also asks for bijections of component sets under stable conjugacy of rational points and under group isomorphisms defined over $F$. These are the geometric comparisons in the argument of IV.3.5–6, expressed as bijections because only numbers of cosets enter the formula.

## Deductions in Lean

Under this assertion `AdmissibleTriple.index_factor` uses $[W:J]=[W:K][K:J]$ to obtain the second identity in IV.3.5. For any comparison to an equivalent endoscopic pair, `classIndex_eq` transports the index first by the group isomorphism and then by stable conjugacy to the chosen representative. `orbit_finite` transfers finiteness through the orbit bijection of `EndoscopicAutomorphism`.

With the automorphism, transport, Weyl and equivalence statements as well, `reciprocal_index` proves IV.3.6 in the transported orbit. Each term of the sum has the same denominator. For the orbit size $m$, `stable_class_count` gives $\lambda(E)=m\lambda(E,\gamma)$. Positivity of $\lambda(E)$ permits cancellation of $m$ in the complex numbers. Thus the reciprocal pair index equals the sum of reciprocal class indices divided by $\lambda(E)$.
