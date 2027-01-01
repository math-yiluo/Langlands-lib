# Orbit of the character under geometric self-transports

Let $A$ be elliptic endoscopy with pre-index $I$. The group $G$ defined by `A.preAut` consists of all actions $w$ on the points of the quotient torus satisfying `I.Related I w`. This condition includes the ambient transporter, root pairs and Galois discrepancy of Labesse (2004), IV.3, pp. 517–518. The subgroup $H=A.\mathrm{Aut}$ also preserves the character $\kappa$ of the degree-zero class group. The orbit computation here is derived from those definitions without hypotheses on a matrix realization.

`endoscopicTransport` supplies existence, inversion and composition of canonical class-group transports for related actions. These properties give the subgroup laws of $G$. Finiteness follows from inclusion in the ambient Weyl group. Write $d_w$ for the canonical transport `A.preAction w` and $\rho(d_w)$ for the character ratio on the torus resolution defined in `AbsoluteClass`.

## Stabilizer

For class-group isomorphisms $d,e$, `ratio_eq_iff` proves
$$
 \rho(d)=\rho(e)\quad\Longleftrightarrow\quad
 \kappa(d^{-1}e z)=\kappa(z)\quad\text{for all }z.
$$
The common denominator cancels. The map from the resolution onto the pre-index class group is surjective by `toPre_surjective` with `adelicCoefficient` and `preCharacter`, so the remaining equality can be evaluated at every $e z$. In reverse, substitute $z=e^{-1}(\mathrm{toPre}(t))$ for each class $t$ of the resolution.

Composition gives $d_w^{-1}d_v$ as a canonical transport for $w^{-1}v$. Uniqueness of this transport and `mem_aut` therefore identify equality of the ratios at $w,v$ with $w^{-1}v\in H$.

## Quotient and order

`transportOrbitEquiv` descends $w\mapsto\rho(d_w)$ to a bijection of the left coset space $G/H$ with `transportRatios A`. The stabilizer calculation supplies well-definedness and injectivity. Any ratio from a geometric transport occurs because that transport agrees with the chosen canonical one. Normality of $H$ is unnecessary.

`transportRatios_finite`, `card_transportRatios` and `card_aut_outer` give finiteness and the counts
$$
 |\mathrm{transportRatios}(A)|\,|H|=|G|,\qquad
 |H|=A.\mathrm{outerIndex}\,|I.\mathrm{Weyl}|.
$$
Both products use the subgroup index formula. The second uses the inclusion of the endoscopic Weyl group in the character stabilizer given by its trivial action on the class group.
