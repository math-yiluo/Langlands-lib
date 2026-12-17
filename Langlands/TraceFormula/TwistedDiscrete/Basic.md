# Twisted unitary operators on the discrete part

This module holds the definitions for the twisted discrete trace on the
automorphic Hilbert space. The source is C. Mœglin and J.-L. Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, printed
pp. 1203–1206 (`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).

On printed p. 1204 the operators $\rho_{\mathrm{disc}}(\gamma,\omega)$ on the
square-integrable automorphic forms satisfy
$$\rho_{\mathrm{disc}}(x\gamma y,\omega)=\omega(y)\,\rho(x)\,\rho_{\mathrm{disc}}(\gamma,\omega)\,\rho(y).$$
Fix $\gamma$ and write $\theta$ for the automorphism $y\mapsto\gamma y\gamma^{-1}$.
Then $\gamma y=\theta(y)\gamma$, and the formula applied to both sides gives, for
$U=\rho_{\mathrm{disc}}(\gamma,\omega)$,
$$\rho(\theta y)\,U=\omega(y)\,U\,\rho(y).$$
This module takes the relation as its starting point. The setting is abstract:
$\rho$ is a `Representation ℂ G H` of a group $G$ on a complex Hilbert space $H$,
with $\|\rho(g)x\|=\|x\|$ for all $g$ and $x$. The closed discrete part is the Library's
`Langlands.Analysis.discretePart ρ`: the closure of the sum of all closed irreducible
subrepresentations. For the canonical automorphic quotient this is
`Langlands.Global.discreteSpectrum` by definition.

## Definitions

- `TwistCovariant ρ θ ω U`: for a linear isometric equivalence $U$ of $H$, an
  automorphism $\theta$ of $G$ and a unitary character $\omega:G\to S^1$ (`Circle`),
  $\rho(\theta g)(Ux)=\omega(g)\,U(\rho(g)x)$ for all $g$ and $x$.
- `IsTwistedSelfIntertwiner ρ θ ω W A`: a linear isometric equivalence $A$ of a
  subspace $W$ with the same covariance on $W$. Whenever $x,y\in W$ and $y=\rho(g)x$,
  $\rho(\theta g)(Ax)=\omega(g)\,Ay$. The definition needs no proof that $W$ is
  invariant.
- `IsInBicommutant ρ X`: the bounded operator $X$ commutes with every bounded
  operator $Y$ that commutes with all $\rho(g)$. The integrated operators
  $\int f(g)\rho(g)\,dg$ of a trace formula have this property.
- `isotypicPart ρ hρ V`: the closure of the sum of all irreducible invariant subspaces
  unitarily equivalent to $V$. Irreducibility and equivalence refer to the bounded
  action `boundedAction ρ hρ`, through `equivalentIrreducibles`.
  `isotypicParts ρ hρ` is the set of isotypic parts of the irreducible
  subrepresentations (`IsIrreducibleSubrepresentation`). Instances record that
  isotypic parts, members of `isotypicParts`, the discrete part and the whole space
  are complete.
- `PointedIrreducible ρ`: an irreducible subrepresentation `space` with a unit vector
  `point` in it.
- `multiplicity hρ P`: the multiplicity space of `P.space` in $H$. It is
  `L2Factorization.multiplicitySpace` with the whole space as target: the set of
  values $T(w_0)$ at the chosen unit vector $w_0$ of the bounded intertwiners
  $T:P\to H$. Each value $m$ comes from a unique intertwiner $T_m$
  (`L2Factorization.lift`).
- `twistComposition U A` is $T\mapsto U\circ T\circ A^{-1}$ on bounded operators
  $W\to H$. By `twistComposition_mem`, it preserves the intertwiners out of $P$ when
  $U$ is twist covariant and $A$ is a twisted self-intertwiner of $P$.
- `twistedMultiplicityOperator hρ hU P A hA`: the operator
  $B_A(m)=U\bigl(T_m(A^{-1}w_0)\bigr)$ on the multiplicity space. Under the
  identification of the multiplicity space with the intertwiners it is
  $T\mapsto U\circ T\circ A^{-1}$. With the operator $A$ on $P$ it describes $U$ on
  the isotypic part of $P$: $U\,T_m(w)=T_{B_A m}(Aw)$. This factorization of $U$
  on an isotypic part, $P\otimes(\text{multiplicity space})$, is not written out
  in Mœglin–Waldspurger. It is the standard decomposition of a unitary
  representation's isotypic part, applied to the twisted operator.
- `representationOfUnitaryFamily R h1 hmul`: the representation $x\mapsto R(x)$
  defined by a family of linear isometric equivalences with $R(1)=1$ and
  $R(xy)=R(x)R(y)$. Its values have norm $\|v\|$
  (`norm_representationOfUnitaryFamily`).
- `DiscreteTermSeparation I R X U S`: a predicate on a family $I$ of values of a
  discrete term of a twisted trace formula and a family $R$ of remainders, both
  indexed by test data $f$, together with operators $X(f)$, the twist $U$ and a
  set $S$ of isotypic parts. Let $D$ be the closed span of the members of $S$.
  For every $f$, the compression to $D$ of $X(f)U$
  (`summandCompression`, $P_D\,X(f)U|_D$) is trace class and
  $I(f)=\operatorname{tr}\bigl(P_D\,X(f)U|_D\bigr)+R(f)$.

## The discrete term and the discrete spectrum

On printed p. 1205, Mœglin–Waldspurger write the $t$-discrete term as a sum over
Levi subgroups $M$ (up to conjugacy) and regular elements $u$ normalizing $M$:
$$\rho_{t\text{-disc},\omega}=\sum_{M,u}w(M)\,|\det(u-1)_{\mathcal A_M/\mathcal A_G}|^{-1}\rho_{\mathrm{disc},M,u,\omega}.$$
Only the terms with $M=G$ act on the discrete spectrum of $G$. A term with a proper
Levi subgroup $M$ acts on square-integrable forms on
$U_P(\mathbb A_F)M(F)\backslash G(\mathbb A_F)$ through the intertwining operator
$M_{P|u.P}(0)$. On printed p. 1206, $\pi_{\mathrm{disc},\nu}(c^V)$ is the scalar
$|\det(1-\theta)|^{-1}$ times the sum of the subrepresentations of
$\rho_{t\text{-disc},\omega}$ that have $\tilde K_V$-invariant vectors, infinitesimal
character $\nu$, and Hecke character $c^V$ outside $V$. Hence such a selection mixes
discrete-spectrum classes of $G$ with proper-Levi contributions.

`DiscreteTermSeparation` is the form in which a separation is assumed. The set $S$
plays the role of the selected classes of the discrete part of $G$. The remainder
$R$ collects the proper-Levi terms and every other contribution that is not a trace
on the span of $S$. The predicate is a hypothesis about a given discrete term; it
does not follow from an identity between stabilized distributions.

## Proofs in this module

`boundedAction_inner` follows from `inner_map_map_of_norm`.
`PointedIrreducible.invariant` and `.minimal` restate the irreducibility of
`P.space` for `boundedAction`. `twistComposition_mem` applies the covariance of $A$
at $\theta^{-1}g$ and the covariance of $U$. The operator
`twistedMultiplicityOperator` is the composite of `lift`, `twistComposition` and
evaluation at $w_0$, restricted to the multiplicity space by `mem_multiplicitySpace`.
