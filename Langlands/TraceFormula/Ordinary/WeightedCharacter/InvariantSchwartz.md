# The invariant Schwartz quotient in spectral coordinates

Arthur, *A stable trace formula I. General expansions* (2002), §1,
pp. 20–21, gives the image of the Schwartz space under the invariant
transform the topology for which the projection is continuous and open.
On p. 26 of §2 the map associated to a Levi is described by its values on
tempered representations. The construction here separates the topology of
this target from the formula for those values.

## Spectral coordinates

Let $C$ be a complex vector space with a topology and let
$\Theta_\pi:C\to\mathbb C$ be continuous linear forms indexed by $P$.
In the intended use $C=\mathcal C(M_V,\zeta_V)$, $P=\Pi_{\rm temp}(M_V,\zeta_V)$,
and the coordinates are the traces of the integrated representations with
the chosen measures. This includes the convention that a character on a
component sees the test on that component. The abstract construction takes
these forms as input.

`traceKernel` is $\bigcap_{\pi\in P}\ker\Theta_\pi$.
`InvariantSchwartz` is the quotient of $C$ by this subspace, with the
quotient topology. Thus it models the image of the spectral transform.
`projection` sends a test to its class and `eval` evaluates the class at a
tempered parameter. `virtualEval` extends this operation linearly to
finitely supported complex coefficients on $P$, allowing arbitrary finite
character expansions. `representative` chooses a test in each class.
The construction requires no continuity or linearity of this choice.

## A continuity criterion

`LiftCriterionStatement` is a consequence of the quotient description.
It assumes that $C$ is a topological additive group. The representative
projects to the given class, virtual evaluation of a projected test gives
the corresponding sum of traces, and the projection is characterized among
continuous linear maps by its trace coordinates. This last assertion
applies to the case $M=G$ once the ordinary trace formula for its weight
has been established.

Let $D$ be another complex vector space with continuous addition,
negation and scalar multiplication, and $W_\pi:D\to\mathbb C$ continuous
linear forms. In the weighted application one wants $D=\mathcal C(G_V,\zeta_V)$
and $W_\pi(f)$ to be the canonically normalized weighted character.
The statement asserts that a unique continuous linear map $\Phi$ into
`InvariantSchwartz` satisfying
$$
  \operatorname{eval}_\pi(\Phi f)=W_\pi(f)
$$
exists if and only if `HasSmallLifts` holds. This means that for every
neighborhood $U$ of zero in $C$, all sufficiently small $f$ in $D$ have
a single $g\in U$ satisfying $\Theta_\pi(g)=W_\pi(f)$ for **every** $\pi$.
The use of a common representative matters because continuity into the
quotient concerns neighborhoods that can constrain many coordinates at
once. The criterion is local at zero since a nonzero scalar multiple of
any test can be made arbitrarily small.

The statement does not assert estimates for particular weighted
characters or identify the spectral quotient with an orbital integral
model.
