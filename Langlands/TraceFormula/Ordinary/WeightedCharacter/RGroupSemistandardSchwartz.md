# Central Schwartz estimates at the prescribed special compact

Let $G$ be connected reductive over a nonarchimedean local field, and fix a
maximal split torus, a generic cocharacter and a special vertex compact open
subgroup $K$ with the minimal Iwasawa decomposition. Write $\Xi_K$ for the
associated `rationalXi`. Let $P=MU$ be a semistandard parabolic and $\pi$
an irreducible admissible representation of $M$ square integrable modulo a
central subgroup $C$ with the given quotient Haar measure.

`SemistandardSchwartzStatement` gives two conclusions for the normalized
smooth induction $A=I_P^G(\pi)$.

* For every vector $v$ and smooth linear functional $\ell$, there is a
  positive constant $c$ with $|\ell(A(g)v)|\le c\,\Xi_K(g)$ for all $g$.
  The same $K$ is used for all the parabolics.
* Every closed central subgroup $Z$ of the ambient group lies in $M$. If
  $Z$ acts on $\pi$ by a unitary character $\zeta$, the completion of $A$
  for any invariant positive form satisfies `SchwartzData` for $Z,\zeta$,
  $\Xi_K$ and the infimum over $Z$ of the rational height of any closed
  matrix embedding. The measures on $G$, $Z$ and $Z\backslash G$ satisfy
  `IsCompatible`, with Haar measures on $G$ and $Z$ and right invariance
  on $Z$. In particular the completed action has character $\zeta$ on $Z$,
  compact open fixed spaces are finite dimensional, their coefficients
  obey the spherical bound and a sufficiently negative power of one plus
  the quotient height makes $\Xi_K^2$ integrable on the quotient.

This is an internal extension of the estimates in `RationalSchwartzStatement`
to the parabolics and compacts used in `WeylSplittingStatement`. The chamber
change in `RationalSemistandardTemperedInductionAtProof` supplies the Levi
estimate at $K$. Applying `norm_rationalInducedCoefficientMap_le_rationalXi`
to that estimate preserves the bound without a height factor. The central
quotient and completion steps use the same principles as
`RGroupRationalSchwartzProof`.
