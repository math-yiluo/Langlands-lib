# Archimedean tests with a prescribed central character

## Group and central law

Let $G$ be realized by `R : RealReductiveGroup A G`. This uses the underlying
real Lie group also at a complex place. Write $K$ for `R.maximalCompact`.
Let $Z$ be a central subgroup, $\zeta:Z\to\mathbb T$ a continuous unitary
character and $\pi:G\to Q$ a continuous open surjective homomorphism with
kernel $Z$. We use a real reductive realization `S` of $Q$ and Iwasawa
coordinates `d` for it. In particular $Q$ is Hausdorff, $Z$ is closed, and
$\pi$ realizes the topological quotient. The definitions take these parameters
separately. `ArchCompactDensityStatement` specifies the required compatibilities.

The functions in all three spaces are scalar functions on $G$ satisfying

$$f(zx)=\zeta(z)^{-1} f(x).$$

This is the convention of Arthur, *A stable trace formula I*, §1, pp. 13–14,
and *On the transfer of distributions, weighted orbital integrals*, §3,
p. 26, (3.1), in the retained PDFs. The quotient is used to measure growth
and support. There is no choice of a section of $\pi$.

## Smooth and Hecke tests

`Arch.smooth` uses smoothness in the exponential charts of `R`. `Arch.left X`
and `Arch.right X` differentiate at $t=0$ along $x\exp(tX)$ and $\exp(tX)x$,
respectively. `Arch.mixed` composes two words of these operators with the
right invariant word acting first. Two empty words give the function itself.
The operators are complex linear on smooth functions. In a chart at $g$,
the derivative along a smooth family $q$ is the partial derivative of
$(Y,t)\mapsto f(q(g\exp Y,t))$ in $t$ at zero. Smoothness follows from the
calculus of partial derivatives, and differentiability on each curve gives
linearity. This implements on $G$ the word convention of
`Langlands.Representation.RealReductive.Schwartz` on the norm-one group.

* `archCompact` consists of smooth equivariant functions whose nonzero set
  projects into a compact subset of $G/Z$. Fixing such a compact set, give
  the piece the topology of uniform convergence on compact subsets of $G$
  of each mixed derivative. `Arch.smoothTopology` does this by mapping each
  derivative to the compact-open space of continuous functions. Take the
  locally convex inductive limit over the compact sets.
* `archHecke` also requires a finite-dimensional space $E$ of functions
  on $K\times K$ containing $(k,l)\mapsto f(kxl)$ for every $x\in G$.
  The pieces fix both the compact set and $E$, with the same induced smooth
  topology. The limit is again taken in locally convex spaces, using
  `TestModel`. This specifies a topology directly in terms of the compact
  variables without choosing representatives of irreducible types.

The second condition expresses the two-sided $K$-finiteness in Arthur,
*On elliptic tempered characters*, §1, printed p. 82. The two families
obtained by fixing $x$ or by fixing $(k,l)$ are the columns and rows of
the same matrix. A finite basis on one side expresses the matrix as a
finite sum of separated functions, giving a finite bound on the other side.
This also explains using a common $E$ on a Hecke piece. For the compact
support condition, the closure of the nonzero set still maps into the
prescribed compact set because the quotient is Hausdorff.

## Harish-Chandra topology and compact approximation

`archSchwartz` takes all smooth equivariant functions for which every seminorm

$$\sup_{x\in G}|D_LD_R f(x)|\,\Xi_Q(\pi x)^{-1}
  (1+\sigma_Q(\pi x))^r,\qquad r\geq 0,$$

is finite. Here $\Xi_Q$ is `RealReductiveGroup.sphericalXi d`, the integral of
the Iwasawa exponential against probability Haar on the maximal compact of
$Q$, and $\sigma_Q$ is `S.cartanLength`, the norm of the noncompact Cartan
coordinate. The words differentiate on $G$, including central directions.
`Arch.bound` uses `HarishChandraSchwartz.nu` in the extended nonnegative
reals. On the subspace where all bounds are finite their real values define
`archSchwartzSeminorms`. The theorem `archSchwartz_withSeminorms` proves
that these generate the topology of the model, since their topology is
already locally convex and makes addition and scalar multiplication continuous.

This is the central quotient adaptation of Knapp, *Representation Theory of
Semisimple Groups* (1986), p. 450, immediately before Proposition 12.16.
Real Lie algebra words span the complex enveloping algebra, and a real
nonnegative exponent is dominated by its integer ceiling because the Cartan
length is nonnegative. The choices implement the mixed derivative and
polynomial weight conventions of that definition.

`ArchCompactDensityStatement` asserts that the identity on functions from
`archCompact` to `archSchwartz` is a continuous complex linear injection
with dense range. It is the equivariant analogue of Proposition 12.16(a),
formulated for a quotient realization as above. A cutoff pulled back from
$Q$ preserves the equivariance, which motivates the use of quotient weights.
The assertion concerns the full smooth compact space. It leaves approximation
by $K$-finite functions as a distinct question.
