# Archimedean Hecke density and restriction of distributions

Arthur's compact tests in *A stable trace formula I*, §1, pp. 13–14 of
the retained PDF, and the Schwartz space of *On elliptic tempered
characters*, §1, printed p. 82, give two domains for continuous
functionals. The following results combine the approximation theorems
for the local models and describe the effect of changing domains.

For any two models of functions on the same set, a `DenseInclusion`
has a unique inclusion map preserving all values. `inclusion` chooses
the witness, and `inclusion_eq` compares it to any explicit continuous
linear map preserving values by pointwise extensionality.
`restrictDistribution` is the linear map on continuous complex
functionals given by precomposition. It is injective because continuous
functions to the Hausdorff space $\mathbb C$ agreeing on a dense range
agree everywhere. This gives uniqueness of a continuous extension when
one exists.

Let $R$ be a real reductive structure on $G$, let $Z$ be central, and
let $\zeta$ be a continuous circle character on $Z$. Given a continuous
open surjective homomorphism $\pi:G\to Q$ with kernel $Z$, a real
reductive structure on $Q$, and its Iwasawa coordinates, `archHecke_dense`
gives continuous dense inclusion of Hecke tests into Schwartz tests.
It uses `archHecke_dense_of` with `archCompactDensity` (truncation on
the quotient) and `archHeckeDensity` (approximation by finite compact
types). The inclusion agrees with `archHeckeToSchwartz`, so
`denseRange_archHeckeToSchwartz` gives density for that explicit map.

The same two approximation results apply to the canonical quotient
with a given real reductive structure, to $Z=1$ using the identity map,
to the split projection onto the norm-one group for inner type, and
to the first projection $G\times K^\times\to G$ for `RCLike` $K$.
In the last case `ArchTorus.factor_dense` allows any continuous
circle character of $K^\times$.

For the split projection, `archSplit_inclusion_commutes` identifies
the inclusions before and after the linear homeomorphisms
`Arch.Split.heckeEquiv` and `Arch.Split.restrictSchwartz`.
Both composites evaluate at each norm-one point $m$ as $f(m)$.
