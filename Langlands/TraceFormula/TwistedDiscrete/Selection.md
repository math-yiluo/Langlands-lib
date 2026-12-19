# Selection of discrete summands by infinitesimal and spherical characters

This module defines the part of the discrete spectrum cut out by an infinitesimal
character $\nu$ and a spherical Hecke character $c^V$, and proves that the
selection is well defined on isotypic classes, is transported by unitary
equivalences and is stable under twisting.

## Source

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.5.1, printed pp. 1205–1206 (`moeglin-waldspurger-2016-twisted-stabilization-2`).
There, for a finite set $V$ of places containing the ramified and archimedean ones,
an unramified character $c^V$ of the spherical Hecke algebras outside $V$ and an
infinitesimal character $\nu$ of $G(F_\infty)$, $\pi_{\mathrm{disc},\nu}(c^V)$ is
the scalar $|\det(1-\theta)_{|\mathcal A_G/\mathcal A_{\tilde G}}|^{-1}$ times the
sum of the subrepresentations of the discrete part
- that have vectors invariant under $K^V$,
- on which the enveloping algebra of $G(F_\infty)$ acts by the central character
  $\nu$, and
- on whose $K^V$-invariant vectors every function on
  $K^V\backslash G(\mathbb A^V)/K^V$ acts by the character $c^V$.

Mœglin–Waldspurger assume that $c^V$ is $\omega,\hat\theta$-invariant and that
$\theta(\nu)=\nu+d\omega$.

This module formalizes the sum of subrepresentations. The scalar
$|\det(1-\theta)|^{-1}$, the twist by a character $\lambda$ of
$\mathcal A_{\tilde G}$ (which replaces $c^V$ by $c^V\otimes\lambda$) and the
Fourier coefficient at $X=0$ are not part of the selection and do not appear here.

## Setting

- $G$ is a group (the adelic points) and $\rho$ is a representation of $G$ on a
  complex inner product space $H$ with $\|\rho(g)x\|=\|x\|$ (`hρ`). The theorems
  about isotypic parts also assume `CompleteSpace H`.
- $L$ is a Lie group modelled by `I` (the archimedean points) and
  $\iota : L\to G$ a homomorphism. `archimedeanAction ρ hρ ι` is
  $g\mapsto\rho(\iota g)$ as a homomorphism to bounded operators. Its smooth
  vectors and the action of the complexified enveloping algebra
  $U(\mathbb C\otimes_{\mathbb R}\mathfrak l)$ on them are those of
  `Archimedean.smoothVectors` and `SmoothVectorManifold.envelopingAction`.
- $\nu$ is a $\mathbb C$-algebra homomorphism from the centre of
  $U(\mathbb C\otimes_{\mathbb R}\mathfrak l)$ to $\mathbb C$.
- $K\le G$ plays the role of $K^V$, $GV\le G$ the role of $G(\mathbb A^V)$, and
  $c : G\to\mathbb C$ gives the value $c(g)$ of the Hecke character on the
  characteristic function of $KgK$.

## The Hecke condition

`IsDoubleCosetTransversal K g s` says that the finite set $s$ lies in $KgK$ and
meets each left coset $xK\subseteq KgK$ in exactly one element. If $K$ is compact
open in a locally compact group and the Haar measure gives $K$ mass $1$, then on
$K$-fixed vectors
$$\rho(\mathbf 1_{KgK})v=\int_{KgK}\rho(y)v\,dy=\sum_{x\in s}\rho(x)v .$$
The functions $\mathbf 1_{KgK}$ span the $K$-bi-invariant Hecke algebra. So the
Hecke algebra acts on the $K$-fixed vectors of $V$ by a character with values
$c(g)$ on $\mathbf 1_{KgK}$ exactly when `HasSphericalCharacter ρ K GV c V` holds:
for every $g\in GV$, every transversal $s$ of $KgK/K$ and every $K$-fixed $v\in V$,
$\sum_{x\in s}\rho(x)v=c(g)\,v$. The module uses only these finite sums and no
measure. `IsDoubleCosetTransversal.map` shows that an automorphism $\theta$ with
$\theta(K)=K$ maps transversals of $KgK/K$ to transversals of
$K\theta(g)K/K$.

## The archimedean condition

`HasInfinitesimalCharacter I ρ hρ ι ν V` says that every $z$ in the centre of
$U(\mathbb C\otimes_{\mathbb R}\mathfrak l)$ acts on every smooth vector of
`archimedeanAction ρ hρ ι` lying in $V$ by the scalar $\nu(z)$.

## Selected irreducibles, classes and subspace

`IsSelectedIrreducible I ρ hρ ι ν K GV c V` holds when

1. $V$ is an irreducible subrepresentation (`IsIrreducibleSubrepresentation ρ V`:
   closed, nonzero, invariant, with no proper nonzero closed invariant subspace);
2. $V$ contains a nonzero $K$-fixed vector that is smooth for
   `archimedeanAction ρ hρ ι`;
3. `HasInfinitesimalCharacter I ρ hρ ι ν V`;
4. `HasSphericalCharacter ρ K GV c V`.

Condition 2 asks for a smooth fixed vector. Mœglin–Waldspurger ask for a nonzero
$K^V$-fixed vector. The two agree when $\iota(L)$ commutes with $K$ and the
smooth vectors are dense, as for $K=K^V$ and $L=G(F_\infty)$: convolution with
smooth compactly supported functions on $L$ preserves $K$-fixed vectors, and the
fixed vector is a limit of such convolutions (Gårding). This module does not prove
this density.

From these:

- `selectedIrreducibles I ρ hρ ι ν K GV c` is the set of selected irreducibles;
- `selectedParts I ρ hρ ι ν K GV c : Set (isotypicParts ρ hρ)` is the set of
  isotypic parts $E(V)$ = `isotypicPart ρ hρ V` of selected irreducibles $V$;
- `selectedSubspace I ρ hρ ι ν K GV c` is the closure of the sum of the selected
  isotypic parts, $\overline{\sum_{E\in S}E}$ for $S$ = `selectedParts`. This is
  the subspace onto which `DiscreteTermSeparation` compresses when its set of
  isotypic parts is `selectedParts`.

## Results

**Transfer and independence of representatives.**

- `IsSelectedIrreducible.of_intertwining`: if bounded intertwiners
  $T:H\to H'$ (from $\rho$ to $\rho'$) and $T':H'\to H$ restrict to mutually inverse
  maps between $V$ and an irreducible $V'$, and $V$ is selected for $\rho$, then
  $V'$ is selected for $\rho'$. The smooth vectors and the enveloping-algebra
  action are carried along by `isSmoothVector_of_twistedIntertwining` and
  `envelopingAction_twistedSmoothMap` with $\sigma=\mathrm{id}$, $\varphi=\mathrm{id}$.
- `IsSelectedIrreducible.of_mem_equivalentIrreducibles`: an irreducible $W$
  unitarily equivalent to a selected $V$ (`W ∈ equivalentIrreducibles
  (boundedAction ρ hρ) V`) is selected. The equivalence is extended to $H$ by the
  orthogonal projections onto $V$ and $W$, which commute with $\rho$.
- `isotypicPart_mem_selectedParts_iff`: for irreducible $W$, the isotypic part
  $E(W)$ belongs to `selectedParts` exactly when $W$ is selected. This uses
  `isotypicPart_eq_iff` (two irreducibles have the same isotypic part exactly
  when they are unitarily equivalent).

**The selected subspace.**

- `selectedSubspace_eq`: the selected subspace equals the closure of the sum of
  all selected irreducibles. The selected classes contribute their full isotypic
  parts, not only the chosen representatives, and every irreducible in a selected
  class is selected. The $K$-fixed vectors enter only through conditions 2 and 4,
  not through the subspace.
- `selectedSubspace_le_discretePart`: the selected subspace lies in
  `discretePart ρ`, the closure of the sum of all irreducible subrepresentations.
  Every selected irreducible counts, whether cuspidal or residual.
- `selectedSubspace_invariant`: the selected subspace is $\rho(G)$-invariant.
- `IsSelectedIrreducible.map_linearIsometryEquiv` and
  `selectedSubspace_map_linearIsometryEquiv`: a unitary equivalence
  $W:H\cong H'$ intertwining $\rho$ and $\rho'$ maps selected irreducibles to
  selected irreducibles and the selected subspace of $\rho$ onto that of $\rho'$.
  This transports the selection between realizations of the same representation.

**Twisting.** Let $U$ be a linear isometric equivalence with
`TwistCovariant ρ θ χ U`, that is $\rho(\theta g)\,U=\chi(g)\,U\rho(g)$; $\chi$ is
the character written $\omega$ in the source and in `TwistCovariant`. Assume:

- $\theta(K)=K$, $\theta(GV)=GV$, and $\chi$ is trivial on $K$;
- $c(\theta g)=\chi(g)\,c(g)$ for $g\in GV$: the $\omega,\hat\theta$-invariance of
  $c^V$;
- $\theta_L$ is an automorphism of $L$, smooth with smooth inverse, with
  $\iota\circ\theta_L=\theta\circ\iota$, and $\chi\circ\iota=1$;
- $\varphi$ is an algebra endomorphism of $U(\mathbb C\otimes_{\mathbb R}\mathfrak l)$
  with $\varphi(a\otimes X)=a\otimes d\theta_L^{-1}(X)$ on generators
  ($d\theta_L^{-1}$ is `inverseDifferential I θL`, the differential of
  $\theta_L^{-1}$ at $1$); $\varphi$ maps the centre into itself and
  $\nu\circ\varphi=\nu$ on the centre.

Then `IsSelectedIrreducible.map_twist` shows that $U(V)$ (`twistImage U V`) is
selected whenever $V$ is. `twistImage_mem_selectedParts` shows that $U(E)$ is a
selected isotypic part whenever $E$ is; $U(E)$ is an isotypic part by
`TwistCovariant.mem_isotypicParts_iff`, and $U(E(V))=E(U(V))$ by
`TwistCovariant.twistImage_isotypicPart`. `selectedSubspace_map_twist_le` shows
that $U$ maps the selected subspace into itself.

With $\chi$ trivial on $\iota(L)$, the source's condition $\theta(\nu)=\nu+d\omega$
becomes $\theta(\nu)=\nu$, which is $\nu\circ\varphi=\nu$. The case where $\omega$
is nontrivial on the archimedean points is not covered.

The proof of `map_twist` follows the source's remarks. $U$ maps $K$-fixed vectors
to $K$-fixed vectors because $\chi$ is trivial on $K$. Transversals of $KgK/K$ are
moved by $\theta^{-1}$ (`IsDoubleCosetTransversal.map`), and $\chi$ is constant on
$KgK$, which gives the factor relating $c(g)$ to $c(\theta^{-1}g)$. On the
archimedean side $U\rho(\iota g)=\rho(\iota\theta_L g)\,U$.

**Archimedean intertwining lemmas.** For $T\pi(g)=\pi'(\sigma g)T$ with
$\sigma$ an automorphism of $L$ whose inverse is smooth:

- `orbitMap_of_twistedIntertwining`: the orbit map of $Tx$ is
  $T\circ(\text{orbit map of }x)\circ\sigma^{-1}$;
- `isSmoothVector_of_twistedIntertwining`: $T$ maps smooth vectors to smooth
  vectors, and `twistedSmoothMap` is the resulting linear map;
- `lieDerivative_of_twistedIntertwining`: $d\pi'(X)(Tx)=T\,d\pi(d\sigma^{-1}X)x$
  for smooth $x$;
- `envelopingAction_twistedSmoothMap`: for $\varphi$ given on generators by
  $d\sigma^{-1}$ as above, $z\cdot Tv=T(\varphi(z)\cdot v)$ for smooth $v$. It is
  proved by induction on $z$ (`InfinitesimalCharacter.envInduction`), from the
  action of generators (`SmoothVectorManifold.envelopingAction_ι_tmul`) and the
  previous item.
- `inverseDifferential_refl`: for $\sigma=\mathrm{id}$, $d\sigma^{-1}$ is the
  identity.

The helper `map_topologicalClosure_sSup_le` says that a continuous linear map
sending each member of $S$ into $S'$ maps $\overline{\sum S}$ into
$\overline{\sum S'}$.
