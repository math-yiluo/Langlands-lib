# The nonarchimedean spaces with central character

Arthur, *On the transfer of distributions, weighted orbital integrals*, §3,
p. 26, (3.1) in the retained PDF, takes the full Schwartz space of functions
transforming by the inverse of the chosen character on each component.
Arthur, *A stable trace formula I*, §1, pp. 13–14, uses the quotient by the
induced torus and its Hecke subspace. We use a unitary character. The
nonarchimedean seminorms follow Waldspurger, *La formule de Plancherel pour
les groupes p-adiques*, I.1, pp. 240, 242, II.1, pp. 250–251, and III.6,
p. 271. The following construction applies to one component. Its density
assertion is a central-character version of the inclusion and density in
III.6, where Waldspurger works without a fixed central character.

## Function spaces and topologies

`TestModel` stores a complex submodule of functions and a topology on the
submodule. The type `D.Tests` carries the finest locally convex complex vector
topology coarser than this given topology. Thus, starting with the final
topology of a family of linear maps produces the locally convex inductive
limit when the images cover the space. `TestModel.continuous_iff` proves the
linear universal property by pulling back the topology of the target along
the linear map. This pullback is among the topologies in the defining
infimum exactly when the map is continuous for the given topology.
`TestModel.test` and `TestModel.values` introduce and evaluate functions.
`DenseInclusion` specifies an injective continuous linear map with dense
range that preserves every point value. The topology on the smaller space
can be finer than the subspace topology.

For a closed central subgroup $Z$ of the locally compact Hausdorff totally
disconnected group $G$, put $Q=G/Z$ with quotient map $q$. The convention in
`equivariantSpace` is
\[
 f(zx)=\zeta(z)^{-1} f(x).
\]
`CompactModulo` means that $q(\{f\ne0\})$ is contained in a compact subset
of $Q$. For locally constant equivariant tests this image itself is clopen by
`Hecke.CentralCharacterTest.isClopen_quotientSupport_of_equivariant`.
`finiteHecke` uses precisely `Hecke.CentralCharacterTest` with locally
constant circle-valued character. `finiteHeckeEquiv` is the identity on
functions. We take the finest locally convex topology, obtained by starting
with the discrete topology. This is the usual inductive limit convention for
finite-dimensional pieces with fixed compact support modulo $Z$ and level.
Indeed finitely many translates of the image of an open subgroup cover each
compact set, and right invariance and equivariance determine the test from
its values at their representatives. The common level for each single test
is included in the proposition below.

`FiniteWeights` allows any continuous positive $\Xi$ and continuous
nonnegative $\sigma$ on $Q$ with compact height sublevels and an open
subgroup preserving $\sigma$ on both sides. `FiniteWeights.ofIwasawa`
constructs such weights from $Q=PK$, $K$ compact open, a positive character
$\delta$ on $P$ trivial on $P\cap K$, and a closed linear embedding $\tau$
over a proper ultrametric normed field. It uses `xi` with probability Haar
on $K$ and `height` from the Harish-Chandra Schwartz modules. Explicitly,
\[
 \Xi(y)=\int_K \delta(p(ky))^{1/2}\,dk,\qquad
 \sigma(y)=\log\max_{i,j}\{|\tau(y)_{ij}|,|\tau(y)^{-1}_{ij}|\},
 \qquad ky=p(ky)k'.
\]
The openness and invariance use the inverse image of the integral matrix
subgroup. Positivity, continuity and compactness follow from `xi_pos`,
`continuous_xi`, `height_nonneg`, `continuous_height` and
`isCompact_height_le`. For the source weights one uses the minimal parabolic,
its modulus, a special maximal compact, and an algebraic embedding of the
quotient. The constructor takes those choices as data. It makes no claim
that arbitrary input weights give equivalent spaces.

`finiteLevel` cuts out the equivariant subspace of the Library's `Level`
for a compact open $U\subset G$. Thus $f$ is bi-$U$-invariant and
\[
 \nu_r(f)=\sup_{x\in G}|f(x)|\Xi(qx)^{-1}(1+\sigma(qx))^r<\infty
 \quad(r\in\mathbb R).
\]
The absolute value and both weights are constant along central cosets.
`finiteSchwartz` uses the locally convex inductive limit over these subspaces,
with their induced seminorm topologies. The carrier uses the intersection of
the equivariance equations with `schwartzSubmodule`, the union of levels by
`mem_schwartzSubmodule_iff` when a compact open subgroup exists.
`finiteLevelInclusion` is continuous by the defining final topology.

`FinitePlaceDensityStatement` asserts for the groups, characters and weights
above that each Hecke test has a compact open bi-invariance subgroup inside
any prescribed open subgroup, and that the inclusion of the Hecke space in
the Schwartz space is continuous with dense range. This module states that
result. The reason for the height hypotheses is that truncation at
$\sigma(qx)\le N$ preserves the character, gives compact support modulo $Z$
and permits the estimate `nu_sub_truncate_le` at a common smaller level.

## Retained sources

- `arthur-1999-transfer-distributions-weighted-orbital-integrals`, §3, p. 26,
  SHA-256 `5eece5d858930ec1a532c6dbeda60003098b043b46274faa429727791066aefc`.
- `arthur-stable-trace-formula-I`, §1, pp. 13–14,
  SHA-256 `16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`.
- `waldspurger-2003-plancherel`, I.1, pp. 240, 242, II.1, pp. 250–251,
  III.6, p. 271, SHA-256 `4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.
