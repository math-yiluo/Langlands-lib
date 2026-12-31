# Integration and finite range for companion tests

`companionRealization` proves `CompanionRealizationStatement` on the given
Hilbert space $V$. For each Hecke bound $b$ it constructs a single
finite-dimensional subspace $S_b$ containing the images of all integrated
operators $I(f)$ for symmetric tests satisfying that bound.

## Integration and translation

The triviality of $D.X$ turns the compact support condition modulo $D.X$
into compact support on the group. Each weighted orbit $g\mapsto f(g)\pi(g)x$
is continuous with compact support and hence integrable for the given left
Haar measure $M$. As in the subgroup integration argument of
`Langlands.Representation.RealReductive.BiKFiniteTrace`, every orbit is
bounded on the topological support of $f$. Banach–Steinhaus gives a common
operator norm bound $C$ there. The vectorwise Bochner integral defines a
linear operator satisfying

$$
 I(f)x=\int f(g)\pi(g)x\,dM(g),\qquad
 \|I(f)x\|\le \left(\int |f(g)|\,dM(g)\right) C\|x\|.
$$

Moving $\pi(k)$ through the integral and using left invariance gives

$$
 \pi(k) I(f)x=\int f(k^{-1}g)\pi(g)x\,dM(g).
$$

Thus any finite linear relation among the left translates of $f$ holds
among the corresponding translates of $I(f)x$. This puts $I(f)x$ in
`SelectedTrace.translateSpace` for $f$.

## One subspace for each bound

Fix $b$ and write $L$ for its finite level and $E$ for its coefficient
space. For any test satisfying the bound, `SelectedTrace.translateSpace_fixed`
uses left invariance under $L$ to put every vector $y$ of its translate
space in $W=V^L$. This space is closed as an intersection of equalizers.
The archimedean action preserves $W$ because it commutes with the finite
adelic action, and its restriction to $W$ is continuous.

Extend each continuous linear form $\ell$ on $W$ to $V$ by composing it
with orthogonal projection onto $W$. Applying
`SelectedTrace.translateSpace_profile` to this extension and the left
coefficient condition of $b$ shows that $k\mapsto\ell(\pi(k)y)$ belongs
to $E$ for $k\in D.K$, where $k$ acts through its archimedean embedding.

`SelectedTrace.profile_intertwiners` supplies a continuous matrix
representation $\tau$ of $D.K$ and a vector $w$ in its space, both fixed
for this bound. Every such $y$ equals $T(w)$ for some intertwiner $T$ from
$\tau$ to $W$. Admissibility at $L$ makes the space of these intertwiners
finite-dimensional. The proof takes $S_b$ to be the image in $V$ of the
evaluation map $T\mapsto T(w)$.

Each symmetric test admits a bound, so its operator has finite rank.
`Langlands.RealReductive.isTraceClass_of_finiteDimensional_range` then
gives trace class on $V$.
