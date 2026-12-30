# Realizing a torus with Galois-stable roots and coroots

`Langlands.Stabilization.TwistedElliptic.torusRealization` proves
`TorusRealizationStatement`. Let $S$ be a torus over a number field $F$, write
$\Omega=\overline F$, and let $R$ be the pairs of roots and coroots of a reduced
root datum $P$ on the geometric character and cocharacter lattices of $S$ with
their natural pairing. If the diagonal Galois action preserves $R$, then there
are a quasi-split group $H$ over $F$ and a maximal torus embedding
$i:S\to H$ whose geometric pairs are exactly $R$.

## The action and the quasi-split group

`TorusRealization.exists_action` constructs an action $\rho$ on $P$. The image
of each pair specifies its new index uniquely, since the root map is injective.
This gives a permutation by finiteness. In `RootPairing.Equiv` the coweight map
is contravariant, so the map for $\sigma$ on that side uses $\sigma^{-1}$.
Galois invariance of the pairing gives the transpose identity. Equality on the
character lattice determines a datum automorphism, hence also proves the action
laws. In `finite_action` we take a finite Galois splitting field $L$ of $S$
inside $\Omega$. Its fixing subgroup acts trivially on characters, so the whole
action factors through $\operatorname{Gal}(L/F)$.

`exists_model` chooses a base and the corresponding pinned split Chevalley
group over $L$. We transport the action to the root datum of this pinning and
project to automorphisms preserving its base. `descend_projection` applies
pinned Galois descent with this projected action. This is the construction via
the pinned section discussed by B. Conrad, *Reductive group schemes* (2014),
§7.2, p. 256 (`conrad-2014-reductive-group-schemes`). It gives a quasi-split
$H$ and an $F$-torus $U$ in it with inclusion $t$. Lifting the pinning data to
$\Omega$ gives an identification $a$ from $P$ to the geometric root datum of
$(H,U)$. Write $g_U$ for the ordinary action on that datum. The based
projection changes the transported action by a Weyl element. The projected
action corresponds to the star action, which in turn agrees with $g_U$ modulo
the Weyl group. Combining these two comparisons gives

$$w_\sigma = a\rho(\sigma)a^{-1} g_U(\sigma)^{-1}\in W(H_\Omega,U_\Omega).$$

## From a Weyl element to an embedding over the base field

`exists_torus_iso` realizes the character part of $a$ by a geometric
isomorphism $\varphi:S_\Omega\simeq U_\Omega$ with
$a(\chi)=\chi\circ\varphi^{-1}$. For each $\sigma$,
`conjugate_embedding` takes a normalizer representative $n$ of $w_\sigma$
inducing $\theta$ on $U_\Omega$. On characters $w_\sigma$ is pullback by
$\theta^{-1}$. Testing against the characters $g_U(\sigma)\chi$ shows
$\theta^{-1}\circ\varphi={}^\sigma\!\varphi$. Indeed, after pullback by the
left side the character becomes $\varphi^* w_\sigma g_U(\sigma)\chi$, equal
to $\sigma(\varphi^*\chi)$ by the formula for $w_\sigma$. This is also the
pullback by the right side. The characters separate morphisms to the split
torus. Evaluating the identity using `transport_points`, the embedding
$j=t_\Omega\circ\varphi$ satisfies

$$j(\sigma y)=n\,\sigma(j(y))\,n^{-1}$$

for every geometric point $y$, with the same $n$ for all $y$.

`TorusRealizationDescent` supplies `descend_embedding`, the rationality step
corresponding to R. E. Kottwitz, *Rational conjugacy classes in reductive
groups*, Duke Math. J. 49 (1982), Lemma 2.1 and Corollary 2.2, pp. 787–788
(`kottwitz-1982-rational-conjugacy-classes`). Its conclusion gives a morphism
$i$ over $F$ with $i_\Omega=e\circ j$ for a geometric automorphism $e$ of
$H_\Omega$.

Maximality over $\Omega$ is preserved under both isomorphisms.
`maximal_of_geometric` reflects closedness by faithfully flat descent on affine
schemes and then reflects maximality. This applies both to $t$ and to $i$.
`IsRootDatumOf.precomp_torusIso` transports the root datum along $\varphi$
using the character identity above, and `IsRootDatumOf.comp_iso` transports
it through $e$. Finally `WeylComparison.mem_pairs_iff` identifies membership
in the geometric pairs of $i$ with being the pair of some index of $P$. This
gives equality with $R$ on the original lattices of $S$.
