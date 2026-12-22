# The geometric character of an elliptic endoscopic pair

Labesse, *Stable twisted trace formula* (2004), §IV.3, p. 516, obtains a
character on the cocharacters of the torus $U=T_{\rm sc}^{\theta^*}$ by
pulling back the endoscopic character $\kappa^*$. The construction uses
ellipticity exactly where it identifies the whole coinvariant group with
Tate cohomology in degree $-1$. Indeed, the norm from coinvariants lands in
the invariant cocharacters, which vanish for an anisotropic torus.

## The duality statement

`GeometricCharacterStatement` is the anisotropic case of global
Tate–Nakayama duality used here. For each anisotropic torus $U$ over a
number field $F$, `Adelic.Tate U` asserts finiteness of the Galois
coinvariants of $X_*(U)$ and existence and uniqueness of a normalized
isomorphism
$$
 X_*(U)_{\Gamma_F}\longrightarrow
 H^1_{\rm cont}(\Gamma_F,U(\overline{\mathbb A}_F)/U(\bar F)).
$$
`Adelic.First` uses locally constant cocycles for the discrete coefficient
module. The coefficients and the Galois action come from `AdelicCohomology`.

`Adelic.TateImage` specifies the graph after precomposition with the
coinvariant projection. The formula uses the same arithmetic convention as
`Langlands.Stabilization.Elliptic.AdelicTorusDuality`, with the field in
an arbitrary universe. Over a finite Galois splitting field $E/F$ with group
$\Delta$, take a norm-zero cocharacter $x$ extending to the given geometric
cocharacter and lift a cocycle representing the global fundamental class
to ideles $b(g,t)$. The class must be represented by the inflation of
$$
 g\longmapsto \prod_{t\in\Delta}(gt\cdot x)(b(g,t)).
$$
`ideleValue` uses the adelic tensor isomorphism, extends along $E\to\bar F$,
and passes to the quotient by diagonal points. `fundamentalClasses` uses
`fundamentalClass_exists` with the arithmetic local invariants of
`localRelativeClassFormation`. The graph condition allows any such witnesses.
The duality statement itself remains an explicit hypothesis of the character
construction.

## Passage to the three-torus complex

The module proves `CoeffComplex.fromH1` for any equivariant homomorphism
$j$ into the middle term killed by the second differential. A continuous
cocycle $z$ gives the total cocycle $(1,jz,1)$. Changing by a coboundary
of $a$ multiplies this triple by the total boundary of $(1,j(a))$.
This proves independence of the chosen representative. Multiplication
of representatives gives the homomorphism law.

For the inclusion $j:U\to T_{\rm sc}$, `r_twist` proves equivariance of
$r:T_{\rm sc}\to T$ with respect to the twist by cancelling the inclusion
of $T$ in the ambient group. Hence $rj$ is fixed. The difference map
$1-\theta^*$ kills its image, and the closed immersion of $V$ in $T$ gives
`fixed_zero`. Passing to adelic classes gives `classMap_zero`, so
`fromFixed` maps the above first cohomology to the degree-zero
hypercohomology of the torus resolution. Only the map is needed here.

Given the stated duality, `restrictCharacter` pulls characters back along
this map, the normalized isomorphism and the coinvariant projection. The
result is Galois invariant and takes values in $\mathbb C^\times$ by the
canonical inclusion of the circle. `restrictCharacter_apply` evaluates it
on any cocharacter with a specified Tate image. `card_pos` and
`restrictCharacter_pow` give a positive annihilating exponent equal to the
order of the coinvariants. `EndoscopicPair.kappaBar` applies this construction
to the character of the pair.
