# Finite-place weights on the quotient of a product

The pair of weights in `FiniteWeights` records the data for the
fixed-level estimates of Waldspurger, *La formule de Plancherel pour
les groupes p-adiques*, III.6, p. 271. The two-copy application follows
Arthur, *A stable trace formula III*, §6, p. 74 of the retained PDF.
We use the product estimates of `Ordinary.Products` with weights
defined directly on the quotient by the product of the two subgroups.

For topological groups $G,H$ and normal subgroups $Z,Y$,
`FiniteWeights.prodQuotient` is the isomorphism of topological groups

$$
 (G\times H)/(Z\times Y)\ \simeq\ (G/Z)\times(H/Y).
$$

Continuity in each direction follows by composition with the respective
open quotient map. In these coordinates `FiniteWeights.prod` uses
$\Xi_1(q)\Xi_2(r)$ and $\sigma_1(q)+\sigma_2(r)$. The latter is
invariant on both sides under the inverse image of the product of the
two open levels. Its sublevel at $R$ is closed and lies in the compact
set corresponding to the product of the two sublevels at $R$, since
both heights are nonnegative. The two pullback formulas hold by
evaluation on representatives.

Now assume both groups are Hausdorff, locally compact and totally
disconnected. For central subgroups and smooth unitary characters,
`finiteProduct_dense` applies `finiteHecke_denseInclusion` to the
product group with these quotient weights and the product character.
To construct `finiteTensorConj`, conjugate the second Schwartz test on
its compact open level. Its seminorms stay unchanged, and the character
is inverted. The tensor estimate `tensor_mem_centralSchwartz` gives
membership in the full product Schwartz space with character
$\zeta\times\eta^{-1}$. The value at $(x,y)$ is
$f(x)\overline{g(y)}$.
