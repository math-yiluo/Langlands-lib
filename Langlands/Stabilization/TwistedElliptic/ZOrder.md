# Transport of the localization order across a z-extension

Write $1\to Z\xrightarrow{i}H\xrightarrow{p}G\to 1$ for a z-extension
over a number field $F$. The projection induces equivalences
`zExtensionHasseEquiv` on the Hasse kernels of torsors and
`zExtensionShaEquiv` on the adelically trivial Galois classes, both from
$H$ to $G$. The latter equivalence has forward map `ShaOne.map p` by
`zExtensionShaEquiv_apply`. Together with the dual-centre comparison
in `ZCentreOrder`, this proves

$$
\operatorname{HasShaOrder}(G)\quad\Longleftrightarrow\quad
\operatorname{HasShaOrder}(H)
$$

in `shaOrder_iff_zExtension`.

## Proof

First work over a field with the cover given by its algebraic closure.
If $\xi$ and $\zeta$ have the same projection, their pointwise difference
$\delta_{ab}=\zeta_{ab}\xi_{ab}^{-1}$ lies in $i(Z)$. Centrality allows
$\delta_{bc}$ to commute past $\xi_{ab}^{-1}$, giving the cocycle equation
$\delta_{ac}=\delta_{ab}\delta_{bc}$. The closed inclusion $i$ lifts this
cocycle to $Z$. Since $Z$ is induced, `Cocycle.isTrivial_of_isInducedTorus`
gives a trivializing cochain. Its inverse in $H$ twists $\xi$ to $\zeta$.
If the projections are cohomologous, lift the comparing cochain through
$p$ over the algebraic closure and twist first. These two steps prove
`cohomologous_of_zExtension` and hence injectivity on Hasse kernels.

For surjectivity over a number field, `HasseFinite.zExtensionFactorization`
produces a central isogeny factoring through the given projection, as
required by `HasseFinite.surjective_zExtension`. Finally
`ShaOne.hasseEquiv` and `ShaOne.toHasse_map` transfer this bijection to
the adelically trivial classes and identify the map. Equality of orders
then transports by these equivalences on the two sides.
