# Chamber products supported on selected roots

In the outside coefficient of Arthur, *A stable trace formula I*, §3,
(3.7)–(3.10), the chamber geometry and the determinant factors play different
roles. The former uses all roots in a reference chamber $P$. The latter can be
formed from distinct weight spaces indexed by a subset $S\subseteq P$. The
following reduction is internal to the matrix adjoint model.

`Satake.onSubset D hS` takes the tests at $S$. `Satake.supported D S` gives
tests on $P$ by using `Weight.onLevi` at the remaining indices. `extendByOne`
keeps the partial products on $S$, uses the unit product at the prescribed
scale on $P\setminus S$, and uses scale one for unused entries outside $P$.
`Products.supported` and `FiniteOrder.supported` follow by cases from
`hasL_onLevi` and `PartialL.order_unitProduct`.

For any finite $T$, `value_extendByOne` identifies the selected chamber
product over $P\cap T$ with the product over $S\cap T$. Both the unit and
its reflected value are one, so the equality holds even at singular parameters
with the chosen point values. `family_extendByOne` uses `PartialL.reflect_ratio`
to express the conjugate ratios by reflected products. Applying the equality
at both arguments of the half shift removes the extra factors.

`Satake.supported_limit` applies `partial_limit` with $T$ the Levi subsystem.
The unit product has full regular domain. Thus the limit formula uses only
regularity for the relevant roots of $S$. The chamber sum, its denominators
and the approach filter still use the entire subsystem. This result uses
reflected functions for the opposite directions. Their identification with
inverse-weight Euler products requires separate hypotheses, as in
`Satake.Products.inverse`. No assumption here makes $S$ a transversal.
