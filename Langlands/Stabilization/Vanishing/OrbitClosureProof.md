# Proof of finite enlargement

The theorem `orbitClosure` proves `OrbitClosureStatement` of the module
`Langlands.Stabilization.Vanishing.OrbitClosure`: the finite support enlargement
used for the cancellation in (9.4) of Arthur, *A stable trace formula I. General
expansions*, §9.

`orbitClosure` pulls the range of
$$
(s,q)\longmapsto \operatorname{pos}(s)\prod_i\operatorname{shift}_i(q_i)
$$
back along `pos`. The domain is the product of `S` with the finite
dependent product of the `Q i`. Injectivity of `pos` gives a finite
preimage; this is the set `U`. Taking every $q_i$ to be the identity includes `S`. To translate
by an element of `Q i`, multiply $q$ by `Pi.mulSingle` at $i$. The
homomorphism laws and commutativity in the target give the new position.

`Finset.sum_subset` now extends the sum from `S` to `U` without changing it,
since `f` vanishes off `S`. Substitute
the splitting identity, distribute multiplication over each inner sum,
and apply `Finset.sum_comm`.
