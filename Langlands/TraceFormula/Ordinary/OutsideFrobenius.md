# A common half-plane for all adjoint weights

Arthur, *A stable trace formula I. General expansions*, §3, (3.7)–(3.10), uses partial $L$-functions outside a finite set of places. The following sufficient condition for their initial Euler products depends only on the underlying Satake family.

`Satake.Moderate p n k` requires that at each remaining finite place the ambient matrices have size at most $n$ and some Frobenius representative $g$ of the prescribed class satisfies $\|g\|\,\|g^{-1}\|\le q_v^k$ in the matrix operator norm. Enlarging the omitted set preserves this bound. The condition allows the representative to depend on the place.

For an eigenmatrix $X\ne0$ of an adjoint test, take norms in $gXg^{-1}=zX$ and cancel $\|X\|$ to bound $|z|$. Each test space embeds in a matrix space of dimension at most $n^2$. Factoring the Euler polynomial for the chosen representative and using conjugacy invariance now gives `Moderate.spectrum` for every weight. By `OutsideConvergence`, `Moderate.converges` proves that the product `Satake.product D p` converges to a nonzero value whenever $\Re(s)>1+k$. `Moderate.hasEulerProduct` packages this conclusion for use with partial $L$-functions. Neither the representative bound for a given automorphic family nor continuation beyond this half-plane is assumed to follow from convergence.
