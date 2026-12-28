# Evaluation of the connected-side sum

`WeylDisplacement.connected_sum` evaluates `WeylExchange.sum G r R` when
$R$ represents the relevant classes in $H=G^0$, for the centralizer
comparison in Arthur, *Unipotent Automorphic Representations: Global
Motivation*, §8. The parity criterion here is derived directly from the
finite sums. Write $T$ for the chosen maximal torus, $W_H=N_H(T)/T$, and
$\eta$ for the product of the positive members of opposite root pairs.

If $\eta$ is trivial on $T[2]$, the answer is

$$
\frac1{|W_H|}\sum_{\substack{w\in(N_G(T)\cap Hr)/T\\\det(w-1)\ne0}}
\epsilon_P(w).
$$

Otherwise the answer is zero. This evaluates the side indexed by classes
in $H$ for any component $Hr$.

The relation `Move` means $w^{-1}zw=vz$ in torus coordinates. Applying all
characters identifies it with the map dual to $w-1$ on the lattice. For
$\det(w-1)\ne0$, `TorusLattice.image_full` gives a preimage for every $v$,
and `TorusLattice.kernel_card` counts $|T^w|=|\det(w-1)|$. Every $t\in T^w$
has a square root $z$ with displacement $v\in T[2]$. By `RootParity.weyl`
the sign for the centralizer of $t$ is $\epsilon_P(w)\eta(v)$.

If $\eta$ is trivial on $T[2]$, the sum over $T^w$ cancels the determinant
denominator in `WeylTorusSum.fixedWeight`. Otherwise choose $v\in T[2]$
with $\eta(v)\ne1$ and a preimage $z$. Translation by $z^2$ permutes
$T^w$ and multiplies its sign sum by $\eta(v)$, so the sum vanishes.
`value` combines these two cases with the zero contribution of singular
elements. Substitution in `WeylTorusSum.fixed_sum` gives the result.
