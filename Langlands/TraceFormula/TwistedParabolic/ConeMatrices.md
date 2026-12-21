# Subset matrices for the two cone cutoffs

Let $E$ be a finite set. For integer data $r_I(i)$ and $w_J(i)$, the
entry of `transition r w` in row $I$ and column $J$ is
$$
  G(r,w)_{IJ}=\prod_{i\in J\setminus I} (r_I(i)-w_J(i))
$$
if $I\subseteq J$, and is zero otherwise. The intended indices $i$ are
orbits of simple roots. Root tests use the lower endpoint $I$ and weight
tests use the upper endpoint $J$. The formula separates the finite
algebra of the cone identity from the properties of the root system.

Write $A(r)=G(r,0)$ for `primal` and $B(w)=G(0,w)$ for `signedDual`.
The latter includes the sign $(-1)^{|J\setminus I|}$.
`primal_mul_signedDual` proves $A(r)B(w)=G(r,w)$ by expanding the product.
The indices taking the first summand form a subset $S$ of $J\setminus I$.
The intermediate subset in the matrix product is $I\cup S$.

`Agreement r w` means that for each strict inclusion $I\subsetneq J$
there is an $i\in J\setminus I$ where $r_I(i)=w_J(i)$. Under this
hypothesis every off-diagonal product vanishes, and the empty product on
the diagonal gives $A(r)B(w)=1$. The reverse equality follows since the
matrices are finite and square over the integers. `inversion` then gives
$B(w)G(r,w')=B(w')$. Likewise `composition` gives
$G(r,w')G(r',w'')=G(r,w'')$ when the intermediate data $r',w'$ agree
in the stated sense. Neither identity requires agreement of tests taken
at different heights.
