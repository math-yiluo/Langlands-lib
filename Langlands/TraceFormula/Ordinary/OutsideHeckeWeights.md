# Hecke character factorizations of adjoint weights

Fix a number field, a Hecke spectrum, a finite set \(V\) containing the bad
places, and a Satake family \(p\) outside \(V\). For a weight \(A\), write
\(D_v\) for the adjoint Euler polynomial evaluated on \(p_v\).
`Satake.HeckeFactorization A p` requires two finite lists of global Hecke
characters \(\chi_i,\xi_j\) with

\[
 \prod_i D_{\chi_i,v}(X)=D_v(X)\prod_j D_{\xi_j,v}(X)
 \qquad(v\notin V).
\]

Here \(D_{\chi,v}\) is the denominator in `Hecke.block`, equal to \(1\)
at ramified places and \(1-\chi_v(\varpi_v)X\) elsewhere. Empty products
are allowed. The lists are independent of the place.

`Hecke.familyL` combines the partial functions for one list at the common
twist scale of the weight. Its finite order follows from `Hecke.finiteOrder`
and closure under finite products. `HeckeFactorization.hasL` takes the
quotient of the two functions. The polynomial identity and equality of
the residue norms give the desired Euler product by
`HasEulerProduct.quotient`. This quotient still has finite order.
`Satake.finiteOrder_of_hecke` combines such witnesses for the specified
finite set of weights, using a fixed partial function on unused indices.

`Satake.CharacterLine A p χ` instead specifies an unramified character at
each retained place and a representative of \(p_v\) acting on the
one-dimensional adjoint weight space by the scalar \(\chi_v(\varpi_v)\).
The character \(\chi\) is global. The determinant of \(1-z a\) on a line
is \(1-za\), so `CharacterLine.block_eq` identifies the whole Euler block
with `Hecke.block`. `CharacterLine.hasL` then uses the given partial Hecke
function directly, and `Satake.finiteOrder_of_lines` handles a finite set
of such weights.

These are sufficient local criteria for using the coefficient and growth
theorems of `OutsideCoefficient` in the setting of Arthur, *A stable trace
formula I*, §3, (3.7)–(3.10) and Lemma 3.2. Their derivation uses the
determinant formula `LocalFactor.eulerPolynomial_eval` and the analytic
estimates of `OutsideHeckeOrder` and `OutsideQuotient`. The module assumes
the respective local identifications.
