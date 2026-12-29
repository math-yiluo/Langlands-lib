# Column elimination from a compact subring

Suppose the Haar scaling factors \(v(n)\) of the natural numbers are bounded
by \(D\). The estimate of `FieldScaling` gives an additive bound with constant
\(C\). Summing in pairs bounds the scale of a sum of \(2^k\) terms of scale
at most \(D\) by \(C^kD\).

For \(v(x),v(y)\le 1\) the binomial expansion of \((x+y)^{2^k-1}\) has
exactly this form. If \(v(x+y)>1\), choose \(r\) so its \(r\)-th power
exceeds both \(C\) and \(D\), and then choose \(k\) with
\(r(k+1)<2^k-1\). This contradicts the sum bound. Thus the elements of scale
at most one form a subring, whose closure is compact by `scale_compact_bound`.
For each scalar either it or its inverse lies in that subring.

For such a compact subring \(R\), take the subgroup of matrices whose entries
and inverse entries lie in \(R\). It is compact by the closed embedding of
units into the product of the matrix space with its opposite. For a row
\((x,y)\) with both entries nonzero use the first column \((-y/x,1)\) or
\((1,-x/y)\), according to which ratio belongs to \(R\). The explicit
completions to invertible matrices have inverse entries in \(R\) as well.
The identity and the permutation matrix handle zero entries. This gives the
column property required by `GLTwoChart`.
