# The critical weights on actual components

Arthur, *The Endoscopic Classification of Representations*, §5.2,
pp. 264–266, (5.2.7)–(5.2.8) and the ensuing remark, and pp. 266–268,
(5.2.10)–(5.2.14), uses the product of the global endoscopic factor,
the lift coefficient of §4.3, p. 189, (4.3.5), and the Weyl coefficient.
Mok, *Endoscopic Classification of Representations of Quasi-Split
Unitary Groups*, arXiv:1206.0882v5, §6.2, pp. 160–163, (6.2.1)–(6.2.2)
and (6.2.6)–(6.2.14), computes its unitary specialization.

`HasBarredWeight` states the pointwise identity on the component group
of the parameter in the embedded datum. It uses the actual image $H$
of `stabilizingLifts` in the outer automorphism group, the component
order $|\mathcal S_\psi|$, and the rational `iPsi` evaluated after
`barredEquiv`. The product is $c$ on `ellipticSet` and zero off it.
The statement concerns the coefficients before summation against forms.

`BarredWeightsStatement` combines the comparison, matrix and arithmetic
results indicated in its hypotheses. The plane hypotheses give
$$
 c=\frac{1}{2|H||\mathcal S_\psi|}\frac{1}{2^q}>0,
$$
where $q$ counts the double blocks. This computation applies also outside
the range $r>1$ of the global identity. In Mok's labels with trivial
outer group the result is $2^{-(q+r-t+1)}$, with $t=0$ for $q=r$ and
$t=1$ otherwise.

For a single plane, the determinant constraint permits a reflection
when the dimension of the constituent is even or there is no special
orthogonal constraint. The scalar sign has trivial determinant on the
plane. Thus there are two components and exactly one elliptic class in
the component group. For the connected rank-one companion there is only
one component, and it is elliptic. `InnerLifts` allows a trivial outer
group or the factorization of each stabilizing representative into a
dual element and a centralizing element. This makes $H$ trivial in the
two single-block computations. The two products are then $1/8$ and
$-1/8$ respectively, with the forms ordered alike. Moving the companion
term to the opposite side gives the positive sign in Arthur (5.2.12)
and Mok (6.2.10).
