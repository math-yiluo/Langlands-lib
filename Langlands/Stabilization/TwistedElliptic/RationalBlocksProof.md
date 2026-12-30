# Regrouping the rational elliptic trace by stable classes

`rationalBlocks` proves [`RationalBlocksStatement`](RationalBlocks.md), the
first regrouping in the proof of Labesse (2004), Theorem V.2.1, p. 525.

Apply [`ellipticFiniteness`](EllipticFinitenessProof.md) to the compact
topological support of the test function. Only finitely many rational
representatives have a twisted conjugate that meets this support after
translation by the positive twisted centre. For every other representative
the integrand vanishes throughout the central average and the orbital
integral is zero. This gives finite support and hence summability of the
rational terms, as proved by `rationalSummability_of_finiteness`.

Now apply [`rationalBlocks_of_summability`](RationalSummability.md).
For the given class map \(r\), each rational representative \(q\) has
exactly \(j(q)>0\) preimages. At a preimage \((p,k)\) the stable index
satisfies \(\widetilde\iota_G(p)=\iota_G(q)j(q)\). Thus the stable term
is the rational term at \(q\) divided by \(j(q)\). Summing these shares
over the fibre recovers the original term, and the same cancellation
holds for their norms. The family on the disjoint union of the pointed
kernels therefore has the original rational sum.

For fixed \(p\), restricting this summable family to its kernel and
removing the constant nonzero divisor \(\widetilde\iota_G(p)\) gives
summability of `kernelTerm`. Dividing the inner sum by the same index
gives `rationalBlock`. `HasSum.sigma` then yields summability of the
blocks over the stable representatives and equality of their sum with
the rational sum. Multiplying by the Jacobian gives the elliptic trace.
