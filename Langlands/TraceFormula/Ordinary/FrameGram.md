# Signed tangent bases and the Cartan Gram matrix

The ordinary radius uses a Cartan basis in which all roots are real.
`CartanFrame.killingGram` is the matrix of the Killing form on that basis.
The following calculations derive sufficient conditions for the Casimir
bound in `Ordinary.MainRadius`.

For a basis vector $h_i$, every nonzero weight space is contained in a
real eigenspace of $\operatorname{ad}(h_i)$. The split Cartan hypothesis
makes their sum the full Lie algebra. Since the Cartan is abelian, these
endomorphisms commute. `CartanCasimir.trace_posSemidef` then proves that
$\big(\operatorname{tr}(\operatorname{ad}(h_i)\operatorname{ad}(h_j))\big)_{ij}$
is positive semidefinite. This argument includes the zero weight.
`gram_posSemidef_of_killing_add` also permits the addition of a Gram matrix
$W^tW$ with real entries in $W$, for instance from real character values
on central directions. Root reality by itself gives no such values there.

Suppose an invariant symmetric form pairs the complexification of a real
tangent basis diagonally, with entries $-1$ on $J$ and $1$ elsewhere.
Expanding in the basis proves nondegeneracy. Its dual basis consists of the
same vectors multiplied by these signs, so `LieCasimir.casimir_eq_sum`
and `SignedCartanCasimir.sum_signed_eq` identify the Casimir with the
ordinary signed squares. `HasRadiusCasimir.of_signedBasis` applies
`CartanCasimir.ofInvariant` and `nonnegative_of_gram` to this identity.
`HasRadiusCasimir.of_killing` specializes the result to the Killing form.
It assumes the signed basis exists, which excludes a nonzero centre for
this specialization. Adaptation to a compact subgroup is a separate
condition on the tangent basis.
