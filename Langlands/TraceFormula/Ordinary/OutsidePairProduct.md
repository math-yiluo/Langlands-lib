# Ordered Euler factors on the intersection of dual radicals

This module derives the determinant interpretation of the ordered product used
in Arthur, *A stable trace formula I*, §3, p. 42, in the matrix adjoint model.
`Satake.RadicalPair` supplies two closed matrix subgroups at one outside place
and their **individual** Lie algebra decompositions. The first uses the signs
of the radical of $P$, the second those of the opposite radical of $Q$.
The subgroups are inputs. For the application they must be identified with
the corresponding dual radicals.

`RadicalPair.lie` assumes the signed central characters are distinct. It uses
`Adjoint.matrixLie_inf` for the intersection of the subgroups and
`Satake.span_intersection` for the corresponding weight spaces. The result is
the span indexed by `Chamber.pairIndices W A Q P`. `RadicalPair.rho` acts on
this intersection Lie algebra by the matrix adjoint action of a Frobenius lift
multiplied by the fixed central twist. `rho_apply` gives the action on matrices.

At an imaginary parameter, negating the scale in the Euler argument gives its
reciprocal. Thus `CentralTwist.signed` extends one simultaneous central twist to
both signs and to any subset of the signed indices. `Satake.Products.pair`
uses unitarity and star compatibility for `Products.signed`, then applies
`Products.onSubspace` to the intersection. It proves `HasPartialL` for
`Chamber.pairL` with Euler polynomial at each outside place given by `rho`.
It requires partial products for the original weights, a matching Frobenius
lift, and the simultaneous twist at the indicated parameter. It assumes no
Euler product on the intersection.
