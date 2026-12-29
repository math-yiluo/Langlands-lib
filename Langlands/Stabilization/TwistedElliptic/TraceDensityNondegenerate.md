# Trace Gram determinants over extension fields

Let \(\rho\) be a closed matrix embedding of a connected reductive group
over a field \(k\) of characteristic zero. For any extension \(K/k\),
`tangentTrace_nondegenerate` proves nondegeneracy of the bilinear form
`tangentTrace ρ K` on the Lie kernel over \(K\). Its value on \(X,Y\)
is \(\operatorname{tr}(d\rho(X)d\rho(Y))\).
`tangentTrace_det_iff` expresses this conclusion as nonvanishing of the
trace Gram determinant in any finite basis.

The proof uses the naturality of tangent matrices. `map_gramOf_basis`
maps a determinant over \(k\) to the determinant in the basis obtained
by scalar extension. First take \(K\) to be an algebraic closure of
\(k\). The base changed group is connected reductive, and the pulled
back representation remains a closed embedding. Over that field the
torus calculation `traceRadical_eq_bot_of_isSepClosed` gives separation
on the left, and cyclicity of matrix trace gives separation on the right.
`kernelDifferential_pullAlong` identifies the two matrices of each tangent
vector under the base change equivalence. Thus the image of the original
determinant is nonzero, proving `gramOf_det_ne_zero` over \(k\).
Applying `map_gramOf_basis` again to a basis over \(k\) proves the result
over arbitrary \(K\) by injectivity of the field map.

`tangentTrace_pullAlong_nondegenerate` gives the same conclusion for
the pulled back representation of the group over \(K\). Transport the
extended basis through the inverse Lie kernel equivalence. The two
matrices of tangent vectors agree entrywise by `kernelDifferential_pullAlong`,
so their Gram determinants agree.
