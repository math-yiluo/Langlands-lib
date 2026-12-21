# The diagonal kernel of the split torus

For a number field \(F\), put \(T=\mathbb G_m\), \(D=T(\mathbb A_F)^1\),
\(\Lambda=T(F)\subset D\) and \(Q=D/\Lambda\). These are `normOneIdeles F`,
`normOnePrincipal F` and `NormOneIdeleClasses F` in the global idèle model.
Take the trivial auxiliary central datum \(Z=1\). A test `f : Test F` is a
compactly supported continuous complex function on \(D\).

For a Haar measure \(\mu\) on \(Q\), the geometric calculation is
\[
 \int_Q \sum_{\gamma\in\Lambda} f(x^{-1}\gamma x)\,d\mu(x)
   =\sum_{\gamma\in\Lambda,\ f(\gamma)\ne0} \mu(Q) f(\gamma).
\]
This is the direct calculation with the rational kernel for the torus,
which has no proper parabolics. Its organization into rational contributions
and then coordinates of distributions is motivated by J. Arthur,
*A stable trace formula I. General expansions*, §§1–2, especially (2.5),
(2.7) and Proposition 2.2, (2.9). The calculation here uses the entire
norm-one group and does not require the general geometric expansion.

## Finiteness and integration

`finite_support` maps the compact topological support of \(f\) to the
adèles by forgetting the inverse and the norm condition. Its preimage in
the closed subgroup of principal adèles is compact and hence finite by
discreteness. The principal idèles with nonzero test value inject into
this finite set.

`summand` evaluates the conjugate using `x.out`. Commutativity makes it
equal to \(f(\gamma)\) independently of the representative (`summand_eq`).
Thus the `tsum` in `diagonal` is constant on the quotient. Compactness of
\(Q\) implies integrability for Haar measure (`diagonal_integrable`) and
strict positivity of the real volume (`volume_pos`).

`orbitalTerm μ γ` integrates one summand. `orbitalTerm_apply` computes it
by integration of a constant. `integral_diagonal` reduces the series to
the finite support and distributes the scalar volume across that sum.
These two identities use Lean's total integral and `μ.real Set.univ`
for any Borel measure. Their interpretation as ordinary finite integrals
uses finiteness of the measure, in particular for Haar measure here.

## Coordinates in a distribution space

Let \(E:H\to C_c(D,\mathbb C)\) be a complex linear map, \(U\) a subspace
of the algebraic dual of \(H\), and \(A\) a basis of \(U\) indexed by
\(\Gamma\). Write \(\ell_\gamma(h)=E(h)(\gamma)\) (`evalAt`). Given a
proof that \(\ell_\gamma\in U\), `fibreCoefficient μ A E γ` applied to
this proof gives the finitely supported vector
\[
       A.\mathrm{repr}\bigl(\mu(Q)\ell_\gamma\bigr).
\]
`fibreCoefficient_apply` moves the scalar outside each coordinate by
linearity. `fibreCoefficient_reconstruct` applies the inverse basis map
and checks on every test that the resulting functional is
`(orbitalTerm μ γ).comp E`.

This is one rational contribution. An extension by unramified units and
membership of its evaluation in a particular distribution fibre must be
supplied for such an application. No grouping of rational classes into
local classes, normalization of \(\mu\), or Weyl factor from an ambient
group containing \(T\) as a Levi is included.
