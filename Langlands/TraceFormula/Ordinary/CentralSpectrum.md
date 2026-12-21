# Central character selection in the cuspidal sum

This is a sufficient criterion for applying Arthur's projection in
*A Stable Trace Formula I*, pp. 24–26 and 36, to (2.1) and (3.1).
It uses a decomposition into terms with definite central character.

## Inputs

Write \(H=G(\mathbb A)^1\) and \(Z_1=Z_0\cap H\). The space
`D.normOne` is the range of restriction of adelic Hecke functions.
`CentralSeries` consists of linear forms \(J_i\) on that space indexed
by an arbitrary type \(X\), with continuous characters
\(\chi_i:Z_1\to\mathbb T\) trivial on Γ. The subgroup Γ models the
rational central image. Each term must give equal values on functions
with equal projection

\[
   P_{\chi_i} f(x) = \int_{Z_1} f(zx)\chi_i(z)\,dz \qquad (x\in H).
\]

This hypothesis is natural for expressions obtained from the integrated
action on a space with character \(\chi_i\), as in
`CentralLift.action_eq_of_project_eq`. The measure on the kernel is right
invariant. The averaging measure on \(\Gamma\backslash Z_1\) is a
right-translation invariant Borel probability measure. The requested
character ζ of \(Z_0\) is continuous and trivial on Γ.

## Projection and independence

`translate` proves that translation by a central element \(z\in Z_1\)
multiplies \(J_i\) by \(\chi_i(z)^{-1}\). Indeed, centrality moves the
translation to the argument of the projected test, where the character
law applies. Factorization and linearity give the desired scalar.
`selected` keeps the forms with \(\chi_i=\zeta|_{Z_1}\) and replaces
the others by zero. Its values depend only on `CentralFibre.project`,
since equality there is equivalent to equality after restriction to \(H\).

`average_sum` uses `CentralProjection.average_eq_tsum` to prove that the
central average of any summable subseries equals the sum of the selected
terms in that subseries. Character orthogonality uses the positive power
of ζ in the average and the inverse power from translation. Taking a
single radius fibre gives `projectedJAt_eq` and `projectedJAt_congr`.
Only summability on that fibre is needed.

If the original cuspidal series has sum `T.normOneJ` on every test,
`projectedJ_eq` identifies the average of the geometric distribution with
the sum of all selected terms. `projectedJ_congr` proves independence
of the lift. `hasSum_projectedJAt` groups the selected series by the
imaginary infinitesimal character radius, proving absolute convergence of
the resulting outer series in ℂ to the same average. It does not exchange
the refined spectral integrals with the radius sum.

Constructing the cuspidal series, proving the original trace identity and
verifying the central factorization for its terms are separate mathematical
inputs to these results.
