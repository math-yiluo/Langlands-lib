# Radius distributions on the norm-one Hecke space

Arthur, *A Stable Trace Formula I*, §3, p. 36, defines the terms of (3.1)
by grouping the cuspidal labels in (2.1) by the height of their
archimedean infinitesimal character. The central projection on p. 25 is
then applied to each term. This module implements these operations in
`Ordinary.TestCompacts` for a given family of linear forms on the
norm-one restrictions of adelic Hecke tests.

For a smooth affine group over a number field, `ν` associates to each
label χ an infinitesimal character on the complexified archimedean Lie
algebra. `radiusFibre` uses `infinitesimalRadius` with the given Cartan
frame, hence the Euclidean norm of the imaginary part in its coordinates.
For `f : D.normOne`,

\[
  \mathrm{radiusJ}(t,f)=\sum_{\chi:\,\|\operatorname{Im}\nu_\chi\|=t} J_\chi(f).
\]

Negative radii have empty fibres. The Lean sum uses `tsum`, whose value
outside summability is zero. To bundle the sum as `radiusJLinear` it
suffices to have summability on the indicated fibre for every test.
`radiusJ_congr` carries equalities on all labels through this sum.
`hasSum_radiusJ` groups the original sum over labels when it converges
unconditionally to `T.normOneJ`, the ordinary geometric truncation value.
There is no integration over induction parameters in this regrouping.

Write \(Z_1=Z_0\cap G(\mathbb A)^1\), let Γ be a subgroup of \(Z_1\)
(intended to be the image of the rational central points), and use the
specified quotient measure. `centralTranslate` acts by \(f_z(x)=f(zx)\).
On a chosen lift `f`, `projectedJAt` is

\[
  \int_{\Gamma\backslash Z_1} \mathrm{radiusJ}(t,f_z)\,\zeta(z)\,dq.
\]

The definition uses the same representatives as `Truncation.Data.projectedJ`.
`hasSum_projectedJAt` proves that the outer sum converges unconditionally
(and hence absolutely in ℂ) to that geometric average. Its hypotheses are
compactness of the quotient with finite Borel measure, continuity and
triviality on Γ of the restricting character, periodicity of the radius
terms, and a continuous realization of the test orbit in a barrelled
real vector space. On that space the radius and total values on the orbit
must be given by continuous linear forms whose series converges pointwise
to the total on the entire space. `CentralProjection.hasSum_average` then
gives the exchange with the quotient integral by uniform convergence.
This argument only needs the outer series over radii. It makes no claim
of absolute convergence of the double spectral expansion.

The cuspidal family, its spectral identities and the topological realization
are inputs. The module does not establish independence of the norm-one
lift of a centrally equivariant test.
