# The regular term on the full adelic orbit

For a regular rational point \(d\), write \(B\) for its full adelic
twisted centralizer and \(C\) for its norm-one part. Let \(N\) be the
kernel of the flag heights in \(C\). With the quotient measures of
`FullMeasures` and `FlagVolume`, `FlagMeasures.fullOrbital` is
\[
   j\,\operatorname{vol}(\Delta\backslash N)
   \int_{B\backslash G(\mathbb A)}
         \mathrm{fullOrbitalFunction}(y)\,d[y].
\]
Here \(\Delta\) is the rational centralizer in \(C\), and \(j\) is
`jacobian θ` on the moving split quotient. The integrand includes
the height weight and the fixed central average. It vanishes if
the character is nontrivial on \(B\).

`integrated_regularFullOrbital` assumes the based action transports the
root data as in `Transports`, the twist fixes the specified pair and
satisfies `SplitRegular`, and the continuous circle character is trivial
on the rational points and on the positive split centre. Deep in the
chamber, the full orbital integrand is absolutely integrable and the
displayed expression equals the integrated regular class polynomial
for every test in `tests F G`. The depth is uniform in the character,
regular point, compatible measures and test. `fullOrbital_continues`
therefore identifies the polynomial continuation at all parameters,
with degree bounded by the number of orbits of the based permutation.

The proof first uses flag reduction and weighted descent to obtain
absolute convergence on the norm-one orbit for any continuous compactly
supported function. This applies to \(|f|\). In the coordinates of
`fullOrbitProduct`, the integral of the norm over a moving central
fibre is bounded by \(j^{-1}\) times the norm of the norm-one height
integrand for \(|f|\). This proves integrability on the product.
Fubini and `integral_movingAverage` then give the norm-one orbital
integral with a factor \(j^{-1}\), cancelled by the displayed \(j\).
The last step uses `integrated_regularHeightOrbital`.

This is a comparison of two orbital expressions for a regular class.
It retains the flag height weight before expansion into Levi terms.
