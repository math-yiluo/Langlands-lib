# The full regular orbital integrand

Let \(d\) be the adelic image of a regular rational point, \(B\) its
full twisted centralizer, \(H\) the norm-one subgroup and \(C=B\cap H\).
Write \(Z\) for the positive split centre and \(U=Z^\theta\).
For a character \(\omega\) trivial on \(B\),
`FlagMeasures.fullOrbitalFunction` assigns to \([y]\in B\backslash G(\mathbb A)\)
the product
\[
  W_p([y])\,\omega(y)\int_U f(uy^{-1}d\theta(y))\,du .
\]
Here \(W_p\) is `fullHeightWeight`, the character-free height weight
pulled back from \(C\backslash H\). For other characters the function
is zero, in accordance with `heightWeight_fullCharacter` when the
character is trivial on \(U\).

`fullOrbitalFunction_mk` proves independence of the representative by
left invariance of the twisted conjugate and the character on the
nonzero branch. `measurable_fullOrbitalFunction` assumes continuous
\(\omega\) and \(f\). The proof first writes the height weight as a
parameter integral using `CentralizerHaar`. A continuous section and
measurability of the flag weight give a jointly measurable integrand,
and finite-dimensional coordinates give a sigma-finite parameter measure.
Measurability then descends to the norm-one and full quotients.

When \(\omega\) is trivial on \(Z\), `fullOrbitalFunction_product`
evaluates the function at the image of \(([z],[x])\) under
`fullOrbitProduct`. Its value is `heightWeight` for \(\omega\) at the
chosen representative \(x\), times \(\omega(x)\), times `movingAverage`
at \(x^{-1}d\theta(x)\) and \([z]\). This follows from the centralizer
character criterion and the central multiplier in the twisted orbit map.
