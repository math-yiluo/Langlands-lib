# Translation of outside coefficients

This module derives the dependence on the choice of imaginary twist in
the outside coefficients of Arthur, *A stable trace formula I. General
expansions*, §3, (3.7)–(3.10). The input for `Satake.r_translate` is a
pair of Satake families \(p,q\) with the same weights. For each positive
root \(\beta\), write \(k_\beta\) for the scale of the weight and
\(u_\beta\) for `coord a u β`. The hypothesis `TranslatedFactors` says
that the local factor for \(q\) at \(z\) equals that for \(p\) at
\(z+i k_\beta u_\beta\) at every place outside \(V\).

`PartialL.translate` precomposes the partial product with this translation
of the complex plane. The product converges to the translated value on
the same right half-plane, since the displacement has zero real part.
Meromorphicity and a nonzero germ are preserved. Translating the numerator
and denominator in a finite order presentation preserves their growth
bounds by the affine substitution lemma. The inverse translation transports
analyticity back to the original function wherever the translated function
is analytic. This proves `PartialL.FiniteOrder.translate` and yields
`Satake.FiniteOrder.translate` without an independent continuation for \(q\).

Translation of the complex variable adds \(u_\beta\) to the real argument
of the ratio. The normalized phase agrees with the quotient of opposite
ratios on punctured neighborhoods. Translation carries these neighborhoods
to punctured neighborhoods, so the continuous phases agree by uniqueness
of limits even at singular points. Differentiating the equality translates
the logarithmic slope with no extra factor.

Every root in a product contributing to the coefficient at \(L\) lies in
the subsystem for \(L\). By `coord_project`, projecting \(u\) onto
\(a\cap L^\perp\) preserves every such coordinate. Substituting the shifted
slopes in the finite polynomial and using independence of the choice of
continuation gives

\[
r^L(q,x)=r^L(p,x+\operatorname{proj}_{a\cap L^\perp}u).
\]
