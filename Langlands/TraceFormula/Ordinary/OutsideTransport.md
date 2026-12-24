# Matching twisted Satake factors at two parameters

This is a derived criterion for the equality of two outside coefficients
in the spectral regrouping of Arthur, *A stable trace formula I. General
expansions*, §3, (3.7)–(3.10) and (3.12). It allows two Hecke spectra
over the same field with the same set \(V\) of omitted finite places.

Let a linear isometry \(\phi\) carry the source root set, the spaces
\(a,L\), and the chosen positive roots to their target counterparts.
Write \(s_\beta=\operatorname{coord}_a(x,\beta)\) and
\(t_{\phi\beta}=\operatorname{coord}_{a'}(y,\phi\beta)\).
`Satake.MatchesAt` requires equal scales \(k_\beta\) on corresponding
weights and the identities

\[
 B'_{\phi\beta,v}(z+i k_\beta t_{\phi\beta})
   = B_{\beta,v}(z+i k_\beta s_\beta)
\]

for every \(v\notin V\) and \(z\in\mathbb C\), with \(B,B'\) the respective
local Euler factors. The two parameters can be chosen independently
subject to this condition.

`Isometry.shift` transports the partial products by translating the complex
argument by \(i k_\beta(s_\beta-t_{\phi\beta})\). The adjoint of \(\phi\)
recovers \(\beta\) on its image. `Satake.Products.transport` proves the
Euler product identity for these translates on the original half-plane
by subtracting the target shift in the local identity. Finite order for
the target follows from the corresponding source property.

`Isometry.shift_coefficient` absorbs each parameter into the respective
partial products, leaving both polynomials evaluated at zero. At each
root the target translation adds \(t_{\phi\beta}\) back to the difference,
so the two logarithmic slopes agree by `PartialL.FiniteOrder.phaseSlope_translate`.
`Isometry.polynomial_map` gives equality of the polynomials. Finally
`Satake.r_transport` uses independence of the target continuation. The
result includes singular parameters and requires the local factor identities
as input.
