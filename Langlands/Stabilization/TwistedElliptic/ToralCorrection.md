# Extending the first correction to the ambient torus

`TorusResolution.ToralCorrectionStatement` concerns two torus resolutions over a
number field, an alignment `A` of them, a correction `B`, and a transport `φ`
on the complexes of adelic classes induced by `A` and `B`.

Write `T` for the ambient torus of the first resolution, `r` for the map from
its covering torus and `v` for its quotient. The statement asserts that
there is a `CoeffComplex.Transport.ToralExtension` for `φ` with coefficient
group the adelic classes of `T`, with their Galois action and the maps on
classes induced by `r` and `v`. On a class represented by `x` its component
at `σ` must be represented by `B.Z σ` evaluated at `σ x`. In particular it is
locally constant in `σ` for fixed class, restricts along `r` to `φ.U`, and satisfies

\[
 \sigma Z_\tau(t)=\frac{Z_{\sigma\tau}(t)}
 {\varphi.W_{\sigma,\tau}(v(t))\, Z_\sigma(\tau t)}.
\]

Here `Z` includes the action on its input. The formula is needed to apply
`ToralExtension.Matches.onH0` before eliminating the stable torus in a
comparison of representatives. This is an internal step in the comparison of
special points in `SpecialData.Compatible`, derived from the model of
comparison in `RationalTransport` and the cochain calculation in
`ToralFactorTransfer`.
