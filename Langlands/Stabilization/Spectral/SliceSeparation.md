# Separation in the normalized height coordinates

`Langlands.Stabilization.Spectral.SliceSeparationStatement` concerns the coefficient at \(X=0\) of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, II, X.5.1, pp. 1205–1206. It combines `NormalizedDiscrete` with `ProperLevi.discreteTermSeparation_fourier`. The scalar inverse central determinant occurs in `Datum.test` and in its split-coordinate expression `Datum.splitTest`. No further central scalar multiplies the result.

Fix a label in a set of infinitesimal characters and away data, the level and exceptional places, a normalized datum \(B\), a finite family of `ProperTerms` with finite regular class sets and separable source spaces, and a height slice \(S\). Assume that the twist carries the canonical split subgroup into itself and preserves rational points in both directions, and that every proper source action is trivial on the lifted fixed heights.

Take a family of integrable tests with `Slice.FourierRegular` and the joint `TraceNormEstimate` over the labels for the main term and each proper class. The implication also takes `SliceTraceClassStatement` and `TraceNormBoundsStatement` as analytic inputs. For every test the component traces are integrable in frequency, and `DiscreteTermSeparation` holds with

* the zero-height coefficient `coefficient` of the actual virtual operator `piDisc`,
* the integral of the selected `ProperTerms.remainder` for the frequency tests,
* the integrated action `Slice.operator` on the zero fibre, the twist \(B.U\), and the selection `Label.parts` on the split-character twist \(B.\mathrm{action}\) of the canonical action.

In particular the selected compression on the zero fibre is trace class. The proper integral is a sum over regular classes with each Levi coefficient used once. This result is conditional on the frequency bounds and does not require finite-dimensionality of the selected span.
