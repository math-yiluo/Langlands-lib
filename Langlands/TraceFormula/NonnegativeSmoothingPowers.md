# Positivity under compact convolution powers

`NonnegativeSmoothingPowersStatement` works with a Haar measure on a
locally compact second-countable Hausdorff topological group, with its
Borel measurable structure. The continuous compactly supported complex
test is real and nonnegative. Every positive convolution power remains
real and nonnegative. If the original test is positive at the identity
and at a point, every power is positive at that point. Index `k` uses
`k+1` copies of the test.

The proof inducts using `positiveConvolutionPower_succ`. Each convolution
integrand is continuous and has compact support in the integration
variable from the first factor. Its imaginary part is zero, and its real
part is a product of nonnegative real numbers. At the identity of the
integration variable, that product is strictly positive if both the
original test at the identity and the preceding power at the given point
are positive. Continuity and positivity of Haar measure on nonempty open
sets give a strictly positive integral. This applies, in particular, to
the ordinary local powers at the split infinite places in
`InfiniteSplitSmoothingPowers`.
