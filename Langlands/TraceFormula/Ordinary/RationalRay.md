# Rational functions along twist rays

Arthur's spectral expansion uses families of intertwining operators
along imaginary twists (*A stable trace formula I. General expansions*,
§3, pp. 47–49). This module supplies an analytic estimate for a
one-variable rational entry in such a family. The rational expression
and the absence of poles on the specified set of centers are hypotheses.

Suppose `f` has `RayControl` relative to a height `p` and all its
centers `f x 0` belong to a closed subset `s` of the complex plane.
For complex polynomials `P` and `Q` with `Q` nonzero everywhere on `s`,
`RayControl.rational` gives the same kind of control for
\(P(f)/Q(f)\). In particular, the radius of the complex disk may
shrink with the height, with polynomially bounded inverse.

Polynomial induction gives control of both evaluations. The closed
mapping property of complex polynomials makes \(Q(s)\) closed. Its
complement contains a ball about zero, so `reciprocal_bound` gives a
uniform bound for the reciprocal at every center, even for unbounded
`s`. The disk estimate for inverses in `RayInverse` then applies.

* `additive` uses \(f(x,t)=u(x)+td\) for a measurable, polynomially
  bounded real coordinate and fixed real direction. Here `s` is the
  real line.
* `multiplicative` uses \(f(x,t)=u(x)\exp(tc)\) for a measurable
  unit-modulus coordinate and fixed complex direction. Here `s` is
  the unit circle. The exponential is bounded by \(\exp(\lVert c\rVert)\)
  on the complex unit disk.

These constructions concern the germ at zero and measurable values
along real rays. They require no assertion about poles away from the
centers outside the disks used for those germs.
