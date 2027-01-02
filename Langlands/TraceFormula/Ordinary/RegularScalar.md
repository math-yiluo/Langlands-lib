# The regular set of a local normalizing factor

`RegularScalar f` combines nonvanishing in a punctured neighborhood of every
real parameter with `ScalarPhase` for every measurable real coordinate of
polynomial growth on the parameter spaces in `Type`. Analyticity at each
point of nonvanishing is part of `ScalarPhase`. The zero set, which includes
poles represented by totalized division, is discrete and hence countable by
the hereditary Lindelöf property of the real line. The regular set is open
and has full Lebesgue measure.

This criterion is derived for the normalizations in Arthur, *Intertwining
operators and residues I*, §3, pp. 32–35, (3.2)–(3.4), and §4, pp. 38–39,
preceding (4.1). It serves to restrict imaginary twists in the comparison
of normalizations following (3.14) in *A stable trace formula I. General
expansions*, §3, pp. 47–48.

The gamma factors with fixed real part can vanish in Lean's totalized
convention only at imaginary part zero. For a nonzero polynomial, the
analytic identity principle excludes accumulation of zeros. The circle
coordinate at nonzero frequency has nonvanishing derivative, so it maps a
sufficiently small punctured neighborhood into any prescribed punctured
neighborhood of its value. Applying this to the reduced numerator and
denominator gives the assertion for a nonzero rational function.

The criterion is preserved under a real affine change of nonzero slope,
finite products, inverses and quotients. Nonzero constants, exponentials
and affine complex powers with fixed nonzero base also satisfy it. The
phase estimates are supplied by `ScalarPhase` and `CirclePhase`.
