# Forward intertwining blocks on the split compact picture

The spectral splitting in Arthur, *A stable trace formula I*, §3, pairs
outside factors with local weighted characters. This module derives an
entry estimate for the local chamber limit in `OutsideSplitChamberBlock`.
It adapts the forward comparison of `IntertwiningBlock` and the scalar
estimate of `NormalizedRay` to the finite set of vectors of a single test.

## Forward comparison

`ChamberSplitting.ForwardRays` uses isometries $e_x$ from the varying
Hilbert spaces into a common picture with adapted basis $b$. A measurable
set `keep` specifies the domain where the comparison holds. On this set
the chamber matrix entries between the pulled back basis vectors in the
test block must form smooth families agreeing on walls. The data include a
regular chamber ray and `RayFactors` controlling the scalar shifts.

For each input basis vector in the block and each parabolic, an
`IntertwiningBlock` compares the transported chamber action near the center
of the ray with a forward map. This includes injectivity at the center and
a finite matrix model of the forward action with the estimates and central
unitarity of `UnitaryBlock`. The matrix model may depend on the input
vector and the parabolic. These hypotheses do not assert control of the
resulting weighted operator.

`cut` extends the chamber operators by zero off the set. For each output
basis vector the isometry identity moves the matrix entry into the common
picture. `IntertwiningBlock.inner` identifies its germ with the prescribed
scalar times an observation of the matrix ratio. This proves the comparison
needed by `RayFactors.controlled`. Applying it to each entry and using
`Operators.inner_blockInduced` gives `ForwardRays.controlled`. Off the set,
uniqueness of the limit of the zero chamber sum gives a zero block operator.

## Split principal series

`SectionRays` specializes to the genuine norm-one section spaces for the
split SL₂ torus. It uses the canonical `changeTwist` isometries to the
picture at zero. `rayWeight` takes the induced values of `cut` on the test
block. For a Levi space $U$, `rayWeight_controlled` proves `ControlledWeight`,
`rayWeight_zero` gives vanishing off `keep`, and `rayWeight_limit` identifies
the weighted trace on `keep` with the limit of the original chamber sums
paired against the test. Neither existence of the forward comparisons nor
full measure of `keep` is asserted.
