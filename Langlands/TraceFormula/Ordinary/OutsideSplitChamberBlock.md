# Chamber limits on the finite block of a split induced test

In the splitting of the spectral term in Arthur, *A stable trace formula I*,
§3, the outside factors multiply local weighted characters. This construction
uses `ChamberSplitting.induced_limit` from `ChamberDescent` to take a chamber limit after testing against
an induced action. The hypotheses concern a supplied chamber operator family.
The identification of such a family with normalized intertwiners is separate.

Let $b$ be a Hilbert basis and $s$ a finite index set. For chamber operators
$T$ on the Levi space $a$ and a coarser Levi space $U$,
`Operators.blockInduced` is the sum over $i,j\in s$ of the rank-one map
$z\mapsto \langle b_j,z\rangle b_i$ times the induced value on $U$ of
$\langle b_i,T b_j\rangle$. Orthonormality gives exactly these entries.

Suppose the trace-class action $A$ is fixed by projection onto the block on
both sides. `trace_on_block` expresses traces of left multiples of $A$ as
finite sums. For each entry of `Operators.sum`, `Operators.inner_sum_eq`
identifies the scalar chamber sum. If the entries on the block are smooth
families agreeing on walls, `induced_limit` gives convergence along
`approach` to the entries of `blockInduced`. Passing through the finite sum
proves `trace_blockInduced_limit`. This requires no bounded operator limit on
the whole Hilbert space. When every matrix coefficient is a family,
`Operators.inner_induced` identifies those same entries with the entries of
`Operators.induced`, giving `trace_blockInduced_eq`.

For the split principal series of SL₂ over a number field, the basis is
`twistedBasis`, and the action is the actual integrated action of the norm-one
test on `discreteSections`. Its trace class property and `twistedBasis_project`
supply the operator hypotheses. `TestFamilies` records the finite set of
family conditions. `chamberWeight_trace_limit` and `chamberWeight_trace_eq`
give the two conclusions for `chamberWeight` at each real twist.
