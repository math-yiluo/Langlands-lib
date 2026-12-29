# Proof of continuation on the unitary axis

`axisContinuation` proves `AxisContinuationStatement`. The argument
implements the scalar last step of Arthur, *Canonical normalization of
weighted characters and a transfer conjecture* (1998), §2, Proposition 2.3,
using the comparison of Lemma 2.1 at regular parameters.

## The regular set

On a punctured interval about any point of the imaginary axis, both
meromorphic factors are analytic. The first factor is eventually nonzero
there by the hypothesis on its meromorphic order, and the second by
conjugacy. To apply this at all relevant roots at once, choose a dual
vector \(\xi\) outside the root walls using `dense_genericParams`. Approach
\(x\) along \(x+t\xi\) with \(t\ne0\). Evaluation on each of the finitely
many restricted roots tends to its base value through a punctured interval
because the restriction is nonzero and \(\xi\) does not vanish on it.
Thus the approaching parameters are eventually regular. This proves
`dense_regularAxis`.

## Analyticity of the weighted value

By `AxisRatioProof` the regularized quotient is analytic and nonzero
on the imaginary axis. Its relative half shift is analytic in the
displacement and equals one at zero. `IsFamilyGerm.correct_analytic`
therefore preserves the smooth chamber family germ. For each chamber
\(S\) the correcting product equals `shiftProduct` for the roots in
\(A\cap S\), with the linear maps given by evaluation. Its joint
analyticity gives the second part of `AnalyticChambers.canonical`.

`AnalyticChambers.weight_analytic` applies `LeviWeights.hasWeight_iff`
to get the weighted limit for every parameter. Take a direction outside
all root walls. All chamber denominators are nonzero there, so the
Taylor coefficient formula `analyticWeight` proves real analyticity of
the value at each base point.

## Comparison and uniqueness

At a regular parameter the full shifts of the first factors are analytic
units at zero, so multiplying the input chambers by these shifts gives a
smooth family germ. Use `regularNormalization` for this recovered family
and the inverse products of the opposite factors. It gives a common
weighted value for the ordinary µ-normalized family and the family using
the quotient of relative half shifts after \(r\)-normalization.

In the latter expression the full shifts cancel locally. In a neighborhood
of each regular base point the regularized quotient equals the actual
quotient. Hence its relative half shift equals the quotient of relative
half shifts. Intersect the finitely many neighborhoods in displacement
space to get the chamber equality in `regular_compare`. Transfer the
weighted limit across this equality and apply uniqueness of the limit.
The resulting analytic function is continuous, so any other continuous
function with these limits on the dense regular set agrees everywhere.
