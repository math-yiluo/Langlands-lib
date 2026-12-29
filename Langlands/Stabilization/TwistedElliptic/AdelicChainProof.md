# Joining adelic representatives to the identity

`adelicChain` proves [`AdelicChainStatement`](AdelicTransportSteps.md).
It constructs a chain from the identity to any representative \(x\) with
one `ConjStep` followed by finitely many `PlaceStep`s.

Write \(D=\mathbb A_F\), \(B=\bar F\otimes_F D\), and let \(A\subset H\)
be the connected subgroup and ambient group of the adelic pair. Write
\(\bar g\) for the extension of \(g\in H(D)\) to \(H(B)\).

## One translate that works almost everywhere

As in [the comparison of adelic cosets](AdelicCosetComparisonProof.md),
use the smooth surjective quotient \(p:H\to Y\) by right multiplication
by \(A\), supplied by `smoothSubgroupQuotientExistence`. On every test,
\(p(u)=p(v)\) if and only if \(u^{-1}v\) belongs to the image of \(A\).
By `QuotientCell.multiplication_isPullback`, pulling \(p\) back along
itself gives the projection \(H\times A\to H\). Since \(A\) is connected,
it is geometrically connected over \(F\). Thus the projection has
geometrically connected fibers, and this property descends along \(p\).

The representative condition \(x\sigma(x)^{-1}\in A(B)\) says exactly
that \(p(x^{-1})\) is Galois fixed. By `exists_adelicPoint_of_fixed` it
comes from a point \(d\in Y(D)\). The image of \(H(D)\) in \(Y(D)\)
contains \(p(1)\) and is open by `adelicSpreadSmoothOpen`. The lemma
[`GeometricLocalTensor.exists_eventually_eq_of_open`](../../Global/GeometricAdeleLifting.md)
therefore gives \(a\in H(D)\) with \(p(a)_v=d_v\) outside a finite set
\(S\) of places. Put \(g=a^{-1}\). Over \(F_v\otimes_F\bar F\) we have
\[
 p(x_v^{-1})=p(\bar g_v^{-1})\qquad(v\notin S).
\]

## Removing one exceptional place

For \(v\in S\), replace \(x_v\) by \(\bar g_v\), keeping all other
components. The group \(H\) is affine, so
[`GeometricLocalTensor.patch`](../../Global/GeometricAdelePatching.md)
produces a point \(z\in H(B)\) with these components. The map `placeTest`
exchanges the tensor factors when passing to the local tensors. It
commutes with Galois action on the algebraic closure factor. At each place
\(p(z^{-1})\) thus has Galois-fixed component, inherited from \(x\) or
\(\bar g\). Since \(Y\) is separated, `GeometricLocalTensor.ext_project`
gives global invariance. Hence \(z\) is a representative.

If \(h\in H(D)\) has \(h_v=1\), then
\(z\bar h z^{-1}=x\bar h x^{-1}\). Both sides are trivial at \(v\) and
agree at every other place because the representatives agree there.
The same local test for equality applies to the separated scheme \(H\).
Consequently the two conjugates satisfy the same membership test for
\(A(B)\), giving `away_eq_of_agree` and the step from \(z\) to \(x\).

The quotient agreement for \(z\) now holds outside \(S\setminus\{v\}\).
Induction on \(S\) in `chain_of_match` gives a chain to \(z\) and appends
this step. For empty \(S\), local agreement gives
\(p(x^{-1})=p(\bar g^{-1})\) globally, so \(x\bar g^{-1}\in A(B)\).
This is precisely the `ConjStep` from the identity to \(x\).
