# Local comparisons for rank-one cuspidal norm pullback

`Langlands.TraceFormula.CuspidalCyclicLiftRankOneLocalComparisonStatement` concerns a cyclic
extension of number fields of any degree and two supplied cuspidal spectral presentations
for `GL₁`, with irreducible admissible finite local components. The upper central character
is the idele-class norm pullback of the lower central character.

The statement concludes that at each finite place split with cyclic shift action, the
local upper component at every place above it is equivalent to the lower one after pullback
through the completed embedding. At each finite place with a single place above it,
`IsLiftAtDistinguishedTensor` gives the distributional σ-lift for the upper component on
the tensor-product algebra. This uses the full test identity from `IsSigmaLift`.

In rank one every matrix is scalar, so the two local actions come from the respective
central characters. Irreducibility makes each space one-dimensional. The norm on a
degree-one completion inverts the completed scalar embedding, giving the split equivalence.
At a single place above, the local norm from the upper completion is the algebra norm of
the tensor product under its canonical identification with that completion. Weighting
concordant tests by the matched characters preserves concordance, so equality of
integrals gives the distributional identity. The definition isolates this rank-one case
of the character comparison used for cyclic transfer. The distributional σ-lift is the
one in Henniart–Lemaire (2011), II.2.7, printed p. 67.
