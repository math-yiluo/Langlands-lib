# Compact discrete tests and residual mass

For a connected reductive group over a number field,
`canonicalCompactTests_iff_residualWindowMass` identifies two properties
of the canonical quotient.

* Every smooth compact test acts compactly on the discrete spectrum.
* For one adapted frame attached to a compact subgroup at infinity, fix
  any compact open finite level and bound $L\ge 1$. There are a compact
  region of the quotient and a number $c>0$ such that every unit discrete
  eigenrow orthogonal to cusp forms, fixed at that level and with
  eigenvalue of modulus at most $L$, has squared mass at least $c^2$ on
  the region. This is `ResidualWindowMass`. The region and $c$ may depend
  on the level and $L$.

For **each** such adapted frame,
`canonicalCompactTests_iff_finiteResidualRows` also identifies compactness
with finite dimensionality of the sum of the residual eigenblocks in
each of these windows. The proof uses the derivatives projected to the
norm-one tangent space. The equivalences leave the verification of the
mass condition for a particular group as a separate analytic question.

## Proof

Compactness passes to averages on the residual part by
`CanonicalCompactTests.averagesOn`, so the displacement argument of
`CompactRows` proves residual finiteness.

Conversely, fix a test and choose a compact open level of left invariance.
By `mainTerm.boundedRows_finite_of_residual` the cuspidal estimate and the
residual hypothesis give finite windows in the full discrete part. Work
in the ambient quotient with input restricted to the discrete spectrum.
The output is discrete by `coe_canonicalDiscreteIntegratedAction` and
fixed at the chosen level by `SelectedTrace.action_leftFixed`. It therefore
lies in the closed span of the orthogonal eigenblocks by
`AdaptedFrame.discretePart_le_normOne` and `discreteEigenblock_dense`.

The integrated operator of the elliptic derivative of the test realizes
the eigenvalue-weighted pairings by `Eigenrow.inner_ellipticTest` at the
trivial twist. Applying `compact_of_finite_blockWindows` gives compactness
into the ambient space. Postcomposition by the discrete orthogonal
projection gives the canonical compressed operator.

Finally `exists_compact_adaptedFrame` supplies a frame, and
`mainTerm.finiteResidualRows_iff_windowMass` translates between residual
finiteness and the stated lower mass bound.
