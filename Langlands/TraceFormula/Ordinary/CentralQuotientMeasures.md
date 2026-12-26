# Quotient measures for ordinary central projection

Let \(N\) be the adelic norm-one group, \(C\) the kernel of height in the
closed central subgroup of `CentralDatum`, and \(\Gamma\) its intersection
with the principal subgroup of \(N\). Assume the specified right invariant
measure \(dz\) on \(C\) is Haar. Use Borel structures on the two left
quotients.

* `principalMeasure` gives the measure on \(\Gamma\backslash C\) compatible
  with \(dz\) and counting measure on \(\Gamma\). The inclusion of \(\Gamma\)
  in the discrete principal subgroup of \(N\) is continuous and injective,
  so `compatibleMeasureExists_counting` applies. For a compact quotient,
  regularity and nonvanishing make its mass finite and positive.
  `principalProbability` divides by this mass. It preserves right translation
  invariance and on a compact quotient is the unique regular right invariant
  probability. The proof compares any such probability with `principalMeasure`
  by `exists_pos_smul_eq_of_rightInvariant_quotient` and computes the scalar
  on the whole space.
* `ambientQuotient` gives the measure on \(C\backslash N\) compatible with
  `ordinaryDatum.fibreHaar` and \(dz\) for a connected reductive group.
  The kernel is closed by continuity of the inclusion of \(N\) in the
  adelic group. The norm-one Haar measure is right invariant by
  `normOneHaarRightInvariant`. Apply `compatibleMeasureExists` to this Haar
  measure and \(dz\), then scale the quotient by `ordinaryDatum.haarFactor`
  along with the ambient Haar measure. `IsCompatible.unique` proves uniqueness
  for these normalizations.

These are consequences of the Weil integral formula and the height splitting
in `NormalizedHaar`. Compactness of the principal quotient is a hypothesis
for the probability and its uniqueness.
