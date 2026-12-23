# Discrete trace class and the residual count

`CanonicalDiscreteTraceClass hG` says that every smooth compactly supported adelic test has trace-class compression to the full discrete part of the canonical quotient by the rational points and the positive split centre. The compression is `canonicalDiscreteIntegratedAction` with the full adelic Haar measure. This condition uses the ordinary action.

## Equivalent formulations

For an adapted frame based on a compact subgroup, `residualCount_iff_canonicalTraceClass` identifies the condition with polynomial counting of the ordinary discrete eigenrows orthogonal to the canonical cuspidal subspace. The count uses the projected frame. At any prescribed smooth dimension, `nonempty_countedSpectrum_iff_canonicalTraceClass` identifies the same condition with existence of a counted discrete spectrum. These are equivalences on arbitrary canonical quotients. `canonicalDiscreteTraceClass_of_compact` proves the condition when the quotient is compact.

## Derivation

These criteria combine the elliptic trace estimate in `DiscreteTraceEstimate` with the converse from smooth tests in `AdelicTraceCount`. In the converse direction the orthogonal projection commutes with integration and fixes the integrand on discrete vectors by invariance. Thus the compressed action gives `HasTraceClassTests` on the discrete part. The resulting polynomial estimate applies to all discrete eigenrows, hence to the residual rows.

In the forward direction the cuspidal estimate and orthogonal splitting in `SplitEigenrowCount` yield a counted spectrum from residual counting. The fixed-level elliptic trace estimate then gives trace class for every compact test. This use of counting is the ordinary zero-frequency case of the method in Müller–Wakatsuki, Theorem 11.1, (11.1)–(11.2).

`exists_compact_adaptedFrame` applies the local Levi-compatible Iwasawa theorem to the identity parabolic at every infinite place. It transports the product of the resulting maximal compact subgroups through the completion isomorphism and invokes `exists_adaptedFrame`. For a compact quotient `canonicalHalfMass_of_compact` supplies localization for this frame, giving the counted spectrum used in the compact case.
