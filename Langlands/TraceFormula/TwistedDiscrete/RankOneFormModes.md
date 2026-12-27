# Individual eigenforms with several boundary modes

In relative rank one, `HasBoundaryEigenModes` asks for a finite expansion of the normalized minimal constant term on a positive ray. For an eigenform with spectral value \(s\), the modes are indexed by a finite set of real thresholds \(q\). Each mode has a rate \(0<r_q\le d_0\) with \(s+r_q^2=q\). Its boundary vector in \(L^2\) is the restriction of a continuous, finite-level invariant section of normalized induction from the minimal Levi. The section represents a smooth eigenrow with eigenvalue \(q\) for the frame projected to the norm-one tangent space. The expansion may be empty.

`canonicalTraceClass_of_rankOneFormModes` assumes this property for individual unit eigenforms with `RepresentsEigenrow` in irreducible subrepresentations of the residual part. The ray and upper bound are common at each compact open level inside the maximal compact. The finite set of thresholds can depend on the form. With an adapted frame and the indicated realization of minimal induction at the trivial parameter, the conclusion is `CanonicalDiscreteTraceClass`.

## Proof

`boundaryMode_spanBound` indexes all modes by pairs of a row and one of its thresholds. `boundarySection_gram` realizes the full matrix of inner products in the induced representation. The minimal Levi has compact norm-one quotient. The compact inducing estimate and central action in `Ordinary` therefore allow application of `HasHilbertSchmidtTests.gramBound`. This gives orthogonality for distinct thresholds and a polynomial dimension bound for the span of **all** modes with \(|q|\le L\), for \(L\ge1\).

The proof chooses a joint finite-vector eigenbasis along irreducible residual summands and takes the representatives constructed in `ResidualAutomorphicRows`. For an original cutoff \(|s|\le L\), every threshold of a row satisfies
\[
 |q|\le |s|+r_q^2\le (1+d_0^2)L.
\]
Rescaling the cutoff in the preceding estimate gives the polynomial bound on the span of the boundary coefficients. Extending the coefficients by zero and the rates by one outside each finite set yields `HasRankOneModeSpectrum`. The count and trace conclusion now follow from `canonicalTraceClass_of_rankOneModeSpectrum`.

This argument derives the boundary dimension estimate from the section hypotheses. It assumes the mode expansions, the eigenvalue relation and the uniform rate bound.
