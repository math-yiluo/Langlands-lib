# Translate estimates on the selected discrete spectrum

`levelSelectedTranslateEstimate` proves `LevelSelectedTranslateEstimateStatement`.
It applies to the right regular representation on the canonical automorphic
$L^2$ for the connected reductive group and number field in the statement.
It uses the given smooth structure at infinity, compact support of the smooth
factor, the Schwartz–Bruhat finite factors and integrability of the restricted
test. The open subgroups outside the finite set need no further hypotheses.
The selected space is the full closed span in `levelSelectedParts`, including
any selected residual spectrum.

## Proof

`infinite_realReductiveGroup` gives a real reductive realization of the
infinite adelic group. Use its maximal compact $K$ for both parts of the
argument.

* `exists_translateApproximation` gives approximants to the infinite factor
  whose left $K$-translate profiles belong to spaces $E_n$ of dimension at
  most $B(n+1)^d$. The exponent $d$ is independent of the requested order
  of approximation. The uniform errors vanish outside a common compact set.
* `canonical_profile_bound` gives a linear bound $M\dim E_n$ on subspaces
  with those profiles at any one fixed open finite level. Here the selection
  uses `CanonicalSelectedTrace.outside` and `awayPoints`. Its canonical
  selected subspace is definitionally the space of `levelSelectedParts`.
  The qualitative input `canonicalSelectedProfile_finite` uses finite vectors
  in the discrete subrepresentations and Harish-Chandra finiteness, followed
  by orthogonal projections to handle the closed span. The uniform bound
  comes from finite length and bounds on compact multiplicities on the
  identity component.

`hasTranslateEstimate_of_profiles` combines these facts. A test which
vanishes almost everywhere allows zero approximants. Otherwise
`exists_restricted_weight` extracts a common open finite level for the finite
factor, which is retained pointwise in every approximant. Choose order
$d+2$ for the infinite factor. An integrable majorant for the finite weight
on the region of error gives integrability and an $L^1$ error at most
$C/(n+1)^{d+2}$. Interpolation transfers the pointwise translate relations
to the Hilbert translate spaces, placing them at the fixed level with
profiles in $E_n$. Their dimensions are thus at most $MB(n+1)^d$.

## Trace formula applications

`levelSelectedTerm_hasSum_of_smooth` passes the estimate directly to
`levelSelectedTerm_hasSum` for any covariant twist on this same space.
The ordinary example passes it to `levelSelected_ordinary` over $\mathbb Q$
and obtains trace class and the sum over all selected parts. The argument
there allows every group satisfying the stated hypotheses, so it covers the
noncompact rank-one case without a compactness or cuspidality assumption.
