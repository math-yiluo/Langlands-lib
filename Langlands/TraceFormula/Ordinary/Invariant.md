# Invariantization of the projected distributions

Arthur, *A Stable Trace Formula I*, pp. 25–27 and 36–38, constructs the
invariant distributions by proper Levi subtraction in (2.2) and (3.2).
The module implements this recursion for a connected group, with the
geometric values and the radius distributions of `LevelDistribution`.
It proves the recursive identities and the outer summation step of (3.4).

## Groups and tests

`LeviInputs S` assigns a `GlobalInput` to each actual semistandard Levi
subgroup functor of `S`. The inclusion of its group scheme represents that
functor. The central subgroups are identified with one adelic subgroup
under the inclusions, and the characters agree there. `Level` supplies
levels at a common set of places. `Tests M` uses the liftable test domain
`CentralDatum.Level.space` of the indicated Levi. The same definitions
apply to `LeviSystem.ofComponent`.

For each \(M\), `Transforms.trace` is a supplied linear map into functions
on a parameter set. The intended coordinates are ordinary tempered traces.
For \(M<N\), `Transforms.weighted` takes tests of \(N\) to the range of
that trace map. The intended weighted values are the restricted normalized
weighted characters of (2.3). A linear right inverse of the trace map onto
its range gives a Hecke representative `phi`. The identity `trace_phi`
recovers the specified invariant image exactly.

## Recursion and summation

`invariantOn` implements the recursion

\[
  I^N(f)=J^N(f)-\sum_{M<N}
   \frac{|W_0^M|}{|W_0^N|} I^M(\phi_M^N(f)).
\]

The Weyl orders come from the relative normalizers in the actual Levi
subgroup functors. `invariantAtOn` performs the same subtraction for
\(J_t^N\). The two values on the ambient group are `invariant` and
`invariantAt`. Geometric values use the projected ordinary truncation
at the Weyl origin. For the radius construction `Spectra` specifies the
cuspidal terms with central and infinitesimal characters at each Levi.
Induction over the finite Levi order gives vanishing at negative radii.

Assume the unrefined cuspidal equality (2.1) on all norm-one Hecke tests
of each Levi in the form `HasSum`. The proof uses `GlobalInput.hasSum_JAt`
to pass to central tests and `LeviSystem.hasSum_subtractProper` to commute
the series with finite subtraction at every step. `hasSum_invariantAt`
then gives \(I(f)=\sum_t I_t(f)\), and `summable_norm_invariantAt`
gives absolute convergence since the values are complex.

These results concern the supplied transforms and spectra. Applying them
to Arthur's invariant distributions requires verifying the trace and
weighted character maps, the Hecke image property, the cuspidal input,
and factorization of the subtracted forms through invariant images.
The recursion alone does not establish that factorization, the full test
space identification, or the multiplier estimate in Proposition 3.1.
