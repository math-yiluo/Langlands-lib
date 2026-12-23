# Critical identities on compatible families

Arthur, *The Endoscopic Classification of Representations*, pp. 264–268,
Lemmas 5.2.1 and 5.2.2, reduces a sum of discrete traces to the weighted
differences (5.2.9). In the doubled case (5.2.12) moves to the left with
a positive coefficient. Mok, *Endoscopic Classification of Representations
of Quasi-Split Unitary Groups*, pp. 161–163, Propositions 6.2.1 and 6.2.2,
uses the same reduction. The trace sum here includes the weights in the
proof of (6.2.10), last lines of p. 163, even though the display (6.2.10)
omits them. For Mok both weights are $1/2$.

`CriticalBalanceStatement` takes `TwistedBalance.Balanced` and the
identification of the spectral side of `FamilyTraces.families` with the
full trace sum from `FamilyTracesStatement`. The trace sum uses a finite
set $U$ of simple data. All tests are projections of the same compatible
family. The choice of $U$ affects the spectral side, and the stated
identification is required for that choice.

* `Weighted` records a rational trace weight $b$, a rational normalization
  $k$ of `FibreComparison.Compared`, and the pointwise identity
  $b k i_\psi(x)=c\,1_S(x)$ in the barred group. `single` converts this to
  a formula for the weighted trace minus weighted stable remainder.
* `Away` requires equality of the two residual distributions at the other
  simple data. The two residual distributions can be nonzero there.
* `ordinary` gives (5.2.7) = (5.2.8), or (6.2.2), for the supplied $c$ and
  $S=\mathcal S_{\psi,\mathrm{ell}}$ when only the main difference survives.
* `doubled` takes the main weight $1/8$ on the elliptic set and the
  companion weight $-1/8$ on its entire component group. The companion is
  generic with trivial component group. Its endoscopic value at the identity
  equals the given Levi form by hypothesis. Adding the companion piece to
  the spectral side yields (5.2.11) + (5.2.12) = (5.2.13) in signed-sum
  form, or (6.2.10).

The proof is conditional on the comparisons and weight identities.
`BarredWeightsStatement` treats the geometric computation of the constants,
including positivity and the two opposite eighths. The calculation of
those weights, the equality away from the indicated data and the
identification of the Levi form are separate from the sum reduction.
