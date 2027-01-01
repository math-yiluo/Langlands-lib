# Detection and transfer at the rational unitary identity

`CorrectedUnitaryNonvanishingStatement` asks for a nonzero instance of
`Corrected.Comparison` **with** the full translated matching, indexing and
measure data of `CorrectedEllipticStabilizationStatement`. It is a separate
existence conjecture. This file proves the isolation and detection steps
under the indicated geometric or orbital hypotheses. It does not prove the
existence conjecture.

## The same rational orbit throughout

The witness `C : UnitaryOrbit.Chart` from `Langlands.Stabilization.Descent.UnitaryChart`
contains the entire conjunction of `PairExpansionUnitaryGeometricStatement`
for one group, twist, inner form, geometric splitting and matrix map.
It retains the choices in `PairExpansionUnitaryGeometricProof`. In
particular $P=\operatorname{diag}(1,1,1,-1)$ and $i=C.a^2$ with $i^2=-1$.
On the split $\mathrm{SL}_4$ coordinates, Galois acts entrywise over
$\mathbb Q(i)$ and by entrywise action followed by $X\mapsto P X^{-t}P^{-1}$
for the other coset. The chart specifies the pinned twist, the twisted
origin and the cochain. This fixes the rational $\mathrm{SU}(3,1)$
example. The point `one C` uses its elliptic identity. The positive twisted
centre is trivial, and both the global character and the distinguished
orbital character are trivial. In particular the character is trivial on
rational points and on the whole positive split centre. `C.regular` is a
split-centre condition and puts no strong regularity condition on the point.

The following steps explain which parts use only the original geometry.

* `uncovered` starts with **any** ordinary prenorm of this identity. A
  triple with the same MW parameter would give an equivalence of pairs
  by `MW.parameter_eq`. Composing the two geometric transporters would
  put the special base point in the excluded orbit, contradicting
  `C.missed`. This works for every choice of frame.
* `trial_exists` takes the open neighbourhood inside the one given by
  `SpecialSupport.isolation_one`. It is disjoint from `specialLocus`, the
  adelic points admitting the indicated special models locally everywhere.
  `EllipticStabilization.test_near` gives a smooth compactly supported
  test vanishing off this open set, with nonnegative real part everywhere
  and strictly positive real part at $1$. `gamma_mem` includes the identity
  itself among the representatives. Existence of the rational-side measures
  follows from `rationalExpansion`.
* `Trial.detected` uses `orbital_detects` for the averaged rational orbital
  integrals. Positivity of the centralizer volume and the component index
  preserves the sign after weighting. At the identity the inequality is
  strict. `rationalExpansion` gives summability, and `trace_pos` yields
  strict positivity of the real part of the full elliptic trace including
  the Jacobian. The isolation is from the special locus. Other rational
  terms are kept with nonnegative real parts.
* `Trial.old_zero` uses triviality of the positive twisted centre to remove
  the central translate. A special endpoint in the chosen open set would
  contradict disjointness by `Enlargement.locallyEverywhere_iff`. Thus the
  source vanishes at all the endpoints in `EllipticStabilization.matches_zero`,
  and the zero target is a test satisfying all old comparisons.

## What the added conditions must detect

For the same trial, `Realization` requires a frame, all representatives,
`Corrected.Indexing`, normalized stable and endoscopic measures and
positivity of the coefficients, ratios and class indices. It singles out a
lift $v$ of this rational identity with $\kappa=1$, linked to the chosen
representative of an additional stable class $z$ in some datum $B$.
`Realization.missed` follows by applying `uncovered` to the marking of the
lift. The link uses the rational centralizer at the identity through
`Corrected.Marking.toRational` and the character restriction in the lift.
The class lies outside the old sum by `Indexing.disjoint`.

Nonvanishing of `v.orbital` on $f$ and on `fixedAverage` of $f$ for these
measures is **required**. These are signed stable coset integrals as in the
rational expansion of Labesse, *Stable twisted trace formula: elliptic
terms* (2004), V.2.1, pp. 524–525. Positivity of the rational conjugacy
term alone does not evaluate them. The use of MW is confined to labelling
ordinary prenorms. There is no inference from a rational multiplicity or
an identity of entire unipotent distributions.

`Realization.raw_eq` evaluates the new matching test at the identity
translate using precisely the selected link and orbital data. Its right
side is the required nonzero integral. `zero_fails` computes the target
integral of zero and obtains a contradiction. This is the geometric and
orbital test of the modification to V.4.1, p. 528, independent of the
availability of transfer.

`Realization.Transfer` additionally requires a single actual family of
test functions for **every** representative, satisfying `Matched` and
`Comparison` on the same input. In particular it requires both series of
stable terms, the outer summability and the full trace equality of the
proposed modification of V.4.2, p. 529. It asks for a nonzero function
at $B$, a nonzero raw target orbital integral, and a nonzero individual
weighted stable term

$$
 a(B)\,\tau(H_B)\,\frac{O_z^1(g_{B,0})}{\widetilde\iota_B(z)}.
$$

`testCase_of_comparison` proves that a realization and such a matched
family with its comparison suffice. The raw equality excludes a zero
function, and averaged matching identifies the numerator with the positive
Haar ratio times the nonzero averaged source. Positivity of the remaining
factors prevents this summand from vanishing. The theorem makes no claim
that this summand alone equals the rational contribution or that other
summands cannot cancel. Existence of a realization and the analytic
transfer and comparison on one such nonzero trial remain explicit parts
of the proposition, with no universal stabilization premise.
