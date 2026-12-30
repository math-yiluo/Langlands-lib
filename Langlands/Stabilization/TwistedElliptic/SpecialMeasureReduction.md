# Reduction of the special-space normalization

`SpecialMeasureReductionStatement` is an internal sufficient criterion for
`SpecialMeasureStatement`. The latter uses the connected enlargement in
Labesse, *Stable twisted trace formula*, IV.2 and V.3. The conclusion keeps
its actual topology, Borel measure, open orbit formulas, regularity,
independence of the inner model, change of special point and comparison at
rational prenorms. This file states the implication. Its inputs include
substantial arithmetic and geometric assertions.

Five inputs are the connected normalization (`ConnectedTamagawaStatement`),
descent and the rational bijection (`SpecialSpaceStatement`), existence and
uniqueness of special transport (`SpecialTransportStatement`), and the
ordinary homogeneous normalization and stabilizer transport
(`HomogeneousMeasureStatement` and `AdelicTransportStatement`). The other
five are formulated here. The following explains their origin in the orbit
and group calculations.

## Counting and comparison across enlargements

* `SpecialDiscrepancyCountStatement` counts classes of locally constant
  cochains \(c\) over the geometric adeles. Their defect is the diagonal
  image of the defect of the inner cochain \(u\). Their values lie in
  \(b_\sigma I_1\) for a locally constant central cochain satisfying the
  special descent condition. `cochainClass` collects the changes
  \(c_\sigma\mapsto i c_\sigma\sigma(i)^{-1}\) with one geometric adelic
  point \(i\) of the enlarged stabilizer. Countability is required even
  before restricting to cochains of the form
  \(x u_\sigma\sigma(x)^{-1}\). The defect condition for this expression
  comes from centrality. Equality up to change by \(i\) makes the relative
  transporter fixed under twisted descent. This explains how cochain
  countability can supply the countable orbit cover of `Inner.Measures`.
* `SpecialEnlargementProjectionStatement` asks for a set bijection with the
  section relation `Related` and the prescribed endpoints. For a pair of
  representatives over corresponding points, `CommonProjection` asks for
  a connected reductive group with open continuous homomorphisms from its
  adelic group into the two inner groups. Both inverse images of the
  respective stabilizers must be the same subgroup \(J\). Translations by
  the two images of a common element must correspond under the bijection.
  With the ambient and stabilizer measures prescribed on either side, one
  needs common measures upstairs on the group and on \(J\), the latter
  bi-invariant Haar. For each projection `OpenProjection.SameKernel`
  requires one kernel measure in both group integration formulas. The
  two projections may use different kernel measures. These conditions
  model the cancellation of a central factor in the Weil integrals.
  They impose no equality of quotient masses and need no surjectivity
  of the adelic projections.

## The group normalization

`InnerTamagawaDensityStatement` isolates the comparison between a rational
subgroup \(a:A\hookrightarrow B\) and the model \(I_1\) used for special
transport. `BaseIdentification` specifies the adelic image of \(a\), a
geometric isomorphism from \(A\) to \(I_1\) compatible on points with
conjugation by \(j(w)\) after the inner isomorphism, and inner Galois
descent for this isomorphism. The diagonal representative must be admissible.

On **each** rational group the measure satisfies `IsCovolume` and
`HasConnectedOrder`. Thus character torsion times the mass in a basis log
strip of a fundamental domain is the order of the ambient degree-one class
group of an identity resolution divided by the order of `ShaOne`.
On the adelic stabilizer one takes a Haar measure and a `TransportTest`
from `InnerTransportTests`. For each compact outside neighbourhood of the
identity the limiting ratio of the stabilizer box mass to the model box
mass must be
\[
  \prod_{v\in s} a_v,\qquad
  a_v=\frac{\sqrt{\|\det G_v\|^{m_v}}}
             {\sqrt{\|\det G'_v\|^{m_v}}}.
\]
Here `RatioAt` uses the two trace Gram matrices of matched local charts,
with multiplicity one at finite places and the place multiplicity at
infinity. `OutsideMap` requires a single adelic homeomorphism and a
geometric stabilizer correction at each place off the exceptional set,
valid for every element of the outside subgroup. The requested conclusion is equality of
the two measures pushed into \(B(\mathbb A)\), from the stabilizer and
from \(A(\mathbb A)\). This is the inner-form normalization needed in the
rational comparison. When the stabilizer is the entire ambient group,
`IsCompatible.full_mass_one_iff` relates this equality for the identity
inclusion to mass one on the point quotient.

## Rational coordinates and relative densities

`SpecialRationalFrameStatement` asks for an ordinary connected enlargement
and a geometric isomorphism making its ambient group an inner model.
`RationalFrame.Realizes` requires `BaseIdentification` for the ordinary
stabilizer, the corresponding membership test on geometric adelic points,
and the section formula `Corresponds` for each translated representative.
The lift is \(x\mapsto j(w)\psi_1(x)\). This is the geometric input for
using both orbit descriptions in the same group.

`SpecialOnePlaceDensityStatement` concerns two such lifts whose ordinary
stabilizers coincide away from one place. The special transports, pushed
into the ordinary ambient group, must satisfy `TraceDensity.Compare` there
for every closed matrix embedding and every compact outside neighbourhood
of the identity. This is the local density clause of `AdelicPair.IsTransport`.
The rational normalization and conjugation clauses are separate. The
purpose of this separation is to allow uniqueness of the ordinary family
to identify the measures used in the two Weil formulas.
