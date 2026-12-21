# Tamagawa measure on the space of special transporters

Labesse, *Stable twisted trace formula*, §V.3, p. 526, normalizes the
space \(A(\mathbb A_F,\delta^*,L)\) by identifying it at a base point
with an adelic homogeneous space. The stabilizer at that point can
be defined only over the adeles. We use the connected enlargement of
§IV.2 as in `SpecialSpace` and the transported measures of
`SpecialTransport`. For the normalization of the base and fibres see
Labesse, *Nombres de Tamagawa des groupes réductifs quasi-connexes*,
pp. 417, 426, 428.

## Orbits

`Enlargement.Volume` consists of a topology and a Borel measure.
`Volume.Tamagawa` asks for an ambient inner model \(B\) with the
following properties, expressed by `Inner.Measures`.

* Countably many orbits cover the space. At a representative \(x\)
  the map on an orbit is given by \(g\mapsto [x\psi_1(g)]\).
  The subgroup used for the quotient is `Inner.stabilizer` at \(x\).
* Each such quotient embeds openly by this map. Its measure is specified
  by the Weil integration formula with the connected Tamagawa measure
  on \(B(\mathbb A_F)\) and the transported stabilizer measure.
  `MeasuredOrbit` requires the ambient measure to agree on images of
  Borel sets. This implements counting on the discrete orbit set in the
  connected enlargement. No base point needs to be selected if the
  space is empty.

## Comparisons

`SpecialMeasureStatement` asks for existence and uniqueness, regularity,
and the same normalization in every ambient inner model. It also asks
for two measure-preserving homeomorphisms.

1. For equivalent special points, a conjugator \(y\) carries the space
   at the first point to that at the second by \(x\mapsto y^{-1}x\).
   `Related` expresses this identity by testing local representatives
   in the common quasi-split group. It therefore works across distinct
   enlargements and torus resolutions. Endpoints must agree.
2. At a rational prenorm the comparison of `SpecialSpace` must preserve
   the measure from `HomogeneousMeasure`. Its formula is
   \(g\mapsto w\psi(g)\), with \(w\) the geometric transporter to the
   special point.

The first comparison uses `TwistedInnerForm.Identifies`, which retains
the element witnessing equivalence of two special pairs.
`stable_iff_identifies` proves that quantifying over this element gives
exactly `StablyConjugateSpecial` by rearranging the witnesses.
