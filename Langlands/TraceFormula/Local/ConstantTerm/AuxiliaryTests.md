# Smooth auxiliary tests and their normalized constant term

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.3.1, pp. 56–57, extend the constant term to auxiliary spaces with a central
character. The integral here is `AuxiliaryChart.constantTerm` from `Auxiliary`.
It uses the quotient group measures and the normalization of Waldspurger,
*La formule des traces locale tordue*, §5.4, p. 125. The test is upstairs.
The argument in the test is the conjugate of \(j(y)\sigma(u)\) by a lift of
\(k\), and the weight is \(\delta_P(\pi_Y y)^{1/2}\chi_0(k)\). The ambient
character \(\chi_0\) is independent of the prescribed character of the central
torus. See `Auxiliary.md` for the actions, projections and support convention.

`AuxiliaryTestsStatement` combines the following three assertions.

## Regularity in auxiliary charts

The first two assertions use a chart `A` over `P`, a continuous ambient
character and positive Haar measures on the two groups downstairs. The
quotient groups are second countable locally compact Hausdorff groups, with
Hausdorff twisted spaces. The groups upstairs are topological and the twisted
Levi space upstairs is locally compact. Assume that the projection of the
nonzero locus of the input is contained in a compact set. No equivariance is
needed for these regularity assertions, so they apply in particular to the
inputs of `AuxiliaryCentralStatement` with this support condition.

* `AuxiliaryLocallyConstantStatement` requires that a locally constant test
  have locally constant output when the modulus downstairs is locally constant.
* `AuxiliarySmoothStatement` uses second countable locally compact Hausdorff
  finite-dimensional real Lie groups upstairs with smooth twists, topological
  twisted spaces and a smooth homomorphism `A.i`. It requires that smooth
  inputs have smooth output in the left orbit charts of `SmoothFunction`.

The common support argument is downstairs. The closed embedding of the
product of the Levi space and radical, together with compactness of the
conjugating subgroup, bounds all contributing radical coordinates in one
compact set. Local constancy in the Levi variable can therefore be tested
uniformly over a compact parameter set. In real orbit coordinates one can
work with a compact set of lifts covering the conjugating subgroup, using
openness of the projection and local compactness upstairs. Translating the
Levi variable by \(m\) on the left translates the argument before conjugation
by `A.i m`. In these coordinates the ratio of the modulus to its value at the
origin is a continuous positive character of the Levi group upstairs. Indeed
`projectJ`, `projectLeft` and `left` identify the change in the radical action
with conjugation by the projection of `A.i m`. This explains the smooth
prefactor and the use of differentiation over compact parameters.

## Rational realization and comparison

`AuxiliaryRationalStatement` uses the data of `SimultaneousTransfer.AuxiliaryLevi`
over a characteristic zero nonarchimedean local field. Let `E` and `B` be the
ambient and Levi extensions, `L` their compatible Levi coordinates and `S`, `T`
the respective stable data. Assume `L.SameCharacter S T` and the Iwasawa
identity for `L.down.chart` with `S.dg`, `T.dg`.

The conclusion supplies the downstairs `LeviChart` and an `AuxiliaryChart` on
the specified groups of rational points. The downstairs modulus is locally
constant, and the factors `du`, `dk` satisfy the Iwasawa formula and recover
`L.down.chart` including its measures. The central group is the group of
rational points of `B.C`. The maps are `B.includeCenter`, the projections of
`E` and `B`, the upstairs inclusions, and the lift from `L.radical`. This
realization uses the kernel and openness properties of the extension actions
and the compatibility of the two central tori under `L.center`.

For **every** continuous ambient character there must then be a unique
complex-linear map `E.testSpace S.χ →ₗ[ℂ] B.testSpace T.χ` given by the
auxiliary integral. These are locally constant tests transforming by the
inverse central character and supported over a compact set downstairs.
When the ambient character is trivial the formula must equal `L.constant S`
pointwise, the test integral of `SimultaneousTransfer.AuxiliaryLevi`. This
uses the same radical lift and the same action through arbitrary lifts as
`SimultaneousTransfer.AuxiliaryTest`. The statement concerns tests and does
not assert stable orbital descent.
