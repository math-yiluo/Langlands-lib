# The central factor in a matrix realization

Fix an ambient matrix realization over a continuous projection
$p:W\to\Gamma_F$ and an endoscopic torus. For a full lift $M$ of a
total cocycle, `MatrixRealization.matrixFactor` embeds its central
factor through the chosen dual torus. `isCocycle_matrixFactor` proves
the `Endoscopy.Data.IsCocycle` conditions of the matrix model.

The argument uses the centre criterion in `MatrixPairing` and
`TorusDual.sc_iff` to identify the kernel of restriction to the
simply connected torus with the matrix centre. For an arbitrary
element of the extension, `MatrixRealization.outer` compares its
conjugation with a Galois lift. The lemma `conj_eq_of_lift` makes this
action independent of the lift on central elements. The full-torus
cocycle equation therefore gives the required matrix equation.
For continuity, a fixed change of basis diagonalizes the torus.
Each weight evaluates the central factor continuously by
`FullLift.continuous_factor`. Continuity of `diagUnit` and conjugation
gives continuity of the matrix-valued function.

## Cohomology comparison

Equality of the two ambient restrictions in `AmbientClass` supplies
one central cochain relating the two factors. Its embedded point
relates the matrix cocycles in the sense of `Endoscopy.Data.Cohomologous`.
Conversely, when the matrix extension projects onto $W$, write a
matrix coboundary witness as an embedded central point. For each $w$,
evaluate the coboundary equation at a lift and use injectivity of the
torus embedding. This recovers the torus equation for the same point
at every $w$, hence equality of ambient restrictions by
`FullLift.ambientClass_eq_iff`. This comparison concerns the central
cocycles. Constructing an endoscopic subgroup also requires the
twisted centralizer and splitting conditions of `EndoscopicDatum`.
