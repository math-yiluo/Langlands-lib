# Descent on nonarchimedean rational points

`RationalDescentStatement` specializes the normalized constant term to the
orbital quotients of `Langlands.Endoscopy.SimultaneousTransfer`. Its source
is Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.2.4, p. 34 and I.3.1, pp. 56–57. The test formula is the one in
Waldspurger, *La formule des traces locale tordue*, §5.4, p. 125. The page of
`Langlands.TraceFormula.Local.ConstantTerm.Basic` explains the choice of formula.

## Data and measure conventions

Work over a nonarchimedean local field of characteristic zero with affine
groups of finite type `G` and `M`, twisted by `α` and `β`. Use
`LeviCoordinates α β` for the connected reductive ambient group, its parabolic,
rational Levi and geometric unipotent radical, and their rational point
coordinates. In these coordinates the twisted inclusion is `j(y) = i(y) z`,
where `z` is the image of the Levi origin, and the radical action comes from
an algebraic automorphism. The ordinary case has identity twists and `z = 1`.
`Source α` and `Source β` specify the groups, characters, Haar measures and
regular orbital data on the two sides. Write `D` and `R` for these choices.

As in `SimultaneousTransfer.SourceRestriction`, the chosen product measures
satisfy Iwasawa integration for `D.dg` and `R.dg`. The Levi character is
the restriction of `D.ω`, which kills the radical. At each Levi point
strongly regular also in the ambient space, the inclusion identifies the
neutral centralizer subgroups on rational points and carries one chosen
Haar measure to the other. This uses the neutral centralizer convention
of `Source.normalized`. All comparisons keep these source data fixed.

## Statement

Both families of regular weighted orbital integrals converge absolutely
on Schwartz–Bruhat tests. Write `h` and `k` for the convergence proofs.
There is a unique complex-linear map

`T : (D.tests h).Q → (R.tests k).Q`

with the following properties for **every** `L'` with the same `i` and `j`
and satisfying `SourceRestriction L' D R`, including the original coordinates.

1. There exists a twisted `LeviChart P` realizing `L'`. The predicate
   `Realizes` requires equality of the Haar modulus with `L'.modulus`,
   the normalized absolute determinant of the action on the radical Lie
   algebra. The modulus is locally constant. Some Haar measures `du` and
   `dk` satisfying the Iwasawa formula make `P.parabolicChart` equal to
   `L'.chart`, including the positive square root and both measure factors.
2. For every class `x` and every `p` strongly regular on both sides,
   evaluation of `T x` at `p` equals evaluation of `x` at `j(p)`. These
   evaluations include the respective square roots of the absolute
   discriminants. They use `weightedOrbit`, hence vanish if the character
   is nontrivial on the integrating subgroup.
3. For each such realization and every Schwartz–Bruhat test `f`, there is
   a Schwartz–Bruhat test `g` on the Levi with
   `g(y) = P.constantTerm D.dg R.dg D.ω f y` for every `y` and
   `T [f] = [g]`.

The quotients here use **all** strongly regular orbital integrals of each
group. Thus varying the parabolic and the compact subgroup within these
choices gives the same map on the full quotients. Equality of the resulting
test functions is unnecessary. The statement takes the algebraic Levi
coordinates and compatible choices as inputs. It includes realization,
convergence and descent as conclusions.

## Relation to the orbital comparison

The product embedding in the twisted chart gives the group product
embedding by fixing an origin and using its adjoint automorphism of the
radical. The image of this product times the compact subgroup is closed.
Iwasawa integration gives it full Haar measure, so it is the whole group.
The prescribed change of radical Haar measure identifies the square of
the positive root with the Haar modulus. `SimultaneousTransfer.leviJacobian`
identifies this square with the Lie determinant.

`Source.convergence` uses semisimple orbit properness and weighted
integrability. `SourceRestriction.descent` uses the commutator Jacobian,
the discriminant comparison, the parabolic test and orbital identities
and separation by the common regular locus. In particular,
`SimultaneousTransfer.leviSeparation` allows comparison of the induced
maps for two choices by testing at common regular points alone. The
equality of the inclusions `j` identifies these loci and their ambient
evaluation points. `ConstantTermParabolicStatement` relates the test
formula in this argument to `LeviChart.constantTerm` with its derived
measure.
