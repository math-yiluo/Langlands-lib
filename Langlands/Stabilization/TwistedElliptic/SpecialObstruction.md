# The obstruction to a nonzero special character sum

In Labesse (2004), Proposition V.3.1, pp. 526–527, the first assertion
is that a nonzero sum over the characters with prescribed bracket forces
the special point to have a rational preimage. There are two different
quotients of the relative abelianized cohomology group `R.ClassH0` in
this argument. Write \(j\) for the projection from `R.AdelicH0` and
\(i\) for `R.ambientToClasses`, which factors through \(j\).

* `R.DefectGroup` is the cokernel of \(j\). Its characters pull back
  to the subgroup `R.K₀`. The exact sequence on p. 527 identifies the
  cokernel with the locally trivial kernel in degree one.
* `R.E` is the cokernel of \(i\). This is where the obstruction set
  `P.obs D δ` of Theorem IV.2.2 (p. 514) takes its values.

## Cohomological statement

For a special point in the quasi-split chart of a twisted inner form
of a connected reductive group over a number field, and any stable
model and torus resolution, `SpecialObstructionStatement` asks for
the following properties.

1. `R.Separation` asserts finiteness of `R.DefectGroup` and `R.K₀`,
   and that a class killed by every character in `R.K₀` belongs to
   the image of \(j\). The finiteness input in V.3.1 is Labesse (2001),
   Lemme 2.5, p. 415, on the kernels of localization for complexes
   of groups of multiplicative type.
2. For each enlargement, `P.Variation D` says the classes of any two
   transporters differ by an element of the image of \(j\). Moreover,
   given a transporter \(a\) and \(t\) in `R.AdelicH0`, there exists a
   transporter \(b\) with the same endpoint at every infinite place and
   \([b]/([a]j(t))\) in the image of \(i\). This states the consequence
   of IV.1.2 and IV.1.4 (pp. 510–512) used for the correction in V.3.1.
   Equality modulo the ambient image suffices for IV.2.2.

## Proved implication

`Enlargement.Volume.prenorm_of_nonzero` assumes these two properties,
`P.Descent D` and `LanglandsCriterionStatement`. The proof first excludes
an empty transporter space since every orbital integral would vanish.
By `constant_of_variation`, each character in `R.K₀` has constant value
on that space. If this value differed from one, `Volume.sum_zero` would
give cancellation by reindexing the matching characters. Thus separation
puts the class of any chosen transporter in the image of \(j\)
(`Volume.class_of_nonzero`). This step uses only the separation clause.

If the class is \(j(t)\), `Enlargement.correct` applies variation with
\(t^{-1}\). The new class belongs to the image of \(i\), so by descent
the new endpoint has trivial obstruction and has the specified prenorm
locally everywhere. The Langlands criterion now supplies a rational point
with that special prenorm. The implication uses the totalized sum in
`Volume.characterSum` and makes no assertion of summability.
