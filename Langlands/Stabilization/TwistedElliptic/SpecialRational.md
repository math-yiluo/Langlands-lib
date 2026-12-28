# Descent of the special adelic space and comparison at a rational prenorm

`specialSpaceStatement` proves `SpecialSpaceStatement` from `SpecialSpace`.
For a special point and a connected enlargement, admissibility, the endpoint
and the relative abelianized class descend to the geometric adelic cosets.
At a rational prenorm the translated base point has trivial class, and
the original adelic homogeneous space identifies with the special space
by a bijection preserving endpoints. This is the comparison in Labesse,
*Stable twisted trace formula, elliptic terms* (2004), §§IV.2 and V.3,
pp. 513–514 and 525–526. We use the notation of `SpecialSpace.md` and
`SpecialDescent.md`.

## The comparison inputs

Suppose \(p=\delta\) is rational and quasi-semisimple, \(w\) carries it
to the special point, and its translated cochain is the cochain of a
special pair at that point. `SpecialRational.ComparisonInputs P D hG p w`
collects the results of three geometric arguments.

* `rationalBasePoint` makes \(j(w)\) a transporter to the adelic point of
  \(\delta\) and gives a factorization representing the trivial class.
* `rationalCosetCorrespondence` gives a corresponding admissible point
  \(x\) for each adelic coset \(c\) of the stable centralizer of \(\delta\).
  The points corresponding to \(c\) form exactly the coset \(I_1^*(B)x\).
  Every admissible point corresponds to a unique adelic coset. Here
  `Enlargement.Corresponds` tests \(y\mapsto j(w)j(\psi(y))\) on local
  representatives over the geometric adeles.
* `rationalCosetEndpoint` identifies the endpoints of \(c\) with the
  points to which \(x\) is a transporter.

## The proofs

`rationalComparison_of_inputs` uses `SpecialDescent.descent_of_inputs`.

* Base point. By `Descent`, the coset of \(j(w)\) is a point \(a\) of the space.
  Its endpoint is the adelic point of \(\delta\), since every representative is a
  transporter exactly to the endpoint. Its class is trivial, because every
  factorization of \(j(w)\) represents the same class
  (`transporter_class_of_inputs`) and one represents \(1\).
* The bijection. Choose for each adelic coset \(c\) a corresponding admissible
  point \(x_c\), and send \(c\) to the coset of \(x_c\). The inverse sends a point
  of the space to an adelic coset corresponding to a representative. By
  `corresponds_iff` and `coset_unique` the two maps are inverse to each other, and
  \(x\) lies in the image of \(c\) exactly when \(c\) corresponds to \(x\).
  `endpoint_iff`, with the characterization of the endpoint in `Descent`, matches
  the endpoints.

`specialSpace_of_inputs` concludes `SpecialSpaceStatement` from these inputs and
those of the descent, for all enlargements and inner forms.
`specialSpaceStatement_of_statements` assembles the seven statements of
`TransporterInputs` through `TransporterConcrete.Inputs.of_statements` and
uses the six statements of `SpecialSpaceInputs`. It applies the results of
`EnlargementContinuity`,
`EnlargementConjugation`, `AdelicChartDescentProof`, `EnlargementCoverPoints`,
`EnlargementCoverKernel` and `EnlargementCentreProof`.
Finally, `specialSpaceStatement` supplies `enlargementToralLift`,
`enlargementAdelicFactorization` and the three comparison results above.
