# Independence of the representative in a fixed connected enlargement

`Langlands.Stabilization.TwistedElliptic.ChangeRepresentative` defines `AdelicPair.CosetClass`.
It is `TorusResolution.HasAb` with the enlargement \(P\) fixed. Its witnesses consist of a
point \(x\) presenting the coset and a class computed at that point (`RepresentativeClass`).
The equivalence `hasAb_iff` is definitional. This is an internal step in checking that the
construction of `AdelicAbelianization` descends to the homogeneous space of `AdelicCosets`,
using the connected model of Labesse (2004), IV.2, pp. 513–514.

`existsUnique_cosetClass` assumes the geometric inputs of `AdelicFactors` and
`RepresentativeClass`, as well as the comparison `P.Comparison` between adelic cosets and
Galois-fixed geometric cosets. Under these assumptions each adelic coset has exactly one
class computed with \(P\). The proof preserves the actual cochains of a representative
through two specific changes of factors.

## Conjugation notation

For a relation satisfying `LiftedConjugation.IsAction`, `act` selects the unique output at
each input, and packages the resulting map as a group endomorphism using multiplicativity.
The lemmas `spec` and `of_rel` express the graph property. `comp`, `comp_eq`, `inner` and
`gal` follow from the action laws by uniqueness. Write \([b]\) for this map on either cover,
\(\rho\) for the stable projection, \(\ell\) for `R.lift`, \(s\) for the inclusion of the
stable covering torus, and \(b_\sigma\) for `B.toral σ`. In the formulas below, toral
points are identified with their images when multiplying points of the enlarged group.

## Changing the stable lift

For \(x'=\rho(Y)x\), `Factors.leftCover` sets
\[
 c_\sigma=[b_\sigma] ({}^\sigma Y),\qquad X'=\ell(Y)X,\qquad
 k'_\sigma=Y k_\sigma c_\sigma^{-1},
\]
leaving both toral factors unchanged. The correction \(c_\sigma\) is locally constant
because its two inputs are. Projecting the correction verifies the discrepancy formula.
The toral product identity in `LiftedCocycle` gives
\[
 [b_\sigma] ({}^\sigma c_\tau)
  =s(d_{\sigma,\tau})c_{\sigma\tau}s(d_{\sigma,\tau})^{-1}
\]
by composition and inner conjugation (`correction_mul`). Inserting this identity into the
stable defect equation cancels the corrections. In the ambient equation the new lifted
conjugate is \(\ell(c_\sigma)\) times the old one by compatibility with \(\ell\).
This cancels the inverse correction in \(\ell(k'_\sigma)\), proving `leftCover_defects`.

## Multiplication by a stabilizer torus point

For \(x'=b x\) with \(b\) in the enlarged stabilizer torus, `Factors.leftTorus` uses
\[
 X'=[b]X,\qquad t'=bt,\qquad k'_\sigma=[b]k_\sigma,\qquad
 b'_\sigma=b b_\sigma({}^\sigma b)^{-1}.
\]
The last equation is implemented directly in the stabilizer torus. The cochains are locally
constant by composition, multiplication and local constancy of the torus orbit. Since
\(b'_\sigma{}^\sigma b=b b_\sigma\), applying \([b]\) to either original defect equation
gives the corresponding equation for the new factors. This uses Galois compatibility of the
actions, functoriality of the lift and the hypotheses that toral conjugation fixes the
respective covering tori. The quotient kills \(b\), so the third component of the triple
also stays fixed (`leftTorus_triple`).

## Descent to the coset

If \(y x^{-1}\) is in the enlarged stabilizer, `stable_decomposition` expresses it as
\(\rho(Y)b\). Applying the torus change and then the cover change proves
`RepresentativeClass.of_same_coset`. The comparison identifies any two presentations of
the same coset in \(P\) in the left quotient. Choose a representative of that quotient
class, factor it using `nonempty_factors`, and apply `existsUnique_representativeClass`.
Every competing class transports back to this same point and hence is equal to the chosen
class. The argument keeps \(P\) fixed throughout.
