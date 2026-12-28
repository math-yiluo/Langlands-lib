# The class of a transporter obtained from a global prenorm

The reverse implication in Labesse, *Stable twisted trace formula,
elliptic terms* (2004), Theorem IV.2.2, p. 514, uses the trivial class
of a geometric representative. The change of representative by an
adelic point is the right translation of §V.3, pp. 525–526.
`globalPrenormObstruction` proves `GlobalPrenormObstructionStatement`
using `rationalBasePoint`, `innerLaws` and `translateLaws`.

`QuasiSplitChart.stable_le_J_of_pair` from `CriterionProduct` gives
\(I_q\le J_q\) whenever the point preserves a Borel pair.

## Keeping the geometric factor

Use the notation of `CriterionReduction`. Let
\[
X=j(\operatorname{diag}(x_0)\psi(\operatorname{ext}y)^{-1})
\]
be a transporter for \(\delta,q\). Assume \(q\) is special and
\(a_\sigma=x_0u_\sigma\sigma(x_0)^{-1}=b_\sigma c_\sigma\) with
\(b_\sigma\in Z(J_q)\) and \(c_\sigma\in I_q\) on geometric points.
We need a class calculation for this particular \(X\).

`Enlargement.rational_of_prenormTransporter` keeps \(x_0\) fixed in the
rationality argument. `diagonal_of_prenormTransporter` gives
\[
 \varphi(y^{-1}\delta\theta(y))
  =\operatorname{diag}(x_0^{-1}q\,\theta^*(x_0)).
\]
By `exists_rational_of_phiAdelic_eq_diagonal`, this yields a rational
point \(p\) with \(x_0\varphi(p)\theta^*(x_0)^{-1}=q\).
`twistedInnerForm_forall` gives descent for \(a\). Replacing the cochain
of a special pair at \(q\) by \(a\) gives another special pair there.
Indeed, `CriterionRational` supplies local constancy and the defect
calculation, \(I_q\le J_q\) gives membership in \(J_q\), and the central
factor \(b_\sigma\) has no effect on conjugation of \(I_q\).

## From the base point to the specified representative

`RationalQuasiSemisimple.rationalQuasiSemisimple` applies to \(p,x_0\) and the new
special pair. Thus `rationalBasePoint` gives a factorization
of \(j(\operatorname{diag}(x_0))\) representing \(1\).

`Enlargement.represents_ambient_of_base` uses two results of
`SpecialBracketReductionProof`. The inner laws give an inner
abelianization \(z\) of \(y^{-1}\) by `TorusResolution.exists_hasInnerAb`.
Using these laws and the lifted conjugation laws in the enlargement,
`Enlargement.represents_translate` produces a factorization of
\[
 j(\operatorname{diag}(x_0))\, j(\operatorname{linearPart}(y^{-1}))
\]
representing \(1\cdot\operatorname{ambientToClasses}(z)\).
The linear part of the chart map cancels its origin, so this product
of adelic points is exactly \(X\) by `Enlargement.prenormTransporter_eq`.
The translated factorization therefore realizes the required ambient image
on \(X\) itself, without passing to the quotient of transporters.

## Deduction of the criterion

`Enlargement.hasProductTransporter_iff_hasGlobalPrenorm` holds independently
of the two sets of conjugation laws. The implication
from a product transporter follows from `hasGlobalPrenorm_of_product`.
For the converse, take the special pair belonging to the global prenorm.
The rational base-point assertion gives a transporter for the rational
point. `Enlargement.isTransporter_of_base` changes the adelic conjugator
using `phiAdelic_conj`. The discrepancy is independent of that conjugator
by `discrepancy_prenormTransporter`, so both locally constant witnesses
carry over unchanged.

`Enlargement.one_mem_obs_of_hasGlobalPrenorm` combines the equivalence with
`hasProductTransporter_iff`. This supplies a transporter with the geometric
discrepancy factors needed in `globalPrenormObstruction`. The ambient
representative gives the unit in the obstruction set by `one_mem_obs_iff`.
Only specialness of the point is needed from the local hypothesis.

`langlandsCriterion_of_comparison` deduces the full equivalence under the
single hypothesis `TrivialObstructionTransporterStatement`. In the forward
direction `one_mem_obs_iff` gives a transporter with ambient class and this
hypothesis gives the product transporter, hence a global prenorm.
Using the transporter supplied at the rational base point avoids a
separate calculation of the centralizer of \(I_q\) in \(J_q\).
