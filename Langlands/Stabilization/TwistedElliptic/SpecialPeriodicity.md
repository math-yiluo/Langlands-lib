# Periodicity of special κ-orbital integrals and summability

Labesse (2004), §V.3, pp. 525–527, integrates \(\kappa^*(x)\,e(I_x)\,f(\delta_x)\)
over the special space \(A(\mathbb A_F,\delta^*,L)\) against its Tamagawa measure.
Proposition V.3.1 then sums these integrals over the characters \(\kappa^*\) with
bracket \(\omega\). The comparison `Enlargement.Volume.comparison_of_summable` in
`SpecialComparison` takes the summability of that series as a hypothesis. This module
derives summability from a proposed property of the κ-orbital integrals called
*periodicity*. The module states this additional hypothesis as
`SpecialPeriodicityStatement` and proves the conditional reduction.

## Periodicity

`Enlargement.Volume.Periodic dx f` holds when there is a subgroup \(U\) of the relative
classes `R.ClassH0` with the following two properties.

* the join of \(U\) with the image `R.ambientToClasses.range` of the ambient
  abelianized cohomology has finite index.
* for every character \(\kappa\) of the classes and every \(u\in U\),
  \(O^\kappa(f)=\kappa(u)\,O^\kappa(f)\), where \(O^\kappa(f)\) is
  `dx.orbital κ f`.

Write \(C=\) `R.ClassH0`, \(B=\) `R.ambientToClasses.range`, and
\(\pi:C\to C/B\) for the quotient map. The quotient `R.E` is the group
written \(E(I,G;\mathbb A_F/F)\) in Labesse. Since
\(\pi^{-1}(\pi(U))=B\vee U\), the first condition is equivalent to finite
index of \(\pi(U)\) in `R.E`. If `R.E` is compact, openness of \(\pi(U)\)
would suffice by the finite subcover property applied to its cosets.
The definition requires no openness of \(U\) in \(C\).

For the second condition, suppose the weighted measure \(e(a)f(\delta_a)\,da\)
has a finite complex pushforward \(\mu\) to \(C\) along `P.classOf D`, with
\(O^\kappa(f)=\int_C\kappa(c)\,d\mu(c)\). Translation invariance of \(\mu\)
under \(U\) would give the desired identity by integrating
\(\kappa(uc)=\kappa(u)\kappa(c)\). The definition asks directly for this
identity of integrals.

### Origin

Labesse (2001), §3.3, pp. 427–429, motivates the finite-index condition.
After Lemma 3.8 he describes integration over the fibres
\(I_\eta(\mathbb A_F)\backslash G(\mathbb A_F)\) and then over
\(D(I,G;\mathbb A_F)\). The proof of Theorem 3.9 uses Fourier inversion on
the compact cokernel \(E(I,G;\mathbb A_F/F)\). Its characters pull back to
characters in `R.K₁`, trivial on \(B\) and hence constant along the ambient
orbits. This passage retains only the coefficients for those characters.

The orbital integrals of Labesse (2004), §V.3, p. 526, involve characters
on the relative classes. Covariance under a common \(U\) for **all** such
characters, before taking the quotient by \(B\), is an additional proposed
input. The inversion on the cokernel alone does not establish it. The
same input is proposed separately for each fixed central average.

There may be infinitely many characters trivial on \(U\). The finiteness
argument fixes a bracket \(\omega\) and uses the detection hypothesis from
`SpecialBracketStatement`. Among matching characters with nonzero terms,
the ratios to any one of them annihilate \(B\vee U\), whose annihilator
is finite.

## Statement

`SpecialPeriodicityStatement` uses the following hypotheses of `SpecialComparisonStatement`.

* A connected reductive group over a number field with a twisted inner form chart.
* An elliptic special point, a model for its stable centralizer, a torus resolution and
  an enlargement with a Tamagawa volume `dx`.
* A quasi-semisimple origin and a `SplitRegular` twist.

For every test function \(f\) (`IsTest`), it asserts `dx.Periodic f`. It also asserts
`dx.Periodic (fixedAverage dz f)` for every measure `dz` on the positive twisted centre
with `IsTwistedHaar`. The subgroup \(U\) may depend on the function.

## Proofs in the module

* `finite_annihilator`. Let \(N\) be a subgroup of finite index in a commutative topological
  group. Only finitely many continuous characters are trivial on \(N\). Such a character
  factors through the finite quotient. Composing with `Circle.toUnits` embeds it injectively
  into the homomorphisms from a finite group to \(\mathbb C^\times\), which Mathlib shows
  are finitely many.
* `TorusResolution.innerMatches_div`. If \(\kappa\) and \(\psi\) both match \(\omega\),
  then \(\psi/\kappa\) matches the trivial character.
* `Enlargement.Volume.eq_one_of_periodic`. Under the covariance, \(O^\kappa(f)\neq0\)
  forces \(\kappa(u)=1\) for \(u\in U\). This follows by cancelling \(O^\kappa(f)\).
* `Enlargement.Volume.finite_support`. Assume periodicity, and assume that every
  character matching the trivial character lies in `R.K₁`. Then only finitely many
  characters in the fibre `R.Fibre D ω` have a nonzero term. If no term is nonzero, there
  is nothing to prove. Otherwise fix \(\kappa_0\) with a nonzero term. The map
  \(\kappa\mapsto\kappa/\kappa_0\) is injective. For each \(\kappa\) with a nonzero
  term the ratio satisfies two conditions.
  * \(\kappa/\kappa_0\) lies in `R.K₁` by `innerMatches_div`, so it is trivial on the
    ambient image.
  * It is trivial on \(U\) by `eq_one_of_periodic`, applied to \(\kappa\) and to
    \(\kappa_0\).

  So \(\kappa/\kappa_0\) is trivial on the join, and `finite_annihilator` applies.
* `Enlargement.Volume.summable_of_periodic`. A family with finite support is summable.
* `specialComparison_of_periodicity`. This theorem proves `SpecialComparisonStatement`
  from `SpecialPeriodicityStatement` and the seven inputs of `comparison_of_summable`.
  Those inputs are
  `SpecialObstructionStatement`, `SpecialSpaceStatement`, `LanglandsCriterionStatement`,
  `RationalTransportStatement`, `AdelicAbelianizationStatement`, `SpecialBracketStatement`
  and `SpecialMeasureStatement`.
  * The second assertion of `SpecialBracketStatement` says that characters matching the
    trivial character lie in `R.K₁`.
  * Periodicity for \(f\) and for each fixed central average then gives the summability
    that `comparison_of_summable` needs, and that theorem is applied to both functions.
