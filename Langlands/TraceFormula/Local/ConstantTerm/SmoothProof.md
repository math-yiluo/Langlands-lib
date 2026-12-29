# Smoothness and estimates for the normalized constant term

`constantTermSmoothness` proves `ConstantTermSmoothnessStatement` of
`Langlands.TraceFormula.Local.ConstantTerm.Smooth`. The argument starts from
`LeviChart.constantTerm`, the normalized integral in `Basic` for the local
constant term of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, §I.3.1, pp. 56–57, with the formula of Waldspurger,
*La formule des traces locale tordue*, §5.4, p. 125. The proof below derives
the estimates from the chart hypotheses and real Lie group calculus.

## Charts and one-parameter subgroups

The models in the statement allow corners. The interior of the model range
is dense in that range, so an extended chart contains an interior point in
its target. Its inverse image is an interior point of the group. Left
translations are diffeomorphisms and act transitively. Thus every point
is interior. The extended charts consequently have open targets and give
a smooth atlas on the model vector space. The two identity maps between
the atlases are smooth by the chart criterion. This transfers the group
operations, the twists, the Levi map and smoothness of orbit functions.
The derivatives in the statement use only the underlying continuous
one-parameter subgroups and the actions, so changing the atlas leaves
them unchanged.

For a continuous one-parameter subgroup \(\gamma\), `curve_smooth` takes
a local inverse of the Lie exponential at zero. The exponential is smooth
and has identity derivative there by `BoundarylessExponential`. On a short
interval \([0,a]\) with \(a>0\), write \(L(s)=\log\gamma(s)\). Shrink the
interval so that \(2L(s)\) stays in the domain of injectivity of the
exponential. Squaring and injectivity give \(2L(s/2)=L(s)\). Consequently
\(\gamma\) agrees with the one-parameter subgroup of velocity \(L(a)/a\)
at \(a/2^n\) for every natural number \(n\). Their equalizer is an additive
subgroup with arbitrarily small positive elements and hence dense in
\(\mathbb R\). Continuity gives equality everywhere. The proof also uses the
converse construction `flow` of a continuous one-parameter subgroup with
any prescribed velocity, checked by differentiating the exponential at zero.

## Compact control and normalization

Write \(A(y,u,k)=k^{-1}j(y)uk\). For a compact \(S\subset X\), the union
of the inverse conjugates of \(S\) by \(K\) is compact as the continuous
image of \(S\times K\). Pull it back along the closed embedding
\((y,u)\mapsto j(y)u\). The two projections of the resulting compact set
give a compact \(T\subset Y\) and a compact set in \(U\). Taking the product
of the latter with \(K\) gives \(D\subset U\times K\). If \(A(y,u,k)\in S\),
then \(y\in T\) and \((u,k)\in D\). The output support assertion follows
for every function vanishing off \(S\), without a smoothness condition.
Integration can be restricted to the subtype \(D\). The radical measure is
finite on compact sets by its definition, since it is either a product of
Haar measures or zero. This suffices without the existence or uniqueness
part of the Iwasawa integration formula.

The automorphism `LeviChart.AdU` from `ModulusProof` acts on \(U\) by
conjugation by \(i(m)\). Both the action and inverse action are jointly
continuous. Its Haar modulus is continuous by
`automorphismHaarModulusContinuity`. Composition of automorphisms
multiplies moduli, so the positive square root defines a continuous
character with values in \(\mathbb C^\times\). It is smooth by
`finiteDimensionalUnitHomSmooth`. The identity `LeviChart.adU_left`
at \(my\) expresses \(\delta_P(my)^{1/2}\) as this character at \(m\) times
\(\delta_P(y)^{1/2}\), giving `factor_smooth`.

## Smoothness of the integral

Take \(S\) to be the closed support of \(f\). In the orbit chart at \(y\),
use the map \((u,k)\mapsto(k^{-1},uk)\) from \(D\) to \(G\times G\).
The function of \((m,g,h)\) obtained by evaluating \(f\) at
\(g i(m)\operatorname{ad}(j(y))(h)j(y)\) is jointly smooth by the
hypotheses. Its restriction along the displayed map gives
\(f(A(my,u,k))\). Apply `contMDiff_boundarylessWeightedIntegral` with
continuous weight \(\omega(k)\) and multiply by the smooth normalizing
factor. This argument requires no manifold structures on \(U\) and \(K\).

## Right derivative bounds

`Good` describes finite sums of kernels of the form
\[
 p(y)q(z) D_{l'} f(A(y,z)),\qquad z=(u,k)\in D,
\]
where \(p\) is smooth in orbit charts and \(q\) is continuous. In each
orbit chart the right derivative of a smooth function is an invariant
derivative of its coordinate function, using the velocity after applying
the twist at the origin. `contMDiff_groupDirectionalValue` gives smoothness
of this derivative. Thus the displayed kernels are continuous for smooth
inputs, also after any finite list of right derivatives of the input.

For right translation by \(\gamma(t)\) on \(Y\), the argument of \(f\)
is right translated by
\((uk)^{-1}i(\gamma(t))(uk)\). Its velocity in the group at the identity
is the tangent conjugation by \((uk)^{-1}\) of the velocity of
\(i\circ\gamma\). The map `groupTangentConjugation` depends smoothly on
the conjugator. Expanding the velocity in a fixed finite basis gives
continuous coefficients on \(D\). The chain rule and linearity of the
differential therefore express this derivative as a sum using the flows
of the basis vectors. Together with the derivative of \(p\) this gives
`Good.step`. The new kernel is independent of the choice of smooth input.

The subgroup law transports the pointwise derivative identity at zero to
all times. Joint continuity of the derivative kernel gives differentiation
in \(C(D,\mathbb C)\) by `hasDerivAt_of_compactPointwise`. Integration is
a bounded linear functional there. Composing and iterating in the order of
`iteratedRightDeriv` realizes every output derivative as the integral of a
kernel of the displayed class.

For each summand, bound \(|p(y)q(z)|\) on \(T\times D\). Add the bounds,
take the union of the finite sets of input lists and multiply the resulting
bound by the mass of \(D\). Including the empty list ensures that the common
upper bound \(a\) is nonnegative. Outside \(T\) all output derivatives vanish,
since the complement of \(T\) is open and right translation along a
one-parameter subgroup is continuous. This proves the estimate on all of
\(Y\) with constants independent of \(f\) and \(a\).
