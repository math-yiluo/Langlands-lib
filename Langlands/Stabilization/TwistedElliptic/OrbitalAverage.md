# Central averaging and transfer

Labesse (2004), V.4, pp. 528–529, compares the stable orbital integral on the endoscopic central form with the character orbital integral on the special space. The two kinds of matching here distinguish the comparison at rational elements in Definition V.4.1 from a sufficient condition for the comparison of **averages** used in the proof of Theorem V.4.2.

`MatchesAtConorms` is the unaveraged equality, expressed for admissible triples, rational points linked to their conorms and every normalized chart at such a point. The relation `Links` allows transport to a representative of an equivalent marked pair and passage to a stably conjugate rational point. Test function conditions are separate hypotheses.

`MatchesTranslates` imposes the same equality for each $z\in A_L$, with the two test functions replaced by

$$f_z(x)=f(zx),\qquad g_{n(z)}(y)=g(n(z)y).$$

Here $n$ is the split conorm. Evaluation at the identity gives the original comparison (`at_one`). If $A_L$ is trivial the reverse implication holds by `of_trivial_centre`. The module makes no general deduction of matching for arbitrary split translates from matching at rational points.

## Proof of the averaging formula

`Origin.fixed` shows that the positive centre of the endoscopic group is fixed by the adjoint automorphism at the chosen origin. Restricted to any central split torus the automorphism preserves its inclusion on rational points, as seen after extension to the algebraic closure. Injectivity of extension and detection of morphisms from split tori by rational points give equality of morphisms. Thus the positive adelic images of all these tori consist of fixed points.

The hypotheses of `OrbitalAverage.Inputs` supply geometric and measure comparisons. `special` and `stable` pass the split averages through the respective integrals of V.3 and V.2. Both use the same Fubini argument. The map from the product of the split component and the integration space to the adelic group is proper. The inverse image of the compact support therefore bounds the support of the joint integrand. The continuous weights are independent of the split coordinate. Local compactness, second countability and finiteness on compact sets give integrability and allow interchange of integration. For `stable`, the calculation uses the chart at the rational origin and `Origin.fixed` to apply the properness in `Kappa.Geometry`.

`averaged` first moves the endoscopic average outside the orbital integral. The change of variables of `EndoscopicMeasure` contributes exactly $c(L,H)$. Matching the translated integrands and moving the original average inside the special orbital integral gives

$$O^1_\gamma(g_0)=c(L,H)\,O^{\kappa^*}_{\delta^*}(f_0).$$

`expansion` applies `EndoscopicExpansion.of_averaged_matching`. It proves the identity with convergence conditional on the stated geometric results, the pair expansion and matching on corresponding translates.
