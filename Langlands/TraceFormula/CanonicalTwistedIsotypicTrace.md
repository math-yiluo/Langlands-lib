# Twisted traces on the isotypic components of a compact canonical quotient

Let \(G\) be a connected reductive group over a number field \(F\), let \([G]=A_G\,G(F)\backslash G(\mathbb A_F)\) be the canonical quotient of `AdelicRestrictionSplitCentreCanonical` with its measure `canonicalMeasure F G`, and let \(R\) be the right regular representation of \(G(\mathbb A_F)\) on \(L^2([G])\) (`canonicalL2BoundedRightAction`). Let \(\theta\) be a continuous automorphism of \(G(\mathbb A_F)\) that satisfies the hypotheses of `CanonicalCompactTwistedTraceExpansion`: it preserves the norm-one subgroup and the subgroup \(A_G\,G(F)\), its restriction to the norm-one subgroup preserves the rational norm-one subgroup, and the induced automorphism of the norm-one rational quotient preserves its Haar measure.

This module packages the twist \(I_\theta\varphi=\varphi\circ\theta^{-1}\) as a unitary operator on \(L^2([G])\) satisfying \(I_\theta R(g)=R(\theta g)I_\theta\). When \([G]\) is compact, it writes the trace of \(R(f)\circ I_\theta\) as a sum over the isotypic components of \(R\) that \(I_\theta\) maps to themselves. The isotypic components group each irreducible constituent with all its multiplicity, so no multiplicity one is assumed.

## Declarations

- `canonicalIntegratedAction_mem_of_invariant`: let \(Q\) be a closed subspace of \(L^2([G])\) invariant under every \(R(g)\), and let \(f\) be integrable for the Haar measure of \(G(\mathbb A_F)\). Then the integrated action \(R(f)=\int f(g)R(g)\,dg\) (`canonicalIntegratedAction`) maps \(Q\) into \(Q\).
- `canonicalTwistIsometry F G hG θ hN hC hR hθν` is \(I_\theta\) as a linear isometric equivalence of \(L^2([G])\). By `canonicalTwistIsometry_apply` it is, by definition, the Library's `twistOperator`, which pulls a function on \([G]\) back along the inverse of the automorphism of \([G]\) induced by \(\theta\).
- `canonicalTwistIsometry_rightAction`: \(I_\theta(R(g)\varphi)=R(\theta g)(I_\theta\varphi)\) for every \(g\in G(\mathbb A_F)\) and \(\varphi\in L^2([G])\).
- `canonicalTwistedIntegratedAction_eq`: the operator `canonicalTwistedIntegratedAction` of `CanonicalCompactTwistedTraceExpansion` is the composition \(R(f)\circ I_\theta\).
- `canonicalTwistedIntegratedAction_hasSum_isotypic`: suppose \([G]\) is compact, \(f\) is Haar integrable and \(R(f)\circ I_\theta\) is trace class. Then there is a set \(\mathcal A\) of irreducible invariant subspaces of \(L^2([G])\) such that
  - \(L^2([G])\) is the Hilbert sum of the members of \(\mathcal A\), and each member is unitarily equivalent to only finitely many members;
  - the isotypic components \(C(b)\) (`unitaryIsotypicComponent`, for the unitary equivalence classes \(b\) of members of \(\mathcal A\)) are closed and form a Hilbert sum;
  - there is a map \(\tau\) of the classes with \(I_\theta(C(b))=C(\tau b)\) for every \(b\);
  - with \(\operatorname{tr}\) the operator trace `operatorTrace` and \(X|_{C(b)}\) the compression `summandCompression` of \(X\) to \(C(b)\),
\[
\operatorname{tr}\bigl(R(f)\circ I_\theta\bigr)=\sum_{b\,:\,\tau b=b}\operatorname{tr}\bigl((R(f)\circ I_\theta)|_{C(b)}\bigr),
\]
    the sum converging as a `HasSum`.

## Proof

For the invariance of \(Q\), `canonicalIntegratedAction_apply` writes \(R(f)x\) as the Bochner integral \(\int f(g)\,R(g)x\,dg\). Since \(Q\) is closed it equals \(Q^{\perp\perp}\), so it suffices to show that \(R(f)x\) is orthogonal to every \(y\in Q^\perp\). If \(g\mapsto f(g)R(g)x\) is integrable, `integral_inner` gives \(\langle y,R(f)x\rangle=\int f(g)\langle y,R(g)x\rangle\,dg=0\), because each \(R(g)x\) lies in \(Q\). Otherwise the Bochner integral is \(0\) by `integral_undef`.

The operator \(I_\theta\) is `quotientTwistIsometry` of `QuotientTwistIsometry` for the closed subgroup \(A_G\,G(F)\), with the Borel structure `canonicalQuotient_borelSpace` and the measure preservation `measurePreserving_canonicalQuotientAutomorphism_symm`. Its covariance is `quotientTwistIsometry_rightRegular`, which uses the right invariance `canonicalMeasure_rightInvariant` of the canonical measure. The two sides of `canonicalTwistedIntegratedAction_eq` agree pointwise by definition.

For the trace, `canonicalCompactL2Decomposition` gives the set \(\mathcal A\), the Hilbert sum and the finite multiplicities on the compact quotient, and `L2Factorization.inner_Rb` shows that \(R\) preserves the inner product. The theorem `hasSum_unitaryIsotypic_twistedTrace` of `IsotypicTwistPermutation`, applied with \(U=I_\theta\) and the operator \(X=R(f)\), which preserves every closed invariant subspace by the first declaration, gives the map \(\tau\), the closedness and Hilbert sum of the components, and the sum over the classes fixed by \(\tau\).

## Source

Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*, Publications mathématiques de l'IHÉS 73 (1991), registered as `clozel-1991-selfdual-galois`. In §4.3, (4.6), printed p. 122, Clozel writes the trace of \(R(\varphi)I_\theta\) on \(L^2(U(F_c)\backslash U(\mathbb A_c))\), for a CM field \(F_c\) with totally real subfield \(F\) and \(\operatorname{Res}_{F_c/F}D^\times\) acting by right translation, as a sum of \(\operatorname{trace}(\pi(\varphi)I_\theta)\) over the representations \(\pi\) fixed by the conjugation \(\theta\) that the unitary \(F\)-form defines; in §4.4, (4.18), printed p. 129, the same trace is the sum of \(\operatorname{trace}(\eta(\varphi)I_\theta)\) over the \(\theta\)-fixed \(\eta\) occurring in \(R\). This module proves this spectral expansion on the canonical quotient for any automorphism \(\theta\) satisfying the hypotheses above, not only for Clozel's involution; the module `HarrisClozelTwistedIsotypicTrace` specializes it to the division group. Each \(\eta\) is grouped with its multiplicity into one isotypic component, and the full operator \(R(f)\circ I_\theta\) is compressed to the fixed components. The module does not use strong multiplicity one and does not treat the projection of \(I_\theta\) to spherical vectors on p. 130. The compact-quotient decomposition it uses is `canonicalCompactL2Decomposition`, which follows Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples p-adiques* (1984), §B.1. The quotient \([G]=A_G\,G(F)\backslash G(\mathbb A_F)\) is that of Getz and Hahn, *An Introduction to Automorphic Representations* (2024), (2.21), printed p. 69, registered as `getz-hahn-2024-automorphic-representations`, and the pullback \(I_\theta\) is their (18.33), printed pp. 486–487.
