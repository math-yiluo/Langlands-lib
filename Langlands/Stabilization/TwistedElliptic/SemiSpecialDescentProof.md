# Proof of the descent of the stable centralizer of a semi-special point

`semiSpecialDescent` proves `SemiSpecialDescentStatement` (module
`SemiSpecialDescent`): for a quasi-split chart `L` over a number field
\(F\) and a semi-special geometric point \(q\), the geometric stable
centralizer `L.stableInclusion q` has a `StableModel` over \(F\). This is the
implication "semi-special \(\Rightarrow\) \(I_{\delta^*}\) defined over \(F\)" of
Labesse, *Stable twisted trace formula: elliptic terms*, Lemma III.4.2, p. 503.
The route is Labesse's: the points of \(I_{\delta^*}\) are Galois stable, and a
Galois-stable closed subgroup descends.

Throughout, \(\bar F\) is the algebraic closure, \(G=G^*_{\bar F}\) is
`overClosure L.group`, \(\Theta\) is `L.twistClosure`, \(p\in G(\bar F)\) is the
rational point corresponding to \(q\) under `geomEquiv`, \(C\) is the full
centralizer `full L.reductiveClosure Θ p` of \(p\Theta\), and
\(\sigma\mapsto{}^\sigma x\) is coefficient conjugation
`GaloisPointComparison.rationalConjugate F F̄ L.group σ` on \(G(\bar F)\).

## General descent lemmas

In `Langlands.GroupScheme.Descent.GaloisInvariantClosedSubgroup`, for a field
\(k\), an algebraically closed extension \(K\) and a closed subgroup
\(i:H\to G_K\):

- `galoisTransport_range_eq`: the Galois transport of the range of \(i\) is the
  range of its Galois translate `radicalGaloisHom i σ`
  (`SubgroupFunctor.descentTransport_range`).
- `range_radicalGaloisHom_eq_of_points`: if \(H\) is reduced and locally of
  finite type and the \(K\)-points of the range of \(i\) are stable under every
  \({}^\sigma(\cdot)\), then every Galois translate of \(i\) has the same range as
  \(i\). For one inclusion, the translate's points lie in the range of \(i\) by
  `rationalConjugate_mem_galoisTransport_iff`, and
  `SubgroupFunctor.range_le_of_algClosed_points` upgrades points to subgroup
  functors. The other inclusion is the first one for \(\sigma^{-1}\), transported by
  \(\sigma\) (`galoisTransport_inv_apply`, `galoisTransport_monotone`).
- `rationalConjugate_mem_baseChange`: the \(K\)-points of the base change of a
  subgroup functor over \(k\) are stable under \({}^\sigma(\cdot)\), since its
  Galois transport is itself (`descentTransport_baseChange`).
- `rationalConjugate_mem_identityComponent_range`: let \(c:C\to G_K\) be a
  closed subgroup with \(C\) smooth and affine. If \({}^\sigma(\cdot)\) maps the
  points of \(C^\circ\) into the points of \(C\), then it maps them into the
  points of \(C^\circ\). The translate of \(C^\circ\to G_K\) has its points in
  \(C\), so it factors through \(c\)
  (`SubgroupFunctor.factorOfAlgClosedPoints`). Its source is connected
  (`connectedSpace_baseChange_of_isIso`), so the factorization lands in the
  identity component (`IdentityComponent.factor`).

The instances `galoisBaseMap_isIso`, `galoisTranslate_isReduced` and
`galoisTranslate_locallyOfFiniteType` record that a Galois translation is an
isomorphism of base schemes and keeps reducedness and finite type.

## The stable centralizer

- `StableModel.nonempty_of_points`: if the \(\bar F\)-points of the range of
  `L.stableInclusion q` are stable under every \({}^\sigma(\cdot)\), a
  `StableModel L q` exists. The inclusion is closed
  (`StableIndexCount.stableι_closed`) and its source is smooth, hence reduced
  (instance `stableReduced`). Hence `range_radicalGaloisHom_eq_of_points` and
  `Descent.GaloisInvariantClosedSubgroup.exists_descent` (\(\bar F/F\) is Galois)
  give a closed subgroup \(j:H_0\to G^*\) over \(F\) whose base change is the
  inclusion up to an isomorphism. The model is smooth by Cartier's theorem
  (`affineCartierSmooth`). Its range after base change is that of
  `L.stableInclusion q` (`SubgroupFunctor.range_iso_comp`).
- `twistedCenter_twistClosure`: the twisted centre \(Z(G)\cap G^\Theta\) is the
  base change of the twisted centre of `L.twist`. This combines
  `center_baseChange`, `FiniteOrderFixedComponent.endomorphismFixedSubgroup_baseChange`
  and `SubgroupFunctor.inf_baseChange`.
- `mem_carrier_iff_rationalCoeffEquiv`: membership of a point is tested
  equally on the identity of \(\operatorname{Spec}\bar F\) and on the spectrum of
  \(\bar F\) as an \(\bar F\)-algebra, through `ringTestSelfIso`.
- `rationalConjugate_mem_stable`: if `L.SemiSpecial q`, the points of
  \(I=I_{\delta^*}\) are stable under \({}^\sigma(\cdot)\). Take \(x\in I(\bar F)\).
  The product description in `stableCentralizer` (moved to rational points by
  the previous lemma) writes \(x=zd\) with \(z\) in the twisted centre and
  \(d\in C^\circ(\bar F)\). Then \({}^\sigma z\) lies in the twisted centre by
  `twistedCenter_twistClosure` and `rationalConjugate_mem_baseChange`. For
  \({}^\sigma d\) apply `rationalConjugate_mem_identityComponent_range` to
  \(c=C\). It remains to see that \({}^\sigma d'\in C(\bar F)\) for every
  \(d'\in C^\circ(\bar F)\), that is, \(p\,\Theta({}^\sigma d')\,p^{-1}={}^\sigma d'\)
  (`StableIndexCount.mem_full_iff`, `constantPoint_self`). Conjugating the
  equation for \(d'\) gives
  \({}^\sigma p\,\Theta({}^\sigma d')\,({}^\sigma p)^{-1}={}^\sigma d'\), because
  \(\Theta\) is defined over \(F\) (`rationalConjugate_naturality`). So
  \(p\,\Theta({}^\sigma d')\,p^{-1}=\zeta\,{}^\sigma d'\,\zeta^{-1}\) with
  \(\zeta=p\,({}^\sigma p)^{-1}\). Under `geomEquiv`, \(\zeta\) becomes
  \(q\,\sigma(q)^{-1}\), which lies in the centralizer of `L.J q` by the third
  condition of `SemiSpecial`. Also \({}^\sigma d'\) becomes
  \(\sigma(\cdot)\) of a point of `L.connectedPoints q` \(\subseteq\) `L.J q`
  (`baseChangeCoeffEquiv_rationalConjugate`), which stays in `L.J q` by the
  second condition. Hence \(\zeta\) commutes with \({}^\sigma d'\). Finally
  \({}^\sigma x={}^\sigma z\,{}^\sigma d\in I(\bar F)\), since the twisted centre and
  \(C^\circ\) lie in \(I\) (`stableCentralizer`).
- `StableModel.nonempty_of_semiSpecial` combines the last lemma with
  `StableModel.nonempty_of_points`. `StableModel.nonempty_of_isSpecialPoint`
  specializes to special points (`LPair.Special` contains `SemiSpecial`).
- `semiSpecialDescent` is `StableModel.nonempty_of_semiSpecial`.
