# Torus resolutions of a closed model of the stable centralizer

Let \(F\) be a number field, `L` a quasi-split chart over \(F\) (group \(G=G^*\),
twist \(\theta=\theta^*\)), \(q\) a geometric point and `M : StableModel L q` a
closed model \(i:I\to G\) over \(F\) of the geometric stable centralizer of
\(q\theta\) (module `AdelicPrenorm`). This module proves
`StableModel.torusResolution_nonempty`: if \(q\theta\) preserves a geometric
Borel pair (`Nonempty (L.PreservedPair q)`), then `M.i` has a
`TorusResolution` (module `TorusResolution`), assuming the five statements of
the module `TorusResolutionSteps`:

- `StableIdentityReductiveStatement`: the identity component of the stable
  centralizer of a rational quasi-semisimple point is connected reductive;
- `StableToralCentralizerStatement`: the subgroup \(S\) of IV.1 is closed and
  its centralizer is a maximal torus \(T\supset S\);
- `DerivedCoverLiftStatement`: homomorphisms of connected reductive groups lift
  to the simply connected covers of the derived groups;
- `DerivedCoverMaximalTorusComapStatement`: the preimage of a maximal torus in
  the simply connected cover of the derived group is a maximal torus;
- `TorusClosedQuotientStatement`: a torus has an fppf quotient by a closed
  subgroup, and the quotient is a torus.

The first two concern rational points; they are applied over the algebraic
closure \(\bar F\), where \(q\) becomes rational, and the results descend to
\(F\).

## Source

J.-P. Labesse, *Stable twisted trace formula: elliptic terms*, J. Inst. Math.
Jussieu 3 (2004), §IV.1, pp. 509–510: the square formed by the simply
connected covers \(I_{\mathrm{SC}}\to G_{\mathrm{SC}}\) over \(I\to G\), the
maximal tori \(S_{\mathrm{sc}}\subset I_{\mathrm{SC}}\),
\(T_{\mathrm{sc}}\subset G_{\mathrm{SC}}\), the torus \(T\) centralizing
\(S\), and the quotient \(V=T/S\) used in the proof of Lemma IV.1.1. Labesse
works with an element over \(F\); here the point \(q\) is geometric and the
stable centralizer has a model over \(F\).

## Helper results

- `range_baseChange_comp_eq`: base change preserves the stability of a
  subgroup under an endomorphism; `isQuasiSemisimple_of_preservedPair` uses it
  to show that a geometric Borel pair preserved by \(q\theta\) makes
  \(q\theta\) quasi-semisimple, in the sense of `IsQuasiSemisimple`, over
  \(\bar F\) (the pair is base changed once more to an algebraic closure of
  \(\bar F\)).
- `range_comp_eq_inf` and `range_le_of_comp_le` describe ranges of composites.
  The [range formula for an isomorphism](../../GroupScheme/Torus/MultiplicativeTypeGaloisExactnessProof.md)
  is `MultiplicativeTypeGaloisExactness.range_comp_iso_hom`.
- `isSimplyConnectedDerivedCover_comp_iso`: simply connected derived covers
  transport along isomorphisms of the ambient group.
- `toralCentralizer_baseChange`: base change commutes with the subgroup
  \(I\cap Z_G(A)\) of IV.1 (centralizer and intersection both commute with base
  change).
- The lemma `range_comp_le_toralCentralizer` from `TorusResolutionReduction`
  puts the image of a commutative group \(A\to I\) in \(I\cap Z_G(A)\).

## The model over the algebraic closure

The comparison isomorphisms `StableModel.geometricIso` (the base change of
\(I\) to \(\bar F\) is the geometric stable centralizer) and
`StableModel.identityGeometricIso` (the same for identity components) come from
the module `StableModelGenerationProof`.

- `StableModel.identityComponent_reductive`: \(I^\circ\) is connected
  reductive. Over \(\bar F\) it is the identity component of the stable
  centralizer, which is connected reductive by
  `StableIdentityReductiveStatement`; connected reductivity descends along
  field extensions (`IsConnectedReductive.of_fieldExtension`).

## The torus `T` over the ground field

`StableModel.exists_torus`: for a simply connected derived cover
\(I_{\mathrm{SC}}\to D_I\to I^\circ\) and a maximal torus \(S_{\mathrm{sc}}\) of
\(I_{\mathrm{SC}}\), the subgroup \(S=I\cap Z_G(S_{\mathrm{sc}})\) is a closed
subgroup of \(G\), and there is a maximal torus \(t:T\to G\) with \(S\subset T\)
and \(T=Z_G(S)\).

- Closedness over \(F\): the centralizer of \(S_{\mathrm{sc}}\) in \(I\) is
  represented by a closed subgroup (`fieldCentralizerRepresentability`), and
  its image in \(G\) is \(S\).
- The centralizer of \(S\) in \(G\) is represented by a closed subgroup \(C\)
  (`hasClosedRepresentative_normalizer_centralizer_range`).
- Over \(\bar F\): the cover, the torus and \(S\) base change to the
  corresponding objects for the geometric stable centralizer
  (`toralCentralizer_baseChange`, `M.geometric`), so
  `StableToralCentralizerStatement` provides a maximal torus \(T'\) equal to
  the centralizer of \(S_{\bar F}\) and containing it. Since the centralizer
  commutes with base change, \(C_{\bar F}\cong T'\); hence \(C\) is a torus
  (`IsTorus.of_baseChange`), a maximal torus (`IsMaximalTorus.of_baseChange`)
  and contains \(S\) (`SubgroupFunctor.le_range_of_baseChange_le`).

## The resolution

`StableModel.torusResolution_nonempty` constructs a `TorusResolution` for
the given model. The simply connected derived covers of \(I^\circ\) and
\(G\) exist by `simplyConnectedDerivedCoverExistence`.
`DerivedCoverLiftStatement` lifts \(I^\circ\to I\to G\) to
\(I_{\mathrm{SC}}\to G_{\mathrm{SC}}\). Choose a maximal torus
\(S_{\mathrm{sc}}\) of \(I_{\mathrm{SC}}\) by `maximalTorusExistence`
and use `exists_torus` to find \(T\).

The preimage \(T_{\mathrm{sc}}\) of \(T\) in \(G_{\mathrm{SC}}\) is a maximal
torus by `DerivedCoverMaximalTorusComapStatement`. The maps
\(S_{\mathrm{sc}}\to T_{\mathrm{sc}}\) and \(T_{\mathrm{sc}}\to T\) are
obtained by factoring through the represented ranges, using
`range_comp_le_toralCentralizer` and \(S\subset T\).

By `isClosedRepresentable_comap_of_le` from `TorusResolutionReduction`,
\(S\) is a closed subgroup of \(T\). Thus `TorusClosedQuotientStatement`
gives the torus \(V=T/S\) and the fppf quotient \(v:T\to V\).
The composite \(S_{\mathrm{sc}}\to T_{\mathrm{sc}}\to T\to V\) is trivial
because the image of \(S_{\mathrm{sc}}\) lies in \(S=\ker v\).
