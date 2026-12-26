# Comparison of quasi-split groups with Weyl-twisted tori: proof

This module proves `Langlands.Stabilization.TwistedElliptic.WeylComparisonStatement` (module
`Langlands.Stabilization.TwistedElliptic.EndoscopicEquivalenceSteps`). The theorem is
`Langlands.Stabilization.TwistedElliptic.weylComparison`, at universe parameter `u`, with no
added hypotheses. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`.

The statement: let $F$ have characteristic zero and let $H$, $K$ be quasi-split over $F$ with
maximal tori $i:S\to H$, $j:U\to K$ defined over $F$. Let $e:S_{\bar F}\to U_{\bar F}$ be an
isomorphism with map $w$ on $\bar F$-points. Suppose $e$ carries the root-coroot pairs of
$(H,S)$ onto those of $(K,U)$, and every discrepancy $w\,\sigma(w)^{-1}$ lies in the Weyl group
of the pairs of $(K,U)$. Then some isomorphism $f:H\to K$ over $F$ and some $y\in K(\bar F)$
satisfy $f(i(a))=y\,j(w(a))\,y^{-1}$ for all $a\in S(\bar F)$.

## Route

The Markdown of `EndoscopicEquivalenceSteps` sketches the argument through inner forms:
the uniqueness of the quasi-split inner form (Conrad, *Reductive group schemes*, Proposition
7.2.12) and the lifting of outer automorphisms (Proposition 7.2.11). The Lean proof follows a
different route that stays with based root data and uses the Library's realization theorem
for quasi-split groups, `Langlands.GroupScheme.quasiSplitPinnedRealization`. It realizes a
Galois-equivariant isomorphism of based root data by an isomorphism of the groups over the
ground field. The steps are:

1. Describe the two tori by Galois pinning data `dS`, `dU` (torus $S$, resp. $U$, split over
   $\bar F$), and choose Galois pinning data `dH`, `dK` of $H$, $K$ whose Galois actions
   preserve the base. Such data exist since $H$, $K$ are quasi-split.
2. Compare each torus with the based one by the independence of the star action, which gives
   conjugating points $g_H\in H(\bar F)$, $g_K\in K(\bar F)$.
3. Turn the hypothesis on pairs into an equivalence $E_0$ of the root data of `dS` and `dU`,
   and the hypothesis on discrepancies into: the Galois actions on these two root data agree
   along $E_0$ up to the Weyl group.
4. Correct the composite $e_K\circ E_0\circ e_H^{-1}$ by a Weyl element $w_1$ so that it
   preserves the bases. It is then Galois-equivariant, and the realization theorem gives
   $f:H\cong K$ over $F$ together with a torus isomorphism over $F$.
5. Realize $w_1$ by a point $n$ of the normalizer of the torus of `dK`. Show that the torus
   isomorphism from step 4 is $\varphi_H^{-1}\,e\,\varphi_K\,\theta$ over $\bar F$, where
   $\theta$ is the automorphism induced by $n$. Then assemble the conjugations, with
   $y=f(g_H)^{-1}\,n\,g_K$.

Points enter only at the beginning, through `GeometricRoot.pairs` and the discrepancy, and
at the end. Everything else happens on character lattices and root data.

## Helper lemmas (namespace `WeylComparison`)

### Root-datum algebra (section `RootData`)

`comp_weightEquiv_apply`, `conjAut_comp` (conjugation by a composite), `conjAut_eq_mul`
(conjugation by an automorphism is inner), `eq_of_comp_eq` (right cancellation of an
equivalence), `conjAut_eq_of_comp` and `comp_symm_comp`. They use `conjAut` and
`equiv_ext_of_weightMap` of the module `Langlands.GroupScheme.Reductive.StarActionIndependenceProof`.

### The based intertwiner (section `Based`)

`exists_based_intertwining`: let `eH`, `eK` be equivalences that intertwine star actions
`sS`, `sU` with based actions `gH`, `gK`. Suppose `sS`, `sU` differ from actions `gS`, `gU`
by Weyl elements, and `gU σ * (conjAut E₀ (gS σ))⁻¹` lies in the Weyl group. Then some
$w_1$ in the Weyl group of `pK` makes $f_1=w_1\circ e_K\circ E_0\circ e_H^{-1}$ preserve the
bases, and $f_1\circ g_H(\sigma)=g_K(\sigma)\circ f_1$ for all $\sigma$.

$w_1$ comes from `Elliptic.DualRealization.exists_weyl_comp_based`. The group computation
shows that $\mathrm{conj}_{f_1}(g_H\sigma)\,(g_K\sigma)^{-1}$ lies in the Weyl group, using
`conjAut_mem_weylGroup`. Since both $\mathrm{conj}_{f_1}(g_H\sigma)$ and $g_K\sigma$ are based,
`Elliptic.DualRealization.comp_eq_comp_of_weyl` makes them equal.

### Pairs as root data (sections `Pairs`, `Transport`)

- `mem_pairs_iff`: the pairs `GeometricRoot.pairs hK j` of a maximal torus are exactly the
  root-coroot pairs of any one root datum `P` of $(K_{\bar F},U_{\bar F})$ (`IsRootDatumOf`).
  Root sets of two such data agree by `IsRootDatumOf`. The coroot of a root does not depend
  on the datum, by `IsRootDatumOf.coroot_eq_of_comp_of_mono_of_finite_weylImage`; the
  needed finiteness of the Weyl image is `splitTorusWeylImageFinite`.
- `exists_equiv_of_pairs`: let $e:T\cong T'$ be an isomorphism of commutative group schemes, and let `P`,
  `P'` be root data on their lattices whose pairing is `latticePairing`. If $e$ matches their
  root-coroot pairs, it induces an equivalence `E` of root data with
  `E.weightMap χ = e.inv ≫ χ`. The underlying morphism is
  `RootDatumHom.ofRootCoroot` (module `Langlands.GroupScheme.CentralIsogeny.RootDatumHomAssembly`)
  for $e^{-1}$. Its weight and coweight maps are bijective, with inverses given by $e$.

### Discrepancy and Galois actions (section `Discrepancy`)

`galois_mul_inv_mem_weylGroup`: let `gS`, `gU` act on characters through
`characterLattice.galoisRepresentation`, let `E₀` be induced by `e`, and let
$w\,\sigma(w)^{-1}\in$ `weyl R` for a set `R` of root-coroot pairs of `P_U`. Then
`gU σ * (conjAut E₀ (gS σ))⁻¹` lies in `P_U.weylGroup`.

By `GeometricRoot.weyl_le_weylPoints` (module
`Langlands.Stabilization.TwistedElliptic.WeylComparisonPoints`), the discrepancy acts on
characters through some $\Omega$ in the Weyl group of `P_U`. By `GeometricRoot.ev_discrepancy`
and `GeometricRoot.ev_injective`, $\Omega$ is $\chi\mapsto\sigma(e_*\sigma^{-1}(e^*\chi))$. Comparing
weight maps then gives `gU σ = Ω * conjAut E₀ (gS σ)`.

### Points (section `Points`)

`WeylPoints.onPoints_eq_atGeom` and `WeylPoints.atGeom_comp'` from
[EndoscopicWeylPoints](EndoscopicWeylPoints.md) compute `TorusResolution.atGeom` on base changes
and composites. `atGeom_innerIso` computes it on inner automorphisms using
`InnerFormTransport.geomIso_innerIso`.
`onPoints_eq_of_comp_eq` combines them. An identity
$i_{\bar F}\circ f_{\bar F}=e\circ j_{\bar F}\circ\mathrm{Int}(y)$ of homomorphisms over $\bar F$
(in the Library's order, `i ≫ f = e ≫ j ≫ Int y`) gives
$f(i(a))=y\,j(w(a))\,y^{-1}$ on $\bar F$-points.

### Conjugation (section `Conjugation`)

`comp_eq_of_conj`, over any base scheme. Suppose
- $g_H$ conjugates $\iota_S$ onto $\iota_H$ through $\varphi_H$,
- $g_K$ conjugates $\iota_U$ onto $\iota_K$ through $\varphi_K$,
- $n$ normalizes $\iota_K$ through $\theta$,
- $\iota_H\circ f=\tau\circ\iota_K$ with $\tau=\varphi_H^{-1}\,e\,\varphi_K\,\theta$.

Then $\iota_S\circ f=e\circ\iota_U\circ\mathrm{Int}\bigl(f(g_H)^{-1}\,n\,g_K\bigr)$, written in Lean
as `(gH⁻¹ ≫ f.hom.hom) * n * gK`. The proof is a
rewriting with `innerIso_inv_hom`, `innerIso_mul_hom` and `innerIso_hom_comp`.

## The main proof

1. `dS`, `dU` are `GaloisPinningData.ofSplittingField` for $(H,S,i)$ and $(K,U,j)$ over
   $\bar F$; their tori split by `Elliptic.DualRealization.isSplitTorus_algebraicClosure`.
   `Elliptic.DualRealization.exists_basedPinning` gives `dH`, `dK` with based Galois actions.
2. `StarActionIndependence.starActionIndependence` for `(dS, dH)` and `(dU, dK)` gives
   $g_H$, $\varphi_H$, $e_H$ (and $g_K$, $\varphi_K$, $e_K$). Here $e_H$ acts on characters by
   $\varphi_H^{-1}$ and intertwines the star actions. For `dH` and `dK` the star action is the
   Galois action, by `starAction_eq_galoisAction`.
3. `mem_pairs_iff` identifies the pairs with the root-coroot pairs of `dS` and `dU`.
   Hypothesis 1 and `exists_equiv_of_pairs` then give $E_0$ with weight map
   $\chi\mapsto e^{-1}\circ\chi$. Hypothesis 2 and `galois_mul_inv_mem_weylGroup` (with
   `galoisAction_weightMap_apply`) give the Weyl condition on the Galois actions of `dS`,
   `dU`.
4. `exists_based_intertwining` gives $w_1$ and the based, Galois-equivariant $f_1$. Then
   `quasiSplitPinnedRealization` gives $f:H\cong K$ and $\tau:T_H\cong T_K$ over $F$ with
   $\iota_H\circ f=\tau\circ\iota_K$. The cocharacter map of $\tau_{\bar F}$ is the inverse of the
   coweight map of $f_1$.
5. `Langlands.GroupScheme.weylGroup` identifies the Weyl group of `dK` with the image of the
   normalizer. So $w_1$ is induced by a normalizing point $n$ with automorphism
   $\theta$ (`normalizingAut`), and $w_1$ acts on characters by $\theta^{-1}$.
   $\kappa=\varphi_H^{-1}\,e\,\varphi_K\,\theta$ then acts on characters as $f_1$ does.
   `SplitPinning.cocharacter_congr_eq_of_character_congr` transfers this to cocharacters,
   and `IsSplitTorus.hom_ext_of_cocharacters_over_field` gives $\tau_{\bar F}=\kappa$.
6. `comp_eq_of_conj`, applied over $\bar F$ to the base change of $f$, and
   `onPoints_eq_of_comp_eq` give the conclusion. The point $y$ is the image under
   `geomEquiv` of $f_{\bar F}(g_H)^{-1}\,n\,g_K$.
