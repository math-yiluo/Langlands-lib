# The two Borels of $\mathrm{GL}_2/\mathbb Q$: proof

`glTwoBorels` proves [`GLTwoBorelsStatement`](GLTwoBorels.md). It
constructs the upper Borel `X`, the lower Borel `Y`, the compatibility
`Y.Compatible X`, and the two exchanges `ordinary` (for
$\operatorname{Ad}(w)$) and `pinned` (for $\operatorname{Ad}(w)\circ\theta$).
All objects live in the namespace `GLTwoBorelsProof`. The proof works
explicitly with $2\times 2$ matrices, using the ordered block model of
`AdelicBlockEisensteinGeometry` for the block sizes $(1,1)$. In that
model the weights of the two coordinates are $0$ and $-1$ (`wt_zero`,
`wt_one`).

## Induction data and the general constructor

`inductionData` is the data required by the statement. It uses the
connected reductive group `GLTwo.G`, the compact
`standardCompactPoints ℚ 2` with its maximality, the identity
representation, and the smoothness of the general linear group, which
also gives the differential commutator. This makes the field `compact`
hold by `rfl`.

`mkInducing` builds an `InducingParabolic inductionData GLTwo.M` from a
closed parabolic `p`, a radical `iU`, a Levi inclusion `l` with retraction
`π`, a geometric unipotent radical, a parabolic root presentation `r`, an
Iwasawa compact condition, and a real chart `e` of the character
parameters. The remaining fields come from existing results.

* The multiplication isomorphism is
  `ParabolicRootPresentation.isIso_subgroupMultiplication`.
* The split component and maximal split torus come from the compatibility
  of `r`. The finiteness of the relative Weyl group comes from
  `finite_relativeWeylGroup`.
* `factor_mono` shows that the factor of the split component is a
  monomorphism. It does this by composing with the torus inclusion and
  using the closed immersions $A\to M\to P\to G$.
* The Levi measure is chosen by `iwasawaCompatibleMeasureExistence`.
* The cutoff is the normalized smooth bump function of radii $1<2$
  (`exists_cutoff`).

`chart₀` is the coordinate map of a finite basis of the real character
parameters of the upper Borel. These parameters are finite-dimensional
because the rational characters are free of finite rank. Both Borels use
`chart₀`, since they share the abstract parabolic.

## The upper and the lower Borel

`X` uses the block parabolic, unipotent radical and Levi
inclusion, the projection `blockLimitHom` onto the diagonal (`hπ₀`), the
block root presentation `blockRootData`, and `isIwasawaCompact_blockParabolic`.
The isomorphism `upper` of the statement is the identity, and
`diagonal` is `blockLeviInclusion_comp`.

Let $\tau$ be the transposition of the two coordinates. `swapLevi` is the
automorphism `blockLeviIsoOfPermutation` of the diagonal Levi, which
exchanges the two diagonal entries. Then `swapLevi_hom_comp` says that it
is conjugation by $w$ restricted to the diagonal, and
`isWeylConjugation_of_blockPermutation` gives
`isWeylConjugation_swapLevi`.

`Y` has the same abstract parabolic and radical. Its embedding is
$p_0\circ\operatorname{Ad}(w)$. Its Levi inclusion is
$l_0\circ\mathrm{swap}$, with retraction $\mathrm{swap}^{-1}\circ\pi_0$.
Its root presentation is the block one transported along
$\operatorname{Ad}(w)$ (`compAmbientIso`) and along `swapLevi`
(`leviIsoComp`). The closed immersion conditions follow from
`IsClosedSubgroup.comp_iso`. The Iwasawa condition `hK_Y` follows from
`IsIwasawaCompact.of_comp_innerIso` with $w^{-1}$.

## Compatibility and the ordinary exchange

For `compatible`, the embedded Levi agrees because `swapLevi` is
conjugation by $w$ on the diagonal. The chart comparison uses the
identity of $M$ with Levi inclusion $l_0\circ\mathrm{swap}$ and
retraction $\pi_0$. This is the parameter map
`realWeylParameter l₀ swapLevi.hom π₀` (`realWeylParameter_comp_left`).
`measurePreserving_realWeylParameter` shows that this map preserves
Lebesgue measure.

In `ordinary` the parabolic and radical isomorphisms are identities and
the Levi isomorphism is the inverse of `swapLevi`. The swaps cancel in the
chart condition. The parameter map is then
`realWeylParameter l₀ (𝟙 M) π₀`, which is the identity by
`realWeylParameter_id`.

## The pinned exchange

`isPinned_pinnedIso` gives `isPinned_θ`. It says that $\theta$ is an
involution and gives the signed formula for entry $(i,j)$ in terms of
entry $(1-j,1-i)$ of the inverse matrix. The inverse of a $2\times 2$
matrix is written with the adjugate (`inv_val`). Checking the entries
shows that $\theta$ preserves the upper triangular, diagonal and upper
unipotent subgroup functors (`mem_parabolic_θ`, `mem_levi_θ`,
`mem_unipotent_θ`).

A preserved subgroup functor $F$ satisfies $F.\mathrm{comap}\,\theta^{-1}=F$
(`comap_θ`). Hence the composite of its representing map with $\theta$
also represents $F$ (`rep_θ`). The two representations give the
restriction `restrictθ`. This defines `θB`, `θU` and `θM` on the Borel,
its radical and the diagonal. These restrictions commute with the radical
and Levi inclusions (`onRadical_θ`, `onLevi_θ`), and `θM` is an involution
(`θM_sq`).
`π₀_θ` shows that the projection to the diagonal commutes with $\theta$.
The proof compares matrix entries through `pointsEquiv_blockLimitHom`. The
needed identity is `pinned_blockLeviProjection`. It uses that the lower
left entry of an upper triangular matrix vanishes.

In `pinned` the parabolic and radical isomorphisms are `θB` and `θU`, and
the Levi isomorphism is `θM` followed by the inverse of `swapLevi`.
After the swaps cancel, the chart condition concerns
$L=$ `realWeylParameter l₀ θM.inv π₀`. By `realWeylParameter_comp`,
`θM_inv_sq` and `realWeylParameter_id` we get $L^2=1$
(`pinnedParameter_sq`). `measurePreserving_of_pow_eq_one` shows that a
linear map with $L^m=1$ for some $m>0$ preserves Lebesgue measure in any
linear chart. Its determinant has absolute value one, and the image of
Lebesgue measure is computed by `Measure.map_linearMap_addHaar_eq_smul_addHaar`.
This is the determinant argument in the proof of
`measurePreserving_realWeylParameter`.
