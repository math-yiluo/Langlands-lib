# The descended stable centralizer at a strongly regular point is quasi-split

Labesse, *Stable twisted trace formula: elliptic terms* (J. Inst. Math. Jussieu 3,
2004), Theorem III.4.9 (printed p. 509) asks that a special prenorm $q$ have a
stable centralizer $I_q$ defined over $F$ with quasi-split identity component
(`QuasiSplitChart.QuasiSplitI`). At a strongly regular point the identity
component is a torus, and tori are quasi-split. This module proves that step.

## Results

General facts about group schemes:

- `isRepresentedBy_range`: a closed subgroup $j : H \to G$ represents its image.
- `identityComponentIsoOfLE h₁ h₂ hle hge` (over a field, smooth affine $H_1$, $H_2$):
  for closed subgroups $H_1 \subseteq H_2$ of $G$ with $H_2^\circ \subseteq H_1$, the
  identity components $H_1^\circ$ and $H_2^\circ$ are isomorphic.
- `isBorelSubgroup_id_of_commutative`: a commutative connected reductive group over a
  field is a Borel subgroup of itself.
- `isQuasiSplit_of_isTorus`: a torus over a field is quasi-split
  (`IsQuasiSplit`), with itself as Borel subgroup.

For the twisted centralizers (characteristic zero, $G$ connected reductive,
$\theta$ an automorphism of $G$, $L$ a quasi-split chart):

- `isTorus_identityComponent_stable hG m`: if $p$ has a `RegularModel θ p`, the identity
  component of the stable centralizer `stable hG θ p` of $p\theta$ is a torus.
- `quasiSplitI hG D m hq hD`: for a `TwistedInnerForm θ L` $D$, a point $x$ of the
  quasi-split group over $\bar F$ with $q = x\,\varphi(p)\,\theta^*(x)^{-1}$ (`hq`), and
  a closed $F$-model of $I_q$ (`hD : L.DescendsI q`), the point $q$ satisfies
  `L.QuasiSplitI q`.

## Proofs

**Identity components.** The image of $H_1$ lies in that of $H_2$, which gives
$H_1 \to H_2$ and hence $H_1^\circ \to H_2^\circ$ (`IdentityComponent.map`). Conversely
$H_2^\circ \to G$ factors through $H_1$. Since $H_2^\circ$ is connected, the factor lands in
$H_1^\circ$ (`IdentityComponent.factor`). The two composites are identities after the
open immersions of the identity components and the monomorphisms into $G$
(`IdentityComponent.hom_ext_of_isOpenImmersion`, `IsRepresentedBy.hom_ext`).

**Tori are quasi-split.** A torus $H$ over $k$ is commutative (`IsTorus.isCommMonObj`)
and connected reductive (`IsTorus.isConnectedReductive_of_fieldSplitting`). The identity
is a closed immersion and $H$ is smooth, connected and solvable
(`isSolvableGroupScheme_of_isCommMonObj`). If the identity of $H$
factors through a closed smooth connected solvable subgroup $i : B \to H$, then $i$ is
a monomorphism with a section, hence an isomorphism. So the identity is a Borel
subgroup. The same holds for the base change to the algebraic
closure, which is again commutative and connected reductive.

**The stable centralizer.** By `stableCentralizer`, the stable centralizer is a
closed subgroup of the full centralizer `full hG θ p` and contains the latter's
identity component. By `identityComponentIsoOfLE` its identity component
is isomorphic to that of the full centralizer, which is isomorphic (through the
representing subgroups, `IsRepresentedBy.identityComponentIso`) to the identity component
of the model's $Z$, a torus (`RegularModel.torus`).

**Quasi-split condition.** The model $K \to G^*$ given by `hD` is affine and closed. It is
of finite type over $F$, so smooth by Cartier's theorem in characteristic zero
(`affineCartierSmooth`). It remains to show that $K^\circ$ is a torus, which may be
checked over $\bar F$ (`IsTorus.of_baseChange`). There
$(K^\circ)_{\bar F} \cong (K_{\bar F})^\circ$ (`IdentityComponent.baseChangeIso`). Both
$K_{\bar F}$ and $e \circ (\mathrm{stable})_{\bar F}$, with
$e = \mathrm{Int}(x)\circ\psi$, represent $I_q$ by `hD` and
`SpecialPrenormInner.range_transport_eq` respectively. Their identity components are therefore
isomorphic, and the second is $((\mathrm{stable})^\circ)_{\bar F}$, the base change of
a torus.
