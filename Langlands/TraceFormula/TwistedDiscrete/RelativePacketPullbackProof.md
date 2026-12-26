# Pullback of relative wave packets on the canonical quotient: proof

`Langlands.TraceFormula.TwistedDiscrete.relativePacketPullback` proves
[`RelativePacketPullbackStatement`](RelativePacketPullbackStatement.md) with the
hypotheses stated there. It is the theorem
`relativePacketPullback_of_eisensteinPullback`, which derives the statement from
[`EisensteinPullbackStatement`](EisensteinPullbackStatement.md), applied to
`eisensteinPullback` from the module
[`EisensteinPullbackProof`](EisensteinPullbackProof.md). Of that statement the
reduction uses only the last assertion: when $\chi$ is trivial on $G(F)$ and $v$ is
left invariant under $p(P(F))$, the Eisenstein series of the shifted section $Tv$ at
$e^*\lambda+i\nu$ is the pullback of the Eisenstein series of $v$ at $\lambda$.

## Notation

Write $a=\tau^{-1}$ on $G(\mathbb A)$ (`AdelicGroupPoints.map F G G τ.inv`) and
$$
(\Pi_\chi\Theta)(g)=\chi(ag)\,\Theta(ag)
$$
for `packetPullback τ χ`. Let $T$ be `shiftedSection Y.hK τ χ ν`, let
$L=$ `parameterRestrictIsoEquiv e` be restriction of complex parameters along
$e\colon Q\cong P$ (here $P=$ `X.P`, $Q=$ `Y.P`), and let
$U=$ `(quotientCharacterMultiplier … χ …).trans (canonicalL2Iso τ.symm)` be the unitary of
the statement. Write $\bar\sigma=$ `canonicalQuotientIso τ.symm` for the induced map of the
canonical quotient $[G]=A_G\,G(F)\backslash G(\mathbb A)$; it sends the class of $g$ to the
class of $ag$.

## Relative parameter spaces

`realCharacterParameterPullback_mem_relativeParameterSpace` shows: if
$p\circ f=\sigma\circ q$ for an automorphism $\sigma$ of $G$, then restriction along $f$
maps `relativeParameterSpace p` (real parameters vanishing on the canonical subgroup) into
`relativeParameterSpace q`. For $y\in Q(\mathbb A)$ with $q(y)$ in the canonical subgroup,
$p(f(y))=\sigma(q(y))$ lies in it too (`map_mem_canonicalSubgroup`), and the pairing is
compatible with restriction (`characterLog_map`,
`realParameterPairing_realCharacterDualMap`).

`relativeParameterRestrictEquiv e τ h` restricts `realParameterRestrictIsoEquiv e` to the
relative subspaces, applying this lemma to $(e,\tau^{-1})$ and to $(e^{-1},\tau)$, since
$q\circ e^{-1}=\tau\circ p$. `parameterRestrictIsoEquiv_symm_imaginaryParameter` records
that $L^{-1}(iy)=i\,(e^{-1})^*y$.

## The canonical unitary along an automorphism

`map_canonicalMeasure_choose_eq_one` shows that the scalar $s$ with
$\bar\sigma_*\mu=s\,\mu$, for $\mu=$ `canonicalMeasure F G` (chosen in
`map_canonicalMeasure`), is $1$ when $G$ is connected reductive: evaluating at the whole
space gives $s\,\mu([G])=\mu([G])$, and $\mu([G])$ is finite
(`canonicalMeasure_isFiniteMeasure`) and positive (`canonicalMeasure_univ_pos`).
Consequently `coeFn_canonicalL2Iso` shows that `canonicalL2Iso σ f` is almost everywhere
$z\mapsto f(\bar\sigma z)$, with no normalizing factor
(`NormalizedL2Pullback.coeFn_isometryEquiv`), and
`quasiMeasurePreserving_canonicalQuotientIso` shows that $\bar\sigma$ preserves null sets.
`coe_canonicalQuotientIso_eq` identifies `canonicalQuotientIso σ` with
`canonicalQuotientMap σ`.

## First conclusion: packets go to packets

`isRelativeWavePacket_packetPullback` proves it. Write the packet as
$$
\Theta(g)=\int\sum_j c_j(x)\,E_j\bigl(i\,e_X(x)\bigr)(g)\,dx
$$
with data $(n,e_X,k,v,c,E,D_X)$ as in `IsRelativeWavePacket`. Put
$e_Y=e_X$ followed by `relativeParameterRestrictEquiv e τ he`, and $t=e_Y^{-1}(\nu)$.
The data for $\Pi_\chi\Theta$ are $e_Y$, the same $k$, and

- the forms $Tv_j$, square integrable for `Y` by the hypothesis on forms;
- the coefficients $c_j(x-t)$, again smooth with compact support;
- the functions $E'_j(\lambda)=\Pi_\chi\bigl(E_j(L^{-1}(\lambda-i\nu))\bigr)$;
- the domain $D'=\{\lambda : L^{-1}(\lambda-i\nu)\in D_X\}$.

The conditions are checked as follows.

- *Imaginary axis.* $L^{-1}(iy-i\nu)=i\,(e^{-1})^*(y-\nu)$ lies in the image of the
  imaginary axis of `X.P`, hence in $D_X$.
- *Meromorphy.* $E'_j(\lambda)(g)=E_j(L^{-1}(\lambda-i\nu))(ag)\cdot\chi(ag)$ is
  meromorphic in coordinates on $D'$ by composition with the linear equivalence
  $L^{-1}$, translation by $-i\nu$ and multiplication by a constant
  (`IsMeromorphicInCoordinatesOn.comp_linearEquiv`, `comp_add_const`, `mul_const'`).
- *Regular cone.* For the radius $R$ belonging to $E_j$, the cone hypothesis gives $S$.
  A parameter $\lambda$ regular for `Y` at $S$ is $e^*\lambda_0+i\nu$ with
  $\lambda_0=L^{-1}(\lambda-i\nu)$, and $\lambda_0$ is regular for `X` at $R$, so
  $E_j(\lambda_0)$ is the Eisenstein series of $v_j$ at $\lambda_0$. By the last
  assertion of `EisensteinPullbackStatement`,
  $E'_j(\lambda)=\Pi_\chi E(v_j,\lambda_0)=E(Tv_j,e^*\lambda_0+i\nu)$. Its hypotheses
  hold: $\chi$ is trivial on $G(F)$, which lies in the canonical rational subgroup; and
  $v_j$ is left invariant under $p(P(F))$, because $p(P(F))$ lies in the subgroup under
  which square-integrable induced forms are invariant
  (`mem_parabolicQuotientSubgroup_of_rational_range`).
- *Integral formula.* The identity $L^{-1}(i\,e_Y(x)-i\nu)=i\,e_X(x-t)$ turns the
  integrand of the new packet into $c_j(x-t)\,\chi(ag)\,E_j(i\,e_X(x-t))(ag)$. Since
  `spectralMeasure n` is a multiple of Lebesgue measure, it is invariant under
  translation (`integral_sub_right_eq_self`), and pulling the constant $\chi(ag)$ out of
  the integral gives $\Pi_\chi\Theta(g)$.

## Second conclusion: representatives

Let $\Theta$ be a packet of `X` and $f$ a class with $f(z)=\Theta(z^{\mathrm{out}})$ almost
everywhere, $z^{\mathrm{out}}$ being the chosen representative of $z$. By
`relativeWavePacketDescent`, $\Theta$ of the representative of the class of $g$ is
$\Theta(g)$. The multiplier is almost everywhere multiplication by the weight $w$ with
$w(\text{class of }g)=\chi(g)$ (`quotientCharacterMultiplier_coeFn`,
`quotientUnitaryWeight`). Since $\bar\sigma$ preserves null sets, these almost-everywhere
identities may be composed with $\bar\sigma$, so for almost every $z$
$$
(Uf)(z)=w(\bar\sigma z)\,f(\bar\sigma z)=w(\bar\sigma z)\,
\Theta\bigl((\bar\sigma z)^{\mathrm{out}}\bigr).
$$
As $\bar\sigma z$ is the class of $a z^{\mathrm{out}}$, this equals
$\chi(az^{\mathrm{out}})\,\Theta(az^{\mathrm{out}})=(\Pi_\chi\Theta)(z^{\mathrm{out}})$.

## Third conclusion: closed spans

`parabolicSpectrum` is the closure of the span of the classes of packets. The preimage
under $U$ of the space for `Y` is a closed submodule, $U$ being continuous and linear. It
contains every generator for `X`: the image under $U$ of the class of a packet $\Theta$ is
represented by $\Pi_\chi\Theta$ (second conclusion), which is a packet of `Y` (first
conclusion). So it contains the span and its closure
(`Submodule.topologicalClosure_minimal`).

The continuity of $\chi$ is used only to form the multiplier.
