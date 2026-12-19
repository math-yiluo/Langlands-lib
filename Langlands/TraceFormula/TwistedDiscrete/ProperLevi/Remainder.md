# The proper Levi remainder of the $t$-discrete term

Sources:

- C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*,
  vol. 2, X.5.1, printed pp. 1204–1206
  (`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
  `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
- J.-P. Labesse and J.-L. Waldspurger, *La formule des traces tordue d'après le Friday
  Morning Seminar*, CRM Monograph Series 31, AMS, 2013 (arXiv:1204.2888;
  `labesse-waldspurger-2012-friday-morning-seminar`, SHA-256
  `5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`), section
  *Développement spectral fin*, proposition `spectrediscret`.

## Mathematical content

The $t$-discrete part of the twisted trace formula is a sum over the $G(F)$-conjugacy
classes of rational Levi subgroups $M$ and the regular rational twisted normalizers
$u$ of $M$ modulo $M(F)$:
$$\sum_{M}\sum_{u\ \mathrm{regular}} w(M)^{-1}\,
|\det(u-1\mid\mathfrak a_M/\mathfrak a_G)|^{-1}\,
\operatorname{tr}\bigl(\rho_P(f)\,M_{P|u.P}(0)\,\gamma_\omega\bigr)$$
restricted to the selected part, where $w(M)=[\operatorname{Norm}_{G(F)}(M(F)):M(F)]$.
The weight $w(M)^{-1}$ comes from the orbit count of
`Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Weight`, which also records the
printed factor $w(M)$ of Mœglin–Waldspurger p. 1205 and the example of $GL_2$ with
coefficient $1/4$. The class $M=G$ has a single regular class $u=\theta$ with
coefficient $1$, and its term is the trace of the selected compression of
$\rho(f)\,U$ with $U=\rho_{\mathrm{disc}}(\gamma,\omega)$. The **remainder** $R$ is the
sum of the terms of the proper classes. It is defined directly as this sum, not by
subtraction; the module then proves that the full expansion is the $M=G$ term plus
$R$, which is `DiscreteTermSeparation` of
`Langlands.TraceFormula.TwistedDiscrete.Basic`.

## Rational data

- `weylOrder GF MF`: the relative index of $M(F)$ in
  $\operatorname{Norm}(M(F))\cap G(F)$, the order $w(M)$. `weylOrder_self`: $w(G)=1$.
- `twistedNormalizer GF MF θ`: the $d\in G(F)$ such that $u=d\theta$ normalizes
  $M(F)$, that is $\operatorname{Ad}(u)(M(F))=M(F)$.
- `twistedNormalizerSetoid`, `TwistedClass GF MF θ`: these elements modulo $M(F)$ on
  the left ($d\theta\sim e\theta$ when $ed^{-1}\in M(F)$).
  `twistedClass_subsingleton`: for $M=G$ there is at most one class;
  `one_mem_twistedNormalizer`: $u=\theta$ is one when $\theta$ preserves $G(F)$.
- `LeviDatum G GF θ` (structure): the data of a Levi class: `MF` $=M(F)\le G(F)$, `UP`
  $=U_P(\mathbb A)$ for a fixed $P\in\mathcal P(M)$, coordinates
  $\mathfrak a_M\cong\mathbb R^{\mathtt{dim}}$, the subspace `aG` $=\mathfrak a_G$, and
  the linear action `act d` of $u=d\theta$ on $\mathfrak a_M$, with `act d - 1`
  preserving $\mathfrak a_G$ and `act (m * d) = act d` for $m\in M(F)$. The action on
  $\mathfrak a_M$ is data: the structure does not derive it from $G$.
- `quotientDet_congr`: the determinant `quotientDet` depends only on the map.
- `LeviDatum.det L d` $=\det(u-1\mid\mathfrak a_M/\mathfrak a_G)$ and
  `LeviDatum.classDet`, its value on classes modulo $M(F)$ (well defined by `act_mul`);
  `LeviDatum.classDet_mk`.
- `LeviDatum.IsProper`: $\mathfrak a_G\neq\mathfrak a_M$.
- `RegularClass L`: the classes with $\det(u-1\mid\mathfrak a_M/\mathfrak a_G)\neq0$;
  `RegularClass.rep`: a representative $d$, $u=d\theta$.
- `LeviDatum.coefficient L q` $=w(M)^{-1}\,|\det(u-1\mid\mathfrak a_M/\mathfrak a_G)|^{-1}$.
- `quotientDet_of_eq_top`: the determinant on $V/V$ is $1$.
- `LeviDatum.coefficient_of_top`: if $M(F)=G(F)$ and $\mathfrak a_G=\mathfrak a_M$,
  every class has coefficient $1$.
- `LeviDatum.regularClass_top`: in that case, when $\theta$ preserves $G(F)$, there is
  exactly one regular class (nonempty and subsingleton).

## Hilbert-space data and the remainder

- `selectedSpan S`: the closed span of a set $S$ of isotypic parts; instance
  `selectedSpan.completeSpace`.
- `ProperTerms μ θ ω a GF levi HP HQ` (structure): for a finite family `levi` of
  proper Levi classes (`proper`) and the adelic point $\gamma=a\theta$:
  - for each class $l$: a norm-preserving representation `ρP l` on the Hilbert
    space `HP l` (the completed discrete automorphic forms on
    $M(F)U_P(\mathbb A)\backslash G(\mathbb A)$), measurable orbit maps (`measurable`),
    the triviality of $\omega$ on $M(F)U_P(\mathbb A)$ (`trivial_ω`), a `Realization` `RP l`
    on forms invariant under $M(F)U_P(\mathbb A)$, and the selected isotypic parts
    `selected l`;
  - for each regular class $i=(l,u)$: the space `HQ i` on
    $M(F)U_{u.P}(\mathbb A)\backslash G(\mathbb A)$ with representation `ρQ i` and
    `Realization` `RQ i` on forms invariant under
    $\operatorname{Ad}(u)(M(F)U_P(\mathbb A))$; a unitary `transferOp i` that realizes
    $\gamma_\omega$ for $u=\mathrm{rep}$ (`realizes`, `RealizesTransfer`); and a
    unitary intertwiner `intertwiningOp i` $=M_{P|u.P}(0)$ (`intertwines`).
- `ProperTerms.twistOp i` $=M_{P|u.P}(0)\circ\gamma_\omega$, and
  `ProperTerms.twistCovariant_twistOp`: it satisfies `TwistCovariant` for
  $\operatorname{Ad}(\gamma)$ and $\omega$, derived from the realization through
  `isTwistedTransfer_of_realizes` and `twistCovariant_trans`.
- `ProperTerms.testOp test htest l f` $=\rho_P(f^0)$, the integrated operator of the
  test function `test f`.
- `ProperTerms.compression test htest i f`: the compression of
  $\rho_P(f^0)\,M_{P|u.P}(0)\,\gamma_\omega$ to the selected span of $l$.
- `ProperTerms.TraceClassInput test htest`: every such compression is trace class.
  `ProperTerms.traceClassInput_of_finiteDimensional`: this holds when every selected
  span is finite-dimensional.
- `ProperTerms.remainder test htest f`, **the remainder**:
  $$R(f)=\sum_{(l,u)}c(M_l,u)\,
  \operatorname{tr}\bigl(\text{compression of }\rho_P(f^0)\,M_{P|u.P}(0)\,\gamma_\omega\bigr),$$
  the sum over the proper classes $l$ and their regular classes $u$ (finite by the
  `Fintype` hypotheses), with `operatorTrace` of `Langlands.Analysis.OperatorIdeals`.

## The expansion and the separation

- `expansion LG ρ hρ hmeas U S test htest P f`: the sum over the regular classes of the
  class $M=G$ (rational data `LG`) of the coefficient times the trace of the
  compression of $\rho(f^0)\,U$ to `selectedSpan S`, plus `P.remainder test htest f`.
- `discreteTermSeparation_expansion`: if `LG` has $M(F)=G(F)$ and
  $\mathfrak a_G=\mathfrak a_M$, $\theta$ preserves $G(F)$, and the compression of
  $\rho(f^0)\,U$ to the selected span of the class $M=G$ is trace class (`htrace`), then
  `DiscreteTermSeparation (expansion …) (P.remainder test htest) (fun f => ρ(f⁰)) U S`.
  Proof: `regularClass_top` gives a single regular class, `coefficient_of_top` its
  coefficient $1$, and the sum over it is its term.
- `weightedTrace_independent` (**independence of the choices**): let
  $A=M_{P'|P}(0)$ and $B=M_{u.P'|u.P}(0)$ be unitary, $A$ intertwining $\rho$ with $\rho'$,
  with the transport $T'A=BT$ and the cocycle relation $M'B=AM$. If the compression of
  $\rho(f)\,MT$ to $S$ is trace class, then so is the compression of
  $\rho'(f)\,M'T'$ to $A(S)$, with the same trace. The theorem holds for arbitrary
  unitary $A$ and $B$ with these relations; for the independence of the
  representative of the class of $M$ they are the left translations by an element of
  $G(F)$ conjugating one representative to the other, which this module does not
  construct. The independence of $u$ modulo $M(F)$ is
  `realizes_eq_of_mul_left` and `realizes_eq_of_mul_right` of
  `Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Operator`.
- `realizes_central`: a realized $\gamma_\omega$ maps forms with
  $\varphi(zg)=\chi(z)\varphi(g)$ ($z\in A$) to forms with
  $\varphi'(\operatorname{Ad}(u)(z)g)=\chi(z)\,\omega(z)\,\varphi'(g)$, the central
  transformation law of the realized $\rho_{\mathrm{disc},M,u,\omega}$.

## Normalization of the test functions

The tests enter as integrable functions `test f` on $G$ and their integrated operators.
The selection by $\nu$ and $c^V$, the twist by $\lambda\in i\mathcal A^*_{\tilde G}$,
the Fourier inversion at $X=0$ and the central factor
$j(\tilde G)^{-1}=|\det(\theta-1\mid\mathfrak a_G/\mathfrak a_{\tilde G})|^{-1}$ act in
the same way on every term: they are part of the normalized test $f^0$ supplied as
`test f` and of the selected parts supplied as `S` and `selected l`. The operator
$\rho(f^0)$ is linear in $f^0$, so the factor $j(\tilde G)^{-1}$ multiplies the $M=G$
term and $R$ alike. The index set of the expansion is finite, so the expansion is a
finite sum of traces and no interchange of limits occurs in it.

## Analytic inputs

The module takes as hypotheses, and does not prove:

1. the fields of `ProperTerms`: the completed spaces, their realizations on automorphic
   forms, the unitary realizing $\gamma_\omega$, and the unitary intertwiner
   $M_{P|u.P}(0)$ (regularity of $M_{P|u.P}(\lambda)$ at $\lambda=0$ on the unitary
   axis and its unitarity);
2. `ProperTerms.TraceClassInput` for the proper terms and `htrace` for the class $M=G$:
   the selected compressions are trace class. The module proves only the criterion
   `traceClassInput_of_finiteDimensional` (finite-dimensional selected spans). For
   tests of fixed $K$-type, Harish-Chandra's finiteness theorem (finitely many
   automorphic representations of fixed $K$-type and infinitesimal character, each of
   finite multiplicity) is what reduces the compressions to finite-dimensional
   spaces;
3. the transport and cocycle relations of the intertwining operators in
   `weightedTrace_independent`.
