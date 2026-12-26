# The comparison of elliptic admissible triples from its geometric inputs

`admissibleTriple_of_inputs` proves `AdmissibleTripleStatement` (module
`AdmissibleTriple`; Labesse, *Stable twisted trace formula: elliptic terms* (2004),
Proposition IV.3.4, p. 519, and the reverse identification on p. 529) from the
Library statements `SpecialPairsStatement`, `SpecialIndexStatement`,
`EndoscopicRestrictionStatement`, `EndoscopicTransportStatement`,
`EndoscopicWeylStatement` and `PreCharacterStatement`, and the four statements of
the module `AdmissibleTripleInputs`. It also uses the theorem `adelicCoefficient`
(module `AdelicCoefficientProof`). The proof follows that of IV.3.4.

Throughout, $q_U$ is the special point of a triple `U`, $T_U$ its torus and $c_U$ the
marked coordinate in the quotient torus; the twisted conjugation is
$\operatorname{conj}_y(p)=y^{-1}p\,\theta^*(y)$ (`geom_conj`).

## Helper lemmas

- `EndoscopicTorus.Carries.incl_mul`: if `T.Carries S x w`, then
  `T.Carries S (S.incl b * x) w` for every point `b` of `S`, since `S` is
  commutative.
- `EllipticEndoscopy.compatible_discrepancy`: if
  $e(\iota_A(a))=y\,\iota_B(w a)\,y^{-1}$ for all $a$, then $n=y^{-1}\sigma(y)$
  satisfies $n\,\iota_B(b)\,n^{-1}=\iota_B(d_\sigma b)$, where
  $d_\sigma b=w(\sigma\, w^{-1}(\sigma^{-1}b))$ is `PreIndex.discrepancy`. Apply
  $\sigma$ to the identity at $a=w^{-1}(\sigma^{-1}b)$, using that $e$ and the marked
  tori are defined over $F$.
- `EllipticEndoscopy.centralWeyl_le`: an element of `centralWeyl c` is realized by
  conjugation in the endoscopic group, so by the third clause of
  `EndoscopicTorus.Comparison` (from `EndoscopicWeylStatement`) it lies in the
  endoscopic Weyl group.
- `EllipticEndoscopy.displacement_mem`: in the situation of
  `compatible_discrepancy`, if $d_\sigma$ is realized by $z$ in the stable centralizer
  of $\iota_B(c)$, then $z^{-1}n$ centralizes the marked torus, hence lies in it
  (first clause of `AdmissibleTriple.MarkedTorusStatement`), and the torus lies in the stable
  centralizer (second clause). So $n=z\cdot z^{-1}n$ lies in the stable centralizer.

## First assertion: `equivalent_of_pair`

Let $y$ carry the pair of `U` to that of `V`, so $\operatorname{conj}_y(q_U)=q_V$.
The first clause of `AmbientToriStatement` gives $g\in I_{q_V}$ and $w$ with
`T_U.Carries T_V (y * g)⁻¹ w`. By `SpecialIndexStatement`, $g$ transports the special
data of `V` to itself with the identity comparison, so $g$ carries the pair of `V` to
itself, and `AdmissiblePair.carries_mul` shows that $x=yg$ carries the pairs.
`AdmissibleTriple.WeylComparisonStatement` gives `MatchesRoots` and discrepancies in `centralWeyl`,
which lie in the endoscopic Weyl group by `centralWeyl_le`; with the torus
conjugator this is `PreIndex.Related`. `EndoscopicTransportStatement` provides the
canonical transport `C`.

It remains that `C` carries the descended character of `U` to that of `V`
(`endoscopic_character`). Lifts `la`, `lb` of the alignments exist by
`EndoscopicRestrictionStatement`, which also makes `toSpecial` surjective. Every
class of the pre-endoscopic complex of `U` is `toPre t` by
`EndoscopicTorus.toPre_surjective` (with `adelicCoefficient` and
`PreCharacterStatement`), and `toPre t = la.toEndoscopic (toSpecial t)` by
`Lift.factor`. On such classes `TransportNaturalityStatement` replaces `C` by the
comparison `C'` of the pairs, and `EllipticEndoscopy.factor_character` on both sides
turns the descended characters into the characters of the pairs, which `C'`
matches.

## Second assertion: `stableMarking_of_carries`

Let $x$, $w$ carry `U` to `V`. The second clause of `AmbientToriStatement` gives
$b$ with $\theta^*(\iota(b)x^{-1})=\iota(b)x^{-1}$, so
$\theta^*(x)=x\,\iota(b)^{-1}\theta^*(\iota(b))$ and
$q_V=\operatorname{conj}_x(q_U)=x^{-1}q_Ux\cdot\iota(b^{-1}\,\mathrm{twist}(b))$. By
`Carries.represents`, $x^{-1}q_Ux$ represents $w(c_U)$; the factor
$b^{-1}\mathrm{twist}(b)$ has trivial conorm (`conorm_twist`), so $q_V$ also
represents $w(c_U)$ and `represents_unique` gives $w(c_U)=c_V$. For a compatibility
$y$ of $e$, the forward part of `AdmissibleTriple.WeylComparisonStatement` puts every discrepancy in
`centralWeyl c_V`, and `displacement_mem` gives $y^{-1}\sigma(y)\in I_{\gamma_V}$.

## Third assertion: `pair_equivalent_of_corresponds`

Let $w$ be an equivalence of the endoscopic data, $y$ a compatibility of $e$, and
$z^{-1}\gamma_Vz=e(\gamma_U)$ with $z\sigma(z)^{-1}\in I_{\gamma_V}$.

`corresponds_weyl`: $m=zy$ conjugates $\iota_V(w c_U)$ to $\gamma_V=\iota_V(c_V)$.
The last clause of `AdmissibleTriple.MarkedTorusStatement` gives $h\in I_{\gamma_V}$ such that $hm$
normalizes the marked torus, acting by $r$. As $h$ commutes with $\gamma_V$ and
$\iota_V$ is injective (`Attachment.incl_injective`), $r(w c_U)=c_V$; by
`EndoscopicTorus.Comparison`, $r$ lies in the endoscopic Weyl group. The element
$y'=z^{-1}h^{-1}$ is a compatibility of $e$ for $w$ followed by $r$, and
$y'^{-1}\sigma(y')=h\,(z\sigma(z)^{-1})\,\sigma(h)^{-1}$ lies in $I_{\gamma_V}$:
$\sigma(h)\in I_{\sigma\gamma_V}=I_{z_\sigma\gamma_V}=I_{\gamma_V}$ by the Galois and
central clauses of `AdmissibleTriple.MarkedTorusStatement` and the rationality of $c_V$. By
`compatible_discrepancy`, the discrepancies of $w$ followed by $r$ lie in
`centralWeyl c_V`.

`conj_of_conorm`: the tori are carried by some $x_0$ with map $w$
(`Carries.geometric`) and $r$ lies in the ambient Weyl group (second clause of
`EndoscopicTorus.Comparison`), so `Carries.trans` gives a conjugator $x_1$ for $w$
followed by $r$. The second clause of `AmbientToriStatement` and `Carries.incl_mul`
replace it by a $\theta^*$-fixed $u$. Then $uq_Uu^{-1}$ and $q_V$ both represent $c_V$,
so `conorm_eq_iff` gives $a$ with $\operatorname{conj}_{\iota(a)}(uq_Uu^{-1})=q_V$,
and $x=u^{-1}\iota(a)$ satisfies $\operatorname{conj}_x(q_U)=q_V$, while
$x^{-1}=\iota(a^{-1})u$ still carries the tori.

Finally the converse part of `AdmissibleTriple.WeylComparisonStatement` shows that $x$ identifies the
special points, `SpecialPairsStatement` gives a comparison `C'`, and `pair_character`
(naturality and `factor_character`, as in the first assertion but without
surjectivity of `toPre`) shows that `C'` matches the characters of the pairs, using
the transport of the descended characters by `EllipticEndoscopy.Carries.trans` and
`carries_weyl`.
