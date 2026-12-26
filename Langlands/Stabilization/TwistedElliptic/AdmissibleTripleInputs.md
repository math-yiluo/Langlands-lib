# Geometric inputs for the comparison of elliptic admissible triples

Labesse, *Stable twisted trace formula: elliptic terms* (2004), Proposition IV.3.4
(p. 519), compares two equivalent elliptic admissible pairs through admissible
triples. Choose $x$ with $x^{-1}\delta^* x=\eta^*$ and $x^{-1}Tx=S$.
The proof there writes $x\sigma(x)^{-1}\in I_{\delta^*}$. For general special
pairs $(\delta^*,a)$ and $(\eta^*,b)$ the descent condition of Definition III.3.5
(p. 502) is instead
$$x b_\sigma \sigma(x)^{-1} a_\sigma^{-1}\in I_{\delta^*}.$$
The cochains matter for this membership. The comparison passes to Weyl actions,
using Lemma II.4.4 (pp. 495–496) to compare the two centralizers.

In Labesse's orientation the endoscopic displacement $y\sigma(y)^{-1}$ induces
the resulting $\omega_\sigma$ and belongs to $I_\gamma$. In the Library's
orientation, with $e(\iota_U(a))=y\iota_V(w a)y^{-1}$, the displacement
$y^{-1}\sigma(y)$ belongs to $I_{\gamma_V}$, as proved conditionally by
`EllipticEndoscopy.displacement_mem` in `AdmissibleTripleReduction`.
The reindexing at the end of the proof of V.4.2 (p. 529) uses the identification in
the reverse direction. `AdmissibleTripleStatement` (module `AdmissibleTriple`)
formalizes these three comparisons.

This module states four propositions that isolate the geometric facts used in that
argument. Each is phrased with the Library's notions `EndoscopicTorus.Carries`,
`EllipticEndoscopy.stableGroup`, `EllipticEndoscopy.centralWeyl`,
`PreIndex.MatchesRoots`, `PreIndex.discrepancy`, `PreIndex.Transports`,
`SpecialData.Transports` and `EndoscopicTorus.Alignment.Lift.toEndoscopic`. The module
`AdmissibleTripleReduction` proves `AdmissibleTripleStatement` from them together with
statements already in the Library. This file states the four propositions and does
not prove them.

## `AmbientToriStatement`

For geometric endoscopic tori `T` and `S` of a quasi-split chart (each is a maximal
torus belonging to a Borel pair preserved by $\theta^*$, see `EndoscopicPair`):

1. If $q\in T$, $r\in S$ and $y^{-1}q\,\theta^*(y)=r$, then there are $g\in I_r$ (the
   stable centralizer `QuasiSplitChart.I`) and a map $w$ of quotient tori with
   `T.Carries S (y * g)⁻¹ w`. By Lemmas II.1.1–2 (p. 483),
   $y^{-1}(T^{\theta^*})^\circ y$ and $(S^{\theta^*})^\circ$ are maximal tori
   of the connected centralizer of $r\theta^*$. The full fixed subgroups may be
   disconnected. Choose $g$ in that connected centralizer so that conjugation
   by $g^{-1}$ takes the first torus to the second. It therefore carries the
   ambient centralizer $y^{-1}Ty$ to $S$. Conjugation by $(yg)^{-1}$ intertwines
   the twists since $q$ and $r$
   lie in the respective tori, and induces $w$ on the coinvariant tori.
2. If `T.Carries S x w`, then $s x$ is fixed by $\theta^*$ for some point $s$ of
   $S$. Mathematically: $xB_Tx^{-1}$ is again a $\theta^*$-stable Borel subgroup
   containing $S$, the $\theta^*$-stable Borel pairs are conjugate under the identity
   component of $G^{*\theta^*}$ (Steinberg), and an element of the normalizer of a
   Borel pair lies in its torus.

## `AdmissibleTriple.MarkedTorusStatement`

For an `EllipticEndoscopy` `A`, with marked maximal torus `A.M.incl` of the
quasi-split endoscopic group $H$ and stable centralizers `A.stableGroup`:

- an element centralizing the marked torus lies in it;
- the marked torus lies in the stable centralizer of each of its points;
- elements of the stable centralizer of $p$ commute with $p$;
- $\sigma$ carries the stable centralizer of $p$ into that of $\sigma(p)$;
- the stable centralizer of $zp$ equals that of $p$ for central $z$;
- if $m$ conjugates a point of the torus to the point $c$ of the torus, then for some
  $h$ in the stable centralizer of $c$ the element $hm$ normalizes the torus, acting
  by an automorphism $r$ of its points. Mathematically: $mT_Hm^{-1}$ and $T_H$ are
  maximal tori of the connected centralizer of $c$, hence conjugate there.

These are standard facts on maximal tori and centralizers of semisimple elements in
connected reductive groups over an algebraically closed field.

## `AdmissibleTriple.WeylComparisonStatement`

Let `U` and `V` be admissible triples, $x$ a geometric point and $w$ a map of quotient
tori with `U.A.I.T.Carries V.A.I.T x⁻¹ w`.

- If $x$ carries the admissible pair of `U` to that of `V`
  (`AdmissiblePair.Carries`), then $w$ matches the endoscopic roots
  (`PreIndex.MatchesRoots`), and its Galois discrepancy $w\,\sigma(w)^{-1}$
  (`PreIndex.discrepancy`) lies, for every $\sigma$, in the Weyl group of the stable
  centralizer of the marked point `V.c` (`EllipticEndoscopy.centralWeyl`). This is
  the target-side version of the Weyl comparison in IV.3.4. Lemma III.4.4
  (p. 504) factors each special cochain into a factor central in the corresponding
  $J$ and one in the stable centralizer. Absorbing the latter factors into the
  stable centralizers leaves toral factors, which act trivially on the tori.
  Thus the comparison concerns the induced Weyl action, without requiring
  $x\sigma(x)^{-1}$ itself to lie in $I_{\delta^*}$. Lemma II.4.4 compares
  the Weyl actions under its lattice hypothesis. The matching of roots comes
  from the comparison of the endoscopic pairs (IV.3.1–2, pp. 516–518).
- Conversely, if $w$ is an equivalence of the endoscopic data
  (`EllipticEndoscopy.Carries`), $x^{-1}q_U\theta^*(x)=q_V$ for the special points,
  and every discrepancy lies in that Weyl group, then $x$ identifies the special
  points (`TwistedInnerForm.Identifies`), that is, it satisfies the descent
  condition of stable conjugacy. This derived converse, motivated by the
  reindexing on p. 529, requires both the reverse Weyl comparison of II.4.4 and
  the passage back to the cochain condition of III.3.5 for special pairs.

## `TransportNaturalityStatement`

If $x$ transports the special data `X` to `Y` with comparison `C'`
(`SpecialData.Transports`), the inverse of $x$ carries the torus of `A` to that of
`B` with map $w$, and `C` is the canonical transport of the pre-endoscopic complexes
for $w$ (`PreIndex.Transports`), then `C` and `C'` commute with the maps
`toEndoscopic` of any lifts of the alignments of `A` with `X` and of `B` with `Y`
(module `EndoscopicRestriction`). This is a derived compatibility of the transport
between pre-endoscopic complexes in §IV.3 (p. 517) with the map from the
special-point complex in the factorization on p. 518. Both transports use the
same conjugation $t\mapsto x^{-1}tx$ on the tori.
