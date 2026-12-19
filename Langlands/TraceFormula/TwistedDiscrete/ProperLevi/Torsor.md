# The twisted normalizer classes as a torsor

Sources:

- C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*,
  vol. 2, X.5.1, printed pp. 1204–1206
  (`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
  `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
- J.-P. Labesse and J.-L. Waldspurger, *La formule des traces tordue d'après le Friday
  Morning Seminar*, CRM Monograph Series 31, AMS, 2013 (arXiv:1204.2888;
  `labesse-waldspurger-2012-friday-morning-seminar`, SHA-256
  `5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`),
  chapter *Formules explicites*, section *Développement spectral fin*: the group
  $W^G(M)$ of the $s\in W^G$ with $s(M)=M$ modulo $W^M$ and its order $w^G(M)$, and
  the sums over $W^{\tilde G}(M)$ weighted by $1/w^G(M)$ that lead to the proposition
  labelled `spectrediscret` in the arXiv source.

## Mathematical content

The proper Levi terms of the discrete part (module
`Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Remainder`) are indexed, for a rational
Levi subgroup $M$, by the rational twisted normalizers $u=d\theta$ of $M$ ($d\in G(F)$ with
$d\,\theta(M(F))\,d^{-1}=M(F)$) modulo $M(F)$ on the left (`TwistedClass GF MF θ`), and
weighted by $w(M)^{-1}|\det(u-1\mid\mathfrak a_M/\mathfrak a_G)|^{-1}$ with
$w(M)=[\operatorname{Norm}_{G(F)}(M(F)):M(F)]$ (`weylOrder`). This module proves the two
facts that make this indexing consistent:

1. The classes form a torsor under the rational Weyl group
   $W(M)=\operatorname{Norm}_{G(F)}(M(F))/M(F)$, acting by $[n]\cdot[u]=[nu]$. Hence there
   are exactly $w(M)$ classes when there is one; in the sources the sum over
   $W^{\tilde G}(M)$ carries the weight $1/w^G(M)$. The fact is elementary: if $u=d\theta$ and $u'=e\theta$ both normalize $M(F)$, then $ed^{-1}$
   normalizes $M(F)$.
2. Conjugation $u\mapsto nun^{-1}$ by $n\in\operatorname{Norm}_{G(F)}(M(F))$, that is
   $d\mapsto nd\,\theta(n)^{-1}$, permutes the classes and preserves
   $\det(u-1\mid\mathfrak a_M/\mathfrak a_G)$, the regularity and the coefficient. The
   hypothesis is that the action of $u$ on $\mathfrak a_M$ is compatible with the
   action $\rho$ of $\operatorname{Norm}_{G(F)}(M(F))$ on $\mathfrak a_M$:
   $(nu)_*=\rho(n)u_*$ and $(un)_*=u_*\rho(n)$, where $un=d\,\theta(n)\,\theta$, and
   $\rho(n)$ preserves $\mathfrak a_G$. This holds for the action by
   $\operatorname{Ad}$ on $X(M)_F$ and its dual $\mathfrak a_M$, which is functorial in
   the twisted element.

The quotient on the left equals the quotient on the right: $um=d\,\theta(m)\,\theta$ and
$d\,\theta(m)=(d\,\theta(m)\,d^{-1})\,d$ with $d\,\theta(m)\,d^{-1}\in M(F)$.

## Definitions

- `rationalNormalizer GF MF`: $\operatorname{Norm}_{G(F)}(M(F))$, the elements of $G(F)$
  normalizing $M(F)$.
- `WeylGroup GF MF`: the quotient group
  $\operatorname{Norm}_{G(F)}(M(F))/M(F)$. The subgroup $M(F)$ is normal in the
  normalizer (`normal_subgroupOf_rationalNormalizer`).
- The action of `rationalNormalizer GF MF` on the twisted normalizers and on the classes
  by left multiplication (instances). `weylAction` is the induced homomorphism from
  `WeylGroup GF MF` to the permutations of the classes, and it defines the action of
  `WeylGroup GF MF` on `TwistedClass GF MF θ`.
- `torsorEquiv q₀`: the bijection $W(M)\to$ classes, $w\mapsto w\cdot q_0$.
- `twistedConj hθ n`: the map $[u]\mapsto[nun^{-1}]$ on classes, for $\theta$
  preserving $G(F)$ (`hθ`).
- `LeviDatum.WeylCompatible L ρ`: the compatibility above, for a homomorphism
  `ρ` from `rationalNormalizer GF L.MF` to the endomorphisms of $\mathfrak a_M$.
- `RegularClass.twistedConj`: conjugation as a map of the regular classes.

## Results

### Membership

- `map_eq_self_iff`: for an automorphism $f$, $f(H)=H$ if and only if
  $x\in H\Leftrightarrow f(x)\in H$ for all $x$.
- `mem_twistedNormalizer_iff`: $d$ is a twisted normalizer if and only if $d\in G(F)$
  and $x\in M(F)\Leftrightarrow d\,\theta(x)\,d^{-1}\in M(F)$ for all $x$.
- `mem_rationalNormalizer_iff`: the analogous description of the normalizer.
- `mul_mem_twistedNormalizer`: $n\in\operatorname{Norm}_{G(F)}(M(F))$ and $d$ a twisted
  normalizer give the twisted normalizer $nd$.
- `mul_inv_mem_rationalNormalizer`: two twisted normalizers $d,e$ give
  $ed^{-1}\in\operatorname{Norm}_{G(F)}(M(F))$. Proof: write $h=d\,\theta(x)\,d^{-1}$; then
  $h\in M(F)\Leftrightarrow x\in M(F)\Leftrightarrow e\,\theta(x)\,e^{-1}\in M(F)$, and
  $e\,\theta(x)\,e^{-1}=(ed^{-1})h(ed^{-1})^{-1}$.

### The torsor

- `nat_card_weylGroup`: $|W(M)|=w(M)$ (`Nat.card`, so $0$ for an infinite group), by the
  definition of `weylOrder` as a relative index.
- `smul_mk`, `weyl_smul_mk`: $[n]\cdot[d]=[nd]$.
- `smul_eq_of_mem`: $M(F)$ fixes every class: $[md]=[d]$.
- The action of `WeylGroup GF MF` is transitive (instance
  `MulAction.IsPretransitive`): $[ed^{-1}]\cdot[d]=[e]$.
- `eq_one_of_smul_eq` (**freeness**): $[n]\cdot q=q$ forces $[n]=1$: from $[nd]=[d]$,
  $d(nd)^{-1}=n^{-1}\in M(F)$.
- `torsorEquiv`, `torsorEquiv_apply`: for every class $q_0$, $w\mapsto w\cdot q_0$ is a
  bijection.
- `nat_card_twistedClass`: when there is a class, the number of classes is $w(M)$.
- `mul_apply_mem_twistedNormalizer`, `mk_mul_apply`: for $M(F)\le G(F)$ and
  $m\in M(F)$, $d\,\theta(m)$ is a twisted normalizer in the class of $d$, so classes
  modulo $M(F)$ on the left are classes modulo $M(F)$ on the right.

### Conjugation

- `conj_mem_twistedNormalizer`: for $\theta$ preserving $G(F)$, $nd\,\theta(n)^{-1}$ is a
  twisted normalizer. Proof: $x\in M(F)\Leftrightarrow n^{-1}xn\in M(F)
  \Leftrightarrow d\,\theta(n^{-1}xn)\,d^{-1}\in M(F)\Leftrightarrow
  n\,d\,\theta(n^{-1}xn)\,d^{-1}n^{-1}\in M(F)$, and the last element is
  $(nd\,\theta(n)^{-1})\,\theta(x)\,(nd\,\theta(n)^{-1})^{-1}$.
- `twistedConj_mk`: $[d]\mapsto[nd\,\theta(n)^{-1}]$.
- `twistedConj_of_mem`: conjugation by $m\in M(F)$ fixes every class, since
  $d\,(md\,\theta(m)^{-1})^{-1}=(d\,\theta(m)\,d^{-1})\,m^{-1}\in M(F)$.

### Determinants

- `quotientDet_comp`: $\det(fg\mid V/W)=\det(f\mid V/W)\det(g\mid V/W)$.
- `quotientDet_id`: $\det(1\mid V/W)=1$.
- `quotientDet_conj`: if $ab=1$ and $a$, $b$, $e$ preserve $W$, then
  $\det(aeb\mid V/W)=\det(e\mid V/W)$.
- `LeviDatum.det_conj` (**invariance of the determinant**): under
  `LeviDatum.WeylCompatible`,
  $\det(nun^{-1}-1\mid\mathfrak a_M/\mathfrak a_G)=\det(u-1\mid\mathfrak a_M/\mathfrak a_G)$.
  Proof: $(nun^{-1})_*=\rho(n)\,u_*\,\rho(n^{-1})$ by the two compatibilities, so
  $(nun^{-1})_*-1=\rho(n)(u_*-1)\rho(n)^{-1}$, and `quotientDet_conj` applies.
- `LeviDatum.classDet_twistedConj`, `LeviDatum.coefficient_twistedConj`: the
  determinant and the coefficient of a class are invariant under `twistedConj`.
- `RegularClass.twistedConj_val`: conjugation of a regular class is the conjugation of
  the underlying class.
