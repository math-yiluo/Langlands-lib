# Normalizations of transfer factors: Langlands–Shelstad, Kottwitz–Shelstad and Kaletha

Several normalizations of endoscopic transfer factors appear in the literature. They differ in the sign of the endoscopic element, in the normalization of the Langlands correspondence for tori, in the direction of the invariant $\mathrm{inv}(\delta,\delta')$ and in whether the discriminant term $\Delta_{IV}$ is included. This note records each variant with its source formula, so that statements taken from different sources can be compared exactly. It is a map of the sources. The Lean declarations named in the last section define endoscopic data and fix none of these normalizations.

Pages are printed pages. In KS12 and K the printed page equals the PDF page. LS and KS99 are cited by section.

* LS is R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. **278** (1987), 219–271, `langlands-shelstad-1987-definition-transfer-factors`, SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`.
* KS99 is R. Kottwitz and D. Shelstad, *Foundations of twisted endoscopy*, Astérisque **255** (1999), `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`.
* KS12 is R. Kottwitz and D. Shelstad, [*On splitting invariants and sign conventions in endoscopic transfer*](https://arxiv.org/abs/1201.5658v1), arXiv:1201.5658v1, `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`.
* K is T. Kaletha, [*Covers of reductive groups and functoriality*](https://arxiv.org/abs/2209.14357v2), arXiv:2209.14357v2, `kaletha-covers-2209-14357-v2`, SHA-256 `0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`.

## Standard endoscopy: four variants

LS §3 defines the factor
$$\Delta=\Delta_I\,\Delta_{II}\,\Delta_{III_1}\,\Delta_{III_2}\,\Delta_{IV}$$
for an endoscopic datum $(H,s,\xi)$, after the choice of a z-extension $H_1\to H$ and an L-embedding of $\mathcal H$ into ${}^LH_1$. LS §3.7 obtains it from the relative factor $\Delta(\gamma_H,\gamma_G;\bar\gamma_H,\bar\gamma_G)$ after choosing its value at one pair $(\bar\gamma_H,\bar\gamma_G)$ arbitrarily. The factor is therefore determined up to a scalar multiple. For quasi-split $G$ the same section gives the product $\Delta_0$ of the terms, which depends on an $F$-splitting. LS normalize the Tate–Nakayama pairing in $\Delta_I$, $\Delta_{III_1}$ and the Langlands pairing for tori in $\Delta_{III_2}$ by the classical normalization of $W_F^{ab}\to F^\times$ (K, p. 61). These factors are adapted to the classical Langlands correspondence (KS12 §5.1, p. 12).

KS12 §5.1 (pp. 12–13) introduces three further variants for the same datum.

* **$\Delta_D$ (renormalized correspondence).** Only $\Delta_{III_2}$ changes. With $a(\chi)\in H^1(W_F,\hat T)$ the class attached to the $\chi$-data $\chi=\{\chi_\alpha\}$ (LS §3.5), KS12 (5.1.1)–(5.1.2) read
  $$\Delta_{III_2}=\langle\gamma,a(\chi)\rangle,\qquad \Delta_{III_2,D}=\langle\gamma,a_D(\chi)\rangle_D=\langle\gamma,a(\chi^{-1})\rangle^{-1}.$$
  Here $\langle\cdot,\cdot\rangle_D$ is the renormalized Langlands pairing of KS12 §4.3, the inverse of the classical one. The renormalized correspondence is $\Pi_D(\varphi):=\Pi({}^L\theta_0\circ\varphi)$ (KS12 §4, p. 12). For tori, $\theta_0$ is inversion. For $GL_n$ the substitution replaces the parameter by its contragredient, which in a global setting exchanges the arithmetic and the geometric Frobenius.
* **$\Delta'$ and $\Delta'_D$.** If $(H,s,\xi)$ is a standard endoscopic datum, so is $(H,s^{-1},\xi)$. Its factors $\Delta$ and $\Delta_D$ are regarded as factors $\Delta'$ and $\Delta'_D$ for $(H,s,\xi)$. K (4.2.1), p. 61 writes
  $$\Delta'=\Delta_I^{-1}\,\Delta_{II}\,\Delta_{III_1}^{-1}\,\Delta_{III_2}\,\Delta_{IV}.$$
  K notes that inverting $s$ effects the switch, because $\Delta_I$ and $\Delta_{III_1}$ are formed by pairing cohomological invariants with $s$.

## Twisted endoscopy: the correction of KS99

KS99 proposed the factor $\Delta_I\Delta_{II}\Delta_{III}\Delta_{IV}$, with $\Delta_{III}$ formed through hypercohomology of a complex of tori of length 2. KS12 (p. 2) records that this product is not independent of the $\chi$-data: changing the $\chi$-data multiplies $\Delta_{II}$ and $\Delta_{III}$ by the same factor. Hence one of them must occur with exponent $-1$. Since $\Delta_I$ and $\Delta_{III}$ are linked, inverting $\Delta_{III}$ forces inverting $\Delta_I$ too.

KS12 §§2–3 also replace $\Delta_I$ by $\Delta_I^{new}$, defined through a twisted splitting invariant $\lambda(T,\theta)\in H^1(k,T^\theta)$. The image of $\lambda(T,\theta)$ in $H^1(k,T)$ is the splitting invariant $\lambda(T)$ of LS, computed from $\theta$-invariant a-data. The two corrected twisted factors are as follows.

* **$\Delta_D$**, KS12 (1.0.3):
  $$\Delta_D:=\Delta_I^{new}\,\Delta_{II}^{-1}\,\Delta_{III}\,\Delta_{IV}.$$
  KS12 §5.3 (p. 13) defines it as $\Delta_I^{new}\Delta_{II}\Delta_{III}^{new}\Delta_{IV}$, where $\Delta_{III}^{new}$ is the term $\Delta_{III}$ of KS99 for the inverse $\chi$-data. It is adapted to the renormalized correspondence. With it, the quasicharacters of KS99 are defined by the renormalized pairing: $\omega(g)=\langle g,a\rangle_D$ and $\lambda_{H_1}(z_1)=\langle z_1,b\rangle_D$ (KS12 p. 14). KS12 states that all properties stated in KS99 hold for $\Delta_D$ with this reading, and that in standard endoscopy it reduces to the standard $\Delta_D$.
* **$\Delta'$**, KS12 (1.0.4) = (5.4.1), p. 14:
  $$\Delta':=(\Delta_I^{new}\,\Delta_{III})^{-1}\,\Delta_{II}\,\Delta_{IV}.$$
  It is adapted to the classical correspondence, with $\omega(g)=\langle g,a\rangle$ and $\lambda_{H_1}(z_1)=\langle z_1,b\rangle$. Lemma 5.1.C and Theorem 5.1.D(2) of KS99 hold for $\Delta'$. Theorem 5.1.D(1) becomes
  $$\Delta'(\gamma_1,\delta')=\langle\mathrm{inv}(\delta,\delta'),\kappa_\delta\rangle^{-1}\,\Delta'(\gamma_1,\delta)\qquad\text{(KS12 p. 14)}.$$
  In standard endoscopy, $\Delta'$ reduces to the standard $\Delta'$.

The Whittaker normalizations are KS12 (5.5.1)–(5.5.2), p. 15:
$$\Delta^\lambda_D=\varepsilon_L(V,\psi)\,\Delta_I^{new}\,\Delta_{II}^{-1}\,\Delta_{III}\,\Delta_{IV},\qquad \Delta'_\lambda=\varepsilon_L(V,\psi)\,(\Delta_I^{new}\,\Delta_{III})^{-1}\,\Delta_{II}\,\Delta_{IV}.$$
KS12 notes on p. 15 that the square of $\varepsilon_L(V,\psi)$ is $\pm1$, so $\varepsilon_L(V,\psi)$ need not equal its inverse. Both definitions use $\varepsilon_L(V,\psi)$ itself, not its inverse. The same page defines the pinned factor $\Delta'_0:=(\Delta_I^{new}\Delta_{III})^{-1}\Delta_{II}\Delta_{IV}$.

## The direction of $\mathrm{inv}(\delta,\delta')$

K (p. 61) defines $\mathrm{inv}(\delta,\delta')\in H^1(F,T_\delta)$ as the class of $g^{-1}\sigma(g)$ for any $g\in G(\bar F)$ with $g\delta g^{-1}=\delta'$. With this convention, K states:

* $\Delta(\gamma_1,\delta')=\Delta(\gamma_1,\delta)\,\langle\mathrm{inv}(\delta,\delta'),\hat\varphi_{\gamma,\delta}^{-1}(s)\rangle^{-1}$ for the LS factor (LS §3.4);
* $\Delta'(\gamma_1,\delta')=\Delta'(\gamma_1,\delta)\,\langle\mathrm{inv}(\delta,\delta'),\hat\varphi_{\gamma,\delta}^{-1}(s)\rangle$ for $\Delta'$ as in K (4.2.1).

Here $\varphi_{\gamma,\delta}:T_\gamma\to T_\delta$ is the admissible isomorphism mapping $\gamma$ to $\delta$. The identity of KS12 p. 14 quoted above seems to have the opposite sign. K (p. 62) explains that the notation $\mathrm{inv}(\delta,\delta')$ of KS12 is that of KS99 §5.3, which is the inverse of the class used in K (4.2.1). After this translation the two statements agree. When citing a transformation law under stable conjugacy, record whose $\mathrm{inv}$ it uses.

## $\Delta_{IV}$ and normalized orbital integrals

LS §3.6 defines
$$\Delta_{IV}(\gamma_H,\gamma_G)=D_{G^*}(\gamma)\,D_H(\gamma_H)^{-1},\qquad D_{G^*}(\gamma)=\Bigl|\prod_\alpha(\alpha(\gamma)-1)\Bigr|^{1/2},$$
with the product over all roots of $T$ in $G^*$. This term depends only on the stable classes. K (p. 62) follows Waldspurger in normalizing orbital integrals and characters by the Weyl discriminant, and therefore omits $\Delta_{IV}$.

The two forms of the transfer identity are equivalent. Write $\Delta=\Delta^{\flat}\Delta_{IV}$ with $\Delta^\flat$ the product of the remaining terms. Then
$$SO_{\gamma_H}(f^H)=\sum_\gamma\Delta(\gamma_H,\gamma)\,O_\gamma(f)$$
for unnormalized (stable) orbital integrals is the same as
$$D_H(\gamma_H)\,SO_{\gamma_H}(f^H)=\sum_\gamma\Delta^\flat(\gamma_H,\gamma)\,D_G(\gamma)\,O_\gamma(f),$$
obtained by multiplying by $D_H(\gamma_H)$. The function $D_G$ is constant on the stable class summed over. The same computation applies to twisted factors. There KS99 §4.5 defines $\Delta_{IV}(\gamma_1,\delta)$ as the quotient of
$$D_{G\theta}(\delta)=\bigl|\det\bigl(\mathrm{Ad}(\delta)\circ\theta-1;\ \mathrm{Lie}(G)/\mathrm{Lie}(G^{\delta\theta})\bigr)\bigr|^{1/2}$$
by $D_H(\gamma)=|\det(\mathrm{Ad}(\gamma)-1;\mathrm{Lie}(H)/\mathrm{Lie}(T_H))|^{1/2}$, where $G^{\delta\theta}$ is the centralizer of $\delta\theta$ in $G$. Omitting $\Delta_{IV}$ then corresponds to normalizing twisted orbital integrals by $D_{G\theta}$.

## Fixing the constant

K (p. 62) separates the choice above from fixing the scalar multiple. For quasi-split $G$, a pinning or a Whittaker datum gives the normalizations $\Delta'_0$ and $\Delta'_\lambda$ of KS12 §5.5. Otherwise one fixes a pinning or Whittaker datum of the quasi-split inner form together with a rigid inner twist; K refers to Kaletha, *Rigid inner forms of real and p-adic groups* (2016), (5.10), for the resulting normalization of $\Delta'$.

## Relation to the Lean data

The module `Langlands.Endoscopy.Data.Basic` defines endoscopic data in a matrix model of the L-group as the structure `Langlands.Endoscopy.Data.EndoscopicDatum`. The element $\tilde s$ of the twisted dual space is its field `s`. Standard data are the abbreviation `Langlands.Endoscopy.Data.StandardEndoscopicDatum`. For standard data, passing from $\Delta$ to $\Delta'$ means replacing the element recorded in this field by its inverse. Mathematically, $(H,s^{-1},\xi)$ is again an endoscopic datum (KS12 §5.1). The modules `Langlands.Endoscopy.Data.Basic` and `Langlands.Endoscopy.Data.Out` neither construct this inverted datum nor contain any transfer factor.
