# Special prenorms at strongly regular points

`regularPrenorm` proves `RegularPrenormStatement` (module
[`RegularPrenorm`](RegularPrenorm.md)), the strongly regular case of Labesse,
*Stable twisted trace formula: elliptic terms* (J. Inst. Math. Jussieu 3, 2004),
Theorem III.4.9 (printed p. 509). It applies `regularPrenorm_of` to two theorems.

- [`invariantBorelExistence`](../../Endoscopy/SimultaneousTransfer/InvariantBorelExistenceProof.md)
  shows that an automorphism of a connected reductive group over an algebraically closed field
  that preserves a Borel pair has a fixed regular cocharacter adapted to that pair
  (the cocharacter version of the first step of Labesse, Lemma II.1.1).
- [`quasiSplitTorusTransfer`](QuasiSplitTorusTransferProof.md) transfers a maximal
  torus of a connected reductive group to the quasi-split inner form (Kottwitz,
  *Rational conjugacy classes in reductive groups*, 1982, Corollary 2.2). Labesse,
  Lemma III.3.1, uses this method with the further constraint that the conjugator
  lie in the connected fixed group. Here only membership of the translated
  cochain in the transported torus is needed.

## Statement

Let $F$ have characteristic zero, $G$ be connected reductive over $F$ with
automorphism $\theta$, $L$ a quasi-split chart and $D$ a `TwistedInnerForm θ L`.
Write $\psi$ for the group isomorphism of $D$ and $\varphi$ for the map of twisted
spaces with coordinate $\varphi(p)=\psi(p)\,D.\mathrm{origin}$. For a rational
point $p$ of $G$ such that $p\theta$ is strongly regular (a `RegularModel θ p`
exists), `SpecialPrenormConclusion` has two parts.

1. Some point $q$ of the quasi-split group over $\bar F$ carries a special `LPair`
   that is a prenorm for $p\theta$, and its stable centralizer $I_q$ has an $F$-model
   with quasi-split identity component (`QuasiSplitI`).
2. For every special pair $A=(q,a)$ that is a prenorm for $p\theta$, $I_q$ has a closed
   $F$-model. For every $x$ realizing both $q=x\varphi(p)\theta^*(x)^{-1}$ and
   $a_\sigma=xu_\sigma\sigma(x)^{-1}$, $\mathrm{Int}(x)\circ\psi$ identifies the stable
   centralizers with inner Galois discrepancy (`IdentifiesInner`).

## Proof

`TwistedInnerForm.special_descends_identifies` in
[`SpecialPrenormInner`](SpecialPrenormInner.md) gives part 2 without using regularity.

The construction in part 1 follows the proof of Labesse III.3.4 (printed p. 501).

1. `RegularModel.exists_preservedEnclosingTorus` (module
   [`PreservedEnclosingTorus`](../../Endoscopy/SimultaneousTransfer/PreservedEnclosingTorus.md)),
   using `invariantBorelExistence`, gives a maximal $F$-torus $t : T \to G$ containing the
   full centralizer of $p\theta$, whose base change is the torus of a Borel pair of
   $G_{\bar F}$ preserved by $\mathrm{Ad}(p\theta)$.
2. `RegularPrenormProof.exists_translatedCochain_mem` applies `quasiSplitTorusTransfer` to
   $\psi$, the cochain $u$ of $D$ and the torus $t$. It gives $x$ with
   $x\,u_\sigma\,\sigma(x)^{-1} = x\,\psi(t(s_\sigma))\,x^{-1}$ for some
   $s_\sigma \in T(\bar F)$, a point of the transported torus
   (`RegularPrenormPair.mem_pairTorus`).
3. `RegularPrenormPair.regularPair` is then a special `LPair` at
   $q = x\,\varphi(p)\,\theta^*(x)^{-1}$ that is a prenorm for $p\theta$
   by `regularPair_special` and `regularPair_isPrenorm` in
   [`RegularPrenormPair`](RegularPrenormPair.md).
4. `SpecialPrenormInner.descendsI` (the first half of part 2) gives a closed $F$-model
   of $I_q$, and
   `RegularPrenormQuasiSplit.quasiSplitI` (module
   [`RegularPrenormQuasiSplit`](RegularPrenormQuasiSplit.md)) shows that its identity
   component is a torus, hence quasi-split.

## Steinberg's theorem in step 2

Write $H=G^*$ for the quasi-split group of $L$ and $\rho:C\to H$ for the
simply connected cover of $H_{\rm der}$ followed by inclusion. The reduction in
[`TorusTransferRegular`](TorusTransferRegular.md) first fixes an exponent $N>0$.
It is the product of the geometric kernel orders of the central isogenies
$Z\times H_{\rm der}\to H$ (with $Z$ a maximal central torus) and
$C\to H_{\rm der}$. Taking these powers in succession removes the ambiguities
in splitting off a central factor and lifting the derived factor.

Now choose $r\in t(T(F))$ with $r^N$ strongly regular, using density of
rational points of $T$ and surjectivity of the geometric power map. For
$w=\psi(r)$, the descent equation $w=u_\sigma\sigma(w)u_\sigma^{-1}$ makes
the conjugacy class of $w$ Galois-stable. The choice of $N$ gives
$w^N=z\rho(y)$ with $z$ central and Galois-fixed and the class of $y$ in
$C(\bar F)$ Galois-stable. The centralizer of $w^N$ lies in
$J=\psi(t(T_{\bar F}))$, so that of $y$ lies in the maximal torus
$\rho^{-1}(J)$.

The derived group and its simply connected cover inherit quasi-splitness.
Thus `TorusTransfer.fixed_conjugate` can use
[`quasiSplitSteinbergQuotient`](../../GroupScheme/Rational/QuasiSplitSteinbergQuotient.md)
on $C$. The class of $y$ gives a Galois-fixed quotient point, which descends to
$F$. Rational lifting and conjugacy in the fibre give a conjugate of $y$ fixed
by Galois. Mapping the conjugator down to $x\in H(\bar F)$ shows that
$xw^Nx^{-1}$ is fixed too. Comparing this with the descent equation above
shows that $u_\sigma\sigma(x)^{-1}x$ centralizes $w^N$ for every $\sigma$.
It therefore lies in $J(\bar F)$, giving the required cochain in
$xJ(\bar F)x^{-1}$ with one and the same $x$.
