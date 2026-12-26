# Proof of the orbit and stabilizer assertion for elliptic endoscopic pairs

`Langlands.Stabilization.TwistedElliptic.endoscopicAutomorphismGeometry`
proves [`EndoscopicAutomorphismGeometryStatement`](EndoscopicAutomorphismGeometry.md)
in an arbitrary universe. The result separates the geometric arguments in
the orbit criterion of Labesse, *Stable twisted trace formula: elliptic terms*
(2004), §IV.3, pp. 518–519.

1. `stable_equivalence_points` in
   [`StableGroupTransport`](StableGroupTransport.md) proves stable conjugacy
   is an equivalence relation on rational points of the central form.
2. Assume `A.RealizesSelfEquivalences`. Then `inner_normal_of_realizes`
   proves normality of `A.inner`, and `mem_autAt_iff` in
   [`EndoscopicFixes`](EndoscopicFixes.md) identifies `A.autAt c` with the
   elements satisfying `A.Fixes c` at every geometric point $c$.
3. Assume also `A.I.Weyl ≤ A.Aut`. For rational $c$ and any comparison
   `A.Carries B w`, `classifies` proves `A.Classifies B w c` as detailed below.

## Notation

Write $i_A,i_B$ for `A.M.incl`, `B.M.incl`, and $\sigma$ also for the Galois
action `A.I.T.gal σ` on the marked torus. `H.Acts m r` means
$m\,i(a)\,m^{-1}=i(r(a))$ for all $a$. For $u,v\in\operatorname{Aut}(A)$ put
$W_1=w\circ u$ and $W_2=w\circ v$. An image $p$ of $c$ through $u$ comes with
$e_1:H_A\cong H_B$ and $y_1$ such that
$e_1(i_A(a))=y_1\,i_B(W_1a)\,y_1^{-1}$. Similarly $q$ comes with $e_2$ and
$y_2$. So $p=y_1\,t_1\,y_1^{-1}$ and $q=y_2\,t_2\,y_2^{-1}$ with
$t_k=i_B(W_kc)$. By `QuotientGroup.eq` the claim is
$$
p\sim_{\mathrm{st}}q\iff u^{-1}v\in\operatorname{autAt}(c)\vee\operatorname{inner}.
$$
By [`Realization.mem_endoWeyl_iff`](EndoscopicWeylRealization.md),
$r\in$ `A.I.Weyl` exactly when some geometric point acts on the marked
torus by $r$. Write $I_t$ for the stable centralizer of $t$.

## Transport lemmas

* `Realization.Acts.mul`, `Realization.Acts.inv` and `Realization.acts_smul`
  describe composition, inversion and Galois conjugation of torus actions.
  The last uses that the torus embedding is defined over $F$ (`onPoints_smul`).
* If $(e,y)$ is compatible with a torus map $W$ and $m$ acts by $r$ on
  the source torus, `acts_push` gives $y^{-1}e(m)\,y$ acting by $W r W^{-1}$.
  `compat_symm` and `acts_pull` give the converse through $e^{-1}$.
  Taking a self-map $W$ provided by `exists_compatible` gives
  `inner_normal_of_realizes`, since the conjugate of each Weyl action is
  again a Weyl action by the normalizer description.
* `stable_push`, `centralWeyl_push` and `centralWeyl_pull` transport the
  stable centralizers and their Weyl actions by `mem_stableGroup_iso` and
  `mem_stableGroup_conj`.
* Applying $\sigma$ to the compatibility relation shows that
  $y^{-1}\sigma(y)$ acts on the target torus by the discrepancy
  `A.I.discrepancy B.I W σ` (`compat_smul`).
* `twistedAction W₁ W₂ ω σ` is
  $\omega^{-1}\,\delta_{W_2}(\sigma)\,(\sigma\omega\sigma^{-1})\,\delta_{W_1}(\sigma)^{-1}$,
  where $\delta_W$ is the discrepancy. If $n$ acts by $\omega$, then `galois_acts`
  shows that
  $$
  M_\sigma=n^{-1}\,(y_2^{-1}\sigma y_2)\,\sigma(n)\,(y_1^{-1}\sigma y_1)^{-1}
  $$
  acts by `twistedAction`. By `twistedAction_eq` the pullback
  $W_1^{-1}\operatorname{twistedAction}\,W_1$ is the discrepancy of
  $\bigl(W_2^{-1}\omega W_1\bigr)^{-1}$ for the pair `A`.

## The forward direction

Let $q=x^{-1}px$ with $x\,\sigma(x)^{-1}\in I_p$ for all $\sigma$. Then
$g=y_2^{-1}x^{-1}y_1$ satisfies $g\,t_1\,g^{-1}=t_2$. By `torus_normalize` there
is $h\in I_{t_2}$ centralizing $t_2$ such that $n=hg$ acts on the marked torus by
some $\omega$. Since $i_B$ is injective, $\omega(W_1c)=W_2c$.

* `acts_pull` transfers $n$ to an element of $H_A$ acting by
  $R=W_1^{-1}\omega W_1$. By the Weyl comparison, $R\in$ `A.I.Weyl`.
  The assumed inclusion `A.I.Weyl ≤ A.Aut` gives $R\in\operatorname{Aut}(A)$,
  so $R\in$ `A.inner`.
* `aut_relation` gives $v^{-1}uR=W_2^{-1}\omega W_1$. This fixes $c$, because
  $\omega(W_1c)=W_2c$.
* Its inverse $a=(v^{-1}uR)^{-1}$ satisfies `A.Fixes c`. Fixing $c$ was just
  shown. By `twistedAction_eq` and `centralWeyl_pull`, the discrepancy
  condition is that `twistedAction` lies in `B.centralWeyl (W₁ c)`. It is
  realized by $M_\sigma$, so it suffices that $M_\sigma\in I_{t_1}$. The private
  group identity `conjugator_identity`, with $x=y_1n^{-1}hy_2^{-1}$, gives
  $$
  M_\sigma=\Bigl(n^{-1}\,h\,\bigl(Y\sigma(h)Y^{-1}\bigr)^{-1}\,n\Bigr)^{-1}\cdot
  y_1^{-1}\bigl(x\,\sigma(x)^{-1}\bigr)y_1,\qquad Y=y_2^{-1}\sigma(y_2).
  $$
  - The second factor lies in $I_{t_1}$ by `mem_stableGroup_conj`, since
    $x\,\sigma(x)^{-1}\in I_p$ and $p=y_1t_1y_1^{-1}$.
  - $\sigma(h)\in I_{\sigma(t_2)}$ by `smul_mem_stableGroup`. Since $c$ is
    rational, $\sigma(c)=\kappa_A(\sigma)\,c$ with the central twist
    `A.I.T.centralTwist D σ`. By `A.aut_le`, $v$ has a representative in
    the ambient normalizer. Compose this geometric action with the one
    supplied by `Carries.geometric` for $w$. By `EndoscopicTorus.Carries.centralTwist`,
    $W_2$ carries $\kappa_A(\sigma)$ to $\kappa_B(\sigma)$. So `compat_smul` gives
    $Y\sigma(t_2)Y^{-1}=z_B(\sigma)\,t_2$ with $z_B(\sigma)$ central
    (`B.M.z_central`). By `mem_stableGroup_conj` and `stableGroup_central_mul`,
    $Y\sigma(h)Y^{-1}\in I_{t_2}$. Together with $h\in I_{t_2}$ and
    $n^{-1}t_2n=t_1$ this puts the first factor in $I_{t_1}$.
* Hence $a\in$ `A.autAt c` by `mem_autAt_iff`, and $u^{-1}v=R\,a$ lies in
  $\operatorname{autAt}(c)\vee\operatorname{inner}$.

## The reverse direction

Since `inner` is normal (`inner_normal_of_realizes`), the
join is the product set, so $u^{-1}v=R\,a$ with $R\in$ `A.inner` and
$a\in$ `A.autAt c`. Then $a$ satisfies `A.Fixes c` by `mem_autAt_iff`.

* By the Weyl comparison some $m$ acts by $R$ on the marked torus of `A`, and
  `acts_push` gives $n=y_1^{-1}e_1(m)\,y_1$ acting by $\omega=W_1RW_1^{-1}$.
  Then $a=(W_2^{-1}\omega W_1)^{-1}$, by `aut_relation`. Also $u(R(c))=v(c)$,
  since $a$ fixes $c$, and so $\omega(W_1c)=W_2c$.
* Put $x=y_1n^{-1}y_2^{-1}$. Then $x^{-1}px=y_2\,n\,t_1\,n^{-1}y_2^{-1}=q$.
* For each $\sigma$, $M_\sigma$ acts by `twistedAction` (`galois_acts`). By
  `centralWeyl_push` applied to the discrepancy condition of $a$ and
  `twistedAction_eq`, the same automorphism is realized by some $z\in I_{t_1}$.
  So $M_\sigma z^{-1}$ centralizes the marked torus. By
  `exists_incl_of_acts_one` it equals $i_B(b)$ for some $b$, which lies in
  $I_{t_1}$ by `incl_mem_stableGroup`. Hence $M_\sigma\in I_{t_1}$.
* Finally $x\,\sigma(x)^{-1}=y_1M_\sigma y_1^{-1}$, which lies in $I_p$ by
  `mem_stableGroup_conj`.

The route is a direct argument with the transporter $x$ and the normalizing
correction from `torus_normalize`. It does not use Labesse's description of
$\operatorname{Aut}(E,\gamma)$ through the simply connected cover.
