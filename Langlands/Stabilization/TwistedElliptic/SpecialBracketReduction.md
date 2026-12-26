# Reduction of the bracket calculation for an inner form

This module states `SpecialBracketReductionStatement`, the implication
$$
\text{(A)}\wedge\text{(B)}\wedge\text{(C)}\wedge\text{(D)}\wedge\text{(E)}\wedge\text{(F)}
\Longrightarrow \texttt{SpecialBracketStatement}
$$
([`SpecialBracket`](SpecialBracket.md)). (A)–(D) are the four statements defined here. (E) is
`SpecialSpaceStatement` ([`SpecialSpace`](SpecialSpace.md)) and (F) is
`TransporterClassStatement` ([`ObstructionClass`](ObstructionClass.md)). All six enter only
as hypotheses. This module does not prove them.

## Notation

Write $\mathbb B=\bar F\otimes_F\mathbb A_F$ for `GeomAdeles F`. `WidePoints H` is $H(\mathbb B)$,
and `wideMap f` is the map that $f$ induces on $\mathbb B$-points. For a torus resolution `R` of
the stable centralizer in the quasi-split group $L$ (`L.group`), $\pi=d_G\circ\pi_G:C_G\to L$
is the simply connected cover of the derived group. The maximal torus is $t:T\to L$, its
inverse image $t_{\rm sc}:T_{\rm sc}\to C_G$, and $r:T_{\rm sc}\to T$. For an enlargement `P`,
$j:L\to H$ is the enlargement map and $t_H:T_H\to H$ its maximal torus. Then
`ambientCover` is $j\circ\pi$, `stableCover` is $j\circ\pi\circ\mathrm{lift}$ and
`constantPoint` sends $c\in L(\bar F)$ to the constant point $j(c)\in H(\mathbb B)$.

`R.AmbientConj h a b` is `LiftedConjugation π (center L) h a b`. It says that after some flat,
surjective, locally finitely presented cover of $\operatorname{Spec}\mathbb B$, $h=z\,\pi(k)$
with $z$ central and $b=kak^{-1}$. So $b$ is $a$ conjugated by a local lift of $h$ modulo the
centre. `P.EnlConj h a b` is the same through $j\circ\pi$ modulo the centre of $H$.

## The predicates

`TorusResolution.InnerLaws R D` collects the following facts.

- The lifted action. `exists_conj` and `unique_conj` say that `AmbientConj h a` determines a
  unique $b$. By `mul_conj`, `comp_conj` and `galois_conj`, $a\mapsto b$ is multiplicative in
  $a$, composes in $h$ and commutes with $\mathrm{Gal}(\bar F/F)$. `conj_cover` makes it
  ordinary conjugation for $h=\pi(X)$. `proj_conj` gives $\pi(b)=h\,\pi(a)\,h^{-1}$.
  `central_conj` says it fixes constant central points. `torus_conj` says that $t(s)$ fixes
  $t_{\rm sc}(T_{\rm sc}(\mathbb B))$.
- Centres. `diag_central_C` and `diag_central_L` say that central geometric points of $C_G$
  and $L$ commute with all $\mathbb B$-points. `smul_central` says that the Galois action
  preserves central points. `kernel_central` says $\pi^{-1}(Z(L))(\bar F)\subseteq Z(C_G)$,
  and `lift_central` says that every $x\in L(\bar F)$ is $\pi(X)$ times a central point.
- `factor`: $L(\mathbb B)=\pi(C_G(\mathbb B))\,t(T(\mathbb B))$.
- `descent`: $\psi(g)\,u_\sigma=u_\sigma\,\sigma(\psi(g))$ in $L(\mathbb B)$ for
  $g\in G(\mathbb A_F)$, where $\psi$ is `D.linearPart` and $u$ is the twisting cochain of
  the inner form `D`.

`TorusResolution.SmallNearOne R D` says the following. For every $g_0\in G(\mathbb A_F)$ and
every neighbourhood $W$ of $1$ in $T(\mathbb A_F)$, every $g$ near $g_0$ satisfies
`R.HasInnerAb D (g₀⁻¹ * g) (R.ambientEdge s)` for some $s\in W$.

`TorusResolution.ImageCovers R D` says that every $z\in H^0_{\rm ab}(\mathbb A_F,L)$
(`AmbientH0`) has the same image under `ambientToClasses` as some class $z'$ with
`R.HasInnerAb D g z'` for some $g\in G(\mathbb A_F)$.

`Enlargement.TranslateLaws P` collects `exists_conj`, `unique_conj`, `mul_conj`,
`comp_conj`, `conj_cover`, `galois_conj` and `proj_conj` for `EnlConj`, with $j\circ\pi$ in
place of $\pi$ and the Galois action on $H$. Its `torus_conj` says that $t_H(T_H(\mathbb B))$
fixes $t_{\rm sc}(T_{\rm sc}(\mathbb B))$. It has three further facts.

- `conj_j`: `AmbientConj h a b` implies `EnlConj (j h) a b`.
- `central_j`: for central $c\in L(\bar F)$, `constantPoint c` commutes with $H(\mathbb B)$.
- `centerJ_commute`: for $b$ in `L.centerJ q`, `constantPoint b` commutes with the image of
  `stableCover`.

## The input statements

Each statement quantifies over a number field $F$, a connected reductive $G$ with an inner
form `D` of the quasi-split chart $L$, a special point $q$ (`D.IsSpecialPoint q`), a stable
model `M` and a torus resolution `R`.

- (A) `InnerLawsStatement`: `R.InnerLaws D`.
- (B) `InnerSmallNearOneStatement`: `R.SmallNearOne D`.
- (C) `InnerImageCoversStatement`: `R.ImageCovers D`.
- (D) `TranslateLawsStatement`: `P.TranslateLaws` for every enlargement `P` of `R`.

## Mathematical origin

These inputs isolate the structural facts used in Labesse, *Stable twisted trace formula:
elliptic terms* (2004), §IV.2 and §V.3. On pp. 525–526 Labesse fixes an admissible $x$
and defines $I_x$ using its endpoint. The rule $y\mapsto x\psi(y)$ on representatives
induces a bijection from $H^0(\mathbb A_F,I_x\backslash G)$ to the special space
$\mathcal A(\mathbb A_F,\delta^*,L)$. Separately, each $g\in G(\mathbb A_F)$ acts on the
special space by right translation $[x]\mapsto[x\psi(g)]$. `SpecialBracketStatement`
describes the effect of this action on the relative class in
$H^0_{\rm ab}(\mathbb A_F/F,I^*\backslash G^*)$.

- (A) and (D). Fppf-locally, $L=Z(L)\cdot\pi(C_G)$, and $\pi^{-1}(Z(L))=Z(C_G)$. So
  conjugation by a local lift of $h$ is well defined on $C_G$, and it descends to
  $\mathbb B$-points because $C_G$ is affine. Likewise $T=Z(L)\cdot\pi(T_{\rm sc})$ with
  $T_{\rm sc}$ commutative, which gives `torus_conj`. In an enlargement, $H$ is generated by
  $j(L)$ and the central torus. So $j(Z(L))$ is central, $j^{-1}(Z(H))=Z(L)$ and $T_H$ is
  generated by $j(T)$ and the central torus. This gives the laws for `EnlConj`, `conj_j` and
  `central_j`. The map $C_G\times T\to L$, $(c,s)\mapsto\pi(c)s$, is a torsor under the
  torus $T_{\rm sc}$. This torus splits over $\mathbb B$, and line bundles on $\mathbb B$ are
  trivial, which gives `factor`. `descent` is the descent equation of the inner twist on
  $\mathbb B$-points. On $\bar F$-points the field `group_descent` of `TwistedInnerForm`
  states $\psi(\sigma g)=u_\sigma\,\sigma(\psi(g))\,u_\sigma^{-1}$, where
  $\psi$ is the group isomorphism `geomIso D.groupIso`. The twisted-space coordinate
  $\phi(g)$ also includes the origin, which `D.linearPart` removes. A point $b$
  of `L.centerJ q` centralizes the geometric points of the identity component of the stable
  centralizer. That component contains the image of the stable simply connected cover, and
  its $\bar F$-points are Zariski dense, which gives `centerJ_commute`.
- (B) is the continuity of abelianization $G(\mathbb A_F)\to H^0_{\rm ab}(\mathbb A_F,G)$,
  stated through `ambientEdge`, from which the group topology of `AmbientH0` is coinduced.
- (C) is the statement that the ambient image in $H^0_{\rm ab}(\mathbb A_F/F,I^*\backslash
  G^*)$ is already the image of $G(\mathbb A_F)$. At finite places abelianization
  $G(F_v)\to H^0_{\rm ab}(F_v,G)$ is surjective by Kneser's theorem
  $H^1(F_v,G_{\rm sc})=1$. At the real places, the defect lies in $H^1(F_v,G_{\rm sc})$.
  The Hasse principle for simply connected groups lifts it to $H^1(F,G_{\rm sc})$, and the
  injectivity of abelianization on $Ш^1(F,G)$ shows that the lift dies in $H^1(F,G)$. So
  the defect comes from $H^0_{\rm ab}(F,G)$, whose image is trivial in the classes for
  $\mathbb A_F/F$.

The derivation of `SpecialBracketStatement` from (A)–(F) is the cochain calculation
described in [`SpecialBracket`](SpecialBracket.md), written for the representatives of
`HasInnerAb` and of `Enlargement.Factorization`.
