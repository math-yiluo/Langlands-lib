# Torsors under connected reductive groups over the geometric adeles

Let $F$ be a number field and $B=\bar F\otimes_F\mathbb A_F$ (`GeomAdeles F`), the
direct limit of the adele rings $\mathbb A_K$ over the finite extensions $K\subset\bar F$
of $F$ (Labesse 1999, §1.4, p. 24). `geomAdelicSpec F` is $\operatorname{Spec}B$ as a
scheme over $\operatorname{Spec}F$.

## Cosets given by local representatives

For a map of group schemes $a:A\to H$ over $F$, `GeomAdelicCoset a` is a left coset of
$A$ in $H$ over $\operatorname{Spec}B$, described in the same way as `AdelicCoset` in
[`AdelicCosets`](AdelicCosets.md) describes points of $I\backslash G$ over $\mathbb A_F$.
For every $u:U\to\operatorname{Spec}B$ it gives the set `sections U u` of points of $H$ over
$U$ lying in the coset. These sets pull back (`pull`); membership descends along maps
$V\to U$ that are flat, surjective and locally of finite presentation (`descend`); some
such cover of $\operatorname{Spec}B$ carries a representative (`localSection`); and if $x$ is
a representative over $U$, then $y$ is one exactly when $yx^{-1}$ is a point of $A$ over
$U$, that is lies in `SubgroupFunctor.range a` (`coset`). When $a$ is a closed subgroup,
the sheaf of representatives is thus an fppf torsor under $A_B$ acting by left
multiplication, embedded in $H_B$.

## The statement

`GeomAdelicTorsorStatement` says: if $A$ is connected reductive (`IsConnectedReductive A`)
and $a$ is a closed subgroup (`IsClosedSubgroup a`), then every such coset has a
representative over $\operatorname{Spec}B$ itself, `sections (geomAdelicSpec F) (𝟙 _)` being
nonempty. In other words, $H^1(B,A)$ is trivial for the fppf topology.

## Origin

This is the vanishing behind Labesse (1999), Proposition 1.4.1, pp. 25–26, and the proof
there, which follows Kottwitz–Shelstad (1999), Lemmas C.1.A and C.1.B. An $A$-torsor over
$B$ is of finite presentation, so it comes from a torsor over some $\mathbb A_K$, and from a
torsor over $\prod_{w\in S}K_w\times\prod_{w\notin S}\mathcal O_w$ for a finite set $S$ of
places outside which $A$ has a connected reductive model. At each $w\notin S$ the torsor has
an $\mathcal O_w$-point by Lang's theorem for the connected special fibre and Hensel's lemma,
which is the step $H^1(K_w/F_v,G_1(\mathcal O_w))=1$ of Labesse's proof. At the finitely
many $w\in S$ it acquires a point over a finite extension of $K_w$, and these finitely many
local extensions are all realised by one finite extension $L$ of $K$. The torsor is then
trivial over $\mathbb A_L$, hence over $B$.

## Sources

* J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque 257
  (1999), §1.4, pp. 24–26, Proposition 1.4.1 and its proof.
* R. E. Kottwitz and D. Shelstad, *Foundations of twisted endoscopy*, Astérisque 255
  (1999), Appendix C, §C.1.
