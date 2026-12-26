# Lifted conjugation on simply connected covers over the geometric adeles

A connected reductive group \(A\) acts by conjugation on the simply connected
cover \(A_{\rm sc}\) of its derived group. The image of
\(A_{\rm sc}\to A\) is the derived subgroup \(\mathcal D(A)\), which can be
proper in \(A\). This module states that the relation
`LiftedConjugation` of `Langlands.Stabilization.TwistedElliptic.ObstructionClass`
describes this action on points with values in
\[
 B=\bar F\otimes_F\mathbb A_F
\]
(the type `GeomAdeles F`; `WidePoints H` is \(H(B)\)). It also states the
same for the two variants that occur in the abelianization of adelic
transporters. The file states `LiftedConjugationStatement` and does not
prove it.

## The relation

Let \(\rho:C\to H\) be a homomorphism of group schemes over a number field
\(F\) and \(Z\) a subgroup functor of \(H\). For \(h\in H(B)\) and
\(x,y\in C(B)\), `LiftedConjugation ρ Z h x y` says: there are a flat,
surjective morphism \(p:U\to\operatorname{Spec}B\), locally of finite
presentation, and \(k\in C(U)\) with
\[
 p^*h\cdot\rho(k)^{-1}\in Z(U),\qquad p^*y=k\,(p^*x)\,k^{-1}.
\]
So \(k\) lifts \(h\) modulo \(Z\) after an fppf cover, and \(y\) is the
conjugate of \(x\) by the lift.

## The action predicate

For a subgroup \(K\subseteq H(B)\), `LiftedConjugation.IsAction ρ Z K` is
the conjunction of five clauses. Write \(h\cdot x=y\) for
`LiftedConjugation ρ Z h x y`.

1. *Existence and uniqueness.* For \(h\in K\) and \(x\in C(B)\) there is
   exactly one \(y\in C(B)\) with \(h\cdot x=y\).
2. *Homomorphism in \(x\).* For \(h\in K\), if \(h\cdot x=y\) and
   \(h\cdot x'=y'\) then \(h\cdot(xx')=yy'\).
3. *Multiplicativity in \(h\).* For \(h,h'\in K\), if \(h'\cdot x=y\) and
   \(h\cdot y=y'\) then \((hh')\cdot x=y'\).
4. *Inner case.* For all \(X,x\in C(B)\),
   \(\rho(X)\cdot x=XxX^{-1}\), with \(\rho(X)\) given by `wideMap ρ X`.
5. *Galois equivariance.* For \(\sigma\in\Gamma_F\) and \(h\in K\), if
   \(h\cdot x=y\) then \(\sigma(h)\cdot\sigma(x)=\sigma(y)\), with the
   Galois action `action` on \(B\)-points through the factor \(\bar F\).

By clause 1, \(h\cdot{-}\) is a map \(C(B)\to C(B)\) for each \(h\in K\).
Clause 2 makes it a group endomorphism and clause 3 makes \(h\mapsto
h\cdot{-}\) multiplicative. Clause 4 identifies the conjugation action
of \(C(B)\) through \(\rho\). Taking \(X=1\) gives the identity action,
so the endomorphisms for \(h\) and \(h^{-1}\) are inverse automorphisms.
Clause 5 expresses Galois equivariance on \(B\)-points.

## The three forms

`LiftedConjugationStatement` is the conjunction of three statements, each
quantified over the number field \(F\) and over all the group schemes
involved.

**1. Plain form.** Let \(a:A\to H\) be a closed subgroup and let
\(d:D\to A\), \(\pi:C\to D\) satisfy `IsSimplyConnectedDerivedCover d π`.
This hypothesis contains that \(A\) is connected reductive, that \(d\) is
the derived subgroup and that \(\pi\) is a simply connected central cover.
With \(\rho=a\circ d\circ\pi\) (`π ≫ d ≫ a` in Lean), \(Z\) the
centralizer of \(A\) in \(H\) and \(K=a(A(B))\), the predicate
`IsAction` holds.

**2. Central enlargement.** Let \(j:G\to H\) be a closed subgroup and
\(z:Z\to H\) a homomorphism with central image, such that the
multiplication \(Z\times G\to H\), \((u,g)\mapsto z(u)j(g)\)
(`subgroupMultiplication z j`) is flat, surjective and locally of finite
presentation. Let \(d:D\to G\), \(\pi:C\to D\) satisfy
`IsSimplyConnectedDerivedCover d π`. Then `IsAction` holds for
\(\rho=j\circ d\circ\pi\), the center of \(H\) and all of \(H(B)\).

**3. Stable form.** Let \(i:I\to G\) and \(j:G\to H\) be closed subgroups,
with \(I\) smooth and affine. Let \(z:Z\to H\) have central image, with
\(Z\) a torus and \(Z\times G\to H\) as in form 2. Let \(a:A\to H\) be a
connected reductive closed subgroup with \(z(Z)\subseteq A\) and
\(j^{-1}(A)=I\) (as subgroup functors: `(range a).comap j = range i`).
Let \(d_I:D_I\to I^\circ\), \(\pi_I:C_I\to D_I\) be the simply connected
cover of the derived subgroup of the identity component \(I^\circ\)
(`identityComponent I`). Let \(d_G:D_G\to G\), \(\pi_G:C_G\to D_G\) and
\(\ell:C_I\to C_G\) be any homomorphisms with
\(d_G\circ\pi_G\circ\ell=i\circ\iota\circ d_I\circ\pi_I\), where \(\iota\)
is the inclusion of \(I^\circ\) (`identityComponentι I`). Then
`IsAction` holds for \(\rho=j\circ d_G\circ\pi_G\circ\ell\), the
centralizer of \(A\) in \(H\) and \(K=a(A(B))\).

## Why the statement is true

The following arguments justify the statement; the file contains no proof.

*Plain form.* For connected reductive \(A\) the multiplication
\(Z(A)\times\mathcal D(A)\to A\) is fppf surjective, and the central
isogeny \(\pi:C\to D=\mathcal D(A)\) is fppf surjective. So for
\(h=a(\alpha)\) there are an fppf cover \(U\to\operatorname{Spec}B\) and
\(c\in C(U)\), \(\zeta\in Z(A)(U)\), with \(\alpha=\zeta\,d(\pi(c))\).
Then \(h\rho(c)^{-1}=a(\zeta)\) centralizes \(A\). If \(k,k'\) are two
lifts over a common refinement, \(\rho(kk'^{-1})\) centralizes \(A\).
Since \(a\) and \(d\) are monomorphisms, \(\pi(kk'^{-1})\) is central in
\(D\). For a central isogeny of semisimple groups
\(\pi^{-1}(Z(D))=Z(C)\), so \(kk'^{-1}\) is central in \(C\) and
\(kxk^{-1}=k'xk'^{-1}\). By this independence the conjugate descends to a
point \(y\in C(B)\), because fppf covers are effective epimorphisms of
schemes. The same comparison gives uniqueness of \(y\) and clause 2.

For clause 3 take lifts \(k'\) of \(h'\) and \(k\) of \(h\). Then \(kk'\)
lifts \(hh'\): \(hh'\rho(kk')^{-1}=h\rho(k)^{-1}\cdot
\rho(k)\bigl(h'\rho(k')^{-1}\bigr)\rho(k)^{-1}\). The second factor is
\(h'\rho(k')^{-1}\) itself, because it centralizes \(\rho(k)\in A\). For
clause 4 take \(U=\operatorname{Spec}B\), \(p=\mathrm{id}\) and \(k=X\).
For clause 5 put \(s=\operatorname{Spec}(\sigma\otimes\mathrm{id})\).
The action takes a point \(q\) to \(q\circ s\). Use the fppf cover
\(p'=s^{-1}\circ p\) and keep the same lift \(k\). For each of
\(q=h,x,y\) we have \((q\circ s)\circ p'=q\circ p\), so both defining
conditions still hold. The subgroup \(a(A(B))\) is Galois stable because
\(a\) is defined over \(F\), and \(H(B)\) is stable as well.

*Central enlargement.* Fppf locally on \(\operatorname{Spec}B\) every
\(h\in H(B)\) is \(z(u)j(g)\), and \(g=\zeta\,d(\pi(c))\) with \(\zeta\in
Z(G)\). Then \(h\rho(c)^{-1}=z(u)j(\zeta)\). Here \(j(\zeta)\) is central
in \(H\): it commutes with \(z(Z)\) and with \(j(G)\), so it commutes with
every point of \(H\) fppf locally, and equality of points of \(H\) is fppf
local. Two lifts differ by \(c\) with \(\rho(c)\) central in \(H\), hence
\(d(\pi(c))\) central in \(G\), and one concludes as before. The
multiplicativity clause is immediate because the center commutes with
everything.

*Stable form.* Pull the fppf surjection \(Z\times G\to H\) back along
\(a\). Since \(z(Z)\subseteq A\) and \(j^{-1}(A)=I\), a point
\(z(u)j(g)\) lies in \(A\) exactly when \(g\in I\). So
\(Z\times I\to A\) is fppf surjective. The image of \(Z\times I^\circ\) is
a closed subgroup of finite index in \(A\), hence all of \(A\) since \(A\)
is connected. Then \(I^\circ=Z(I^\circ)\cdot\mathcal D(I^\circ)\), and
\(\pi_I\) is fppf surjective. So \(h\in a(A(B))\) is fppf locally
\(z(u)\,\zeta\,\rho(c)\), with \(\zeta\in Z(I^\circ)\) and \(c\in C_I\);
here the square \(d_G\circ\pi_G\circ\ell=i\circ\iota\circ d_I\circ\pi_I\)
computes \(\rho(c)\). Both \(z(u)\) and \(\zeta\) centralize
\(A=z(Z)\cdot I^\circ\). Uniqueness uses that \(j\circ i\) restricted to
\(I^\circ\) and \(d_I\) are monomorphisms, as in the plain form.

## Comparison with the uses

`AdelicPair.Factors.Defects` in
`Langlands.Stabilization.TwistedElliptic.AdelicAbelianization` uses lifted
conjugation in two ways. `Enlargement.Factorization.StableEquation` and
`Enlargement.Factorization.AmbientEquation` in `ObstructionClass` use it
in the same two ways.

* With `P.stableCover` and the centralizer of `P.a` (for an `Enlargement`,
  of `P.i`). By definition `P.stableCover` is `R.lift ≫ R.πG ≫ R.dG ≫ P.j`,
  of the shape \(j\circ d_G\circ\pi_G\circ\ell\) of form 3. The fields of
  `TorusResolution` (`coverI`, `square`, `closed`) and of `AdelicPair`
  (`closedJ`, `torus`, `central`, `flat`, `surjective`, `presentation`,
  `connected`, `closedA`, `contains`, `restrict`) are its hypotheses, and
  likewise for `Enlargement`. The elements conjugated by are the points
  `wideMap (P.s ≫ P.t) (B.s σ)` of the torus \(S\). They lie in \(A\),
  since \(S=A\cap T\) (`AdelicPair.intersection`).
* With `P.ambientCover`, which is `R.πG ≫ R.dG ≫ P.j`, and `center P.H`.
  This is form 2 with \(K=H(B)\), using `R.coverG` and the fields of
  `AdelicPair` or `Enlargement` for the central enlargement.

All four instantiations were checked to typecheck in Lean against
`LiftedConjugationStatement`.

The plain form alone does not apply directly to either use. In the stable
use the cover is that of the derived subgroup of \(I^\circ\), not of
\(A\). In the ambient use the conjugating elements are arbitrary points of
the enlarged group \(H\), and the lifts are taken modulo its center rather
than modulo the centralizer of a subgroup. Deducing the uses from the
plain form would require the identifications \(\mathcal D(H)=j(\mathcal
D(G))\) and \(\mathcal D(A)=\mathcal D(I^\circ)\). Forms 2 and 3 state the
needed cases directly.

## Sources

* J.-P. Labesse, *Stable twisted trace formula: elliptic terms*, J. Inst.
  Math. Jussieu 3 (2004), no. 4, 473–530.
  - §I.1, p. 478: \(G=Z_G\cdot G_{\rm der}\) and the surjection
    \(G_{\rm SC}\times Z_G\to G\) for (quasi-)connected \(G\).
  - §I.2, pp. 478–479: \([G_{\rm SC}\to G]\) as a crossed module, with
    the conjugation action of \(G\) on \(G_{\rm SC}\).
  - §IV.1, p. 509: the square of simply connected covers \(I_{\rm SC}\to
    G_{\rm SC}\) over \(I\to G\) (the map \(\ell\) of form 3).
  - §IV.2, pp. 513–514: the central torus \(Z_0\), the enlarged groups and
    the crossed set \(I^*_{\rm SC}(\bar{\mathbb A})\times Z_{\rm sc}(\bar
    F)\to G^*_{\rm SC}(\bar{\mathbb A})\) over \(I^*(\bar{\mathbb
    A})Z_J(\bar F)\to G^*(\bar{\mathbb A})\). The two lifted conjugations
    stated here are the ones used there.
* J.-P. Labesse, *Cohomologie, stabilisation et changement de base*,
  Astérisque 257 (1999).
  - §1.1, p. 12: for a crossed module \(\rho:B\to A\) inducing an
    isomorphism on inner automorphisms, the action of \(A\) on \(B\).
  - §1.6, p. 29: \(G\) and \(G_{\rm sc}\) have the same adjoint group,
    which gives the action of \(G\) on \(G_{\rm sc}\).
  - §1.4: cohomology with coefficients in geometric adeles.
* R. E. Kottwitz and D. Shelstad, *Foundations of twisted endoscopy*,
  Astérisque 255 (1999).
  - p. 11: notation \(G_{\rm sc}\to G\).
  - §1.2, p. 14: inner automorphisms are realized by elements of
    \(G^*_{\rm sc}\) (\(\theta^*=\operatorname{Int}(g_\theta)\circ
    \psi\theta\psi^{-1}\) with \(g_\theta\in G^*_{\rm sc}\)).

`LiftedConjugation` replaces the action of \(A\) on \(A_{\rm sc}\) through
the adjoint group by conjugation by fppf-local lifts. The two descriptions
agree, because the action through the adjoint group is conjugation by any
lift modulo the center.
