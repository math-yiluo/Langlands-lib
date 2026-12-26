# The inputs of the torus resolution of the stable centralizer

`TorusResolutionStatement` (module
`Langlands.Stabilization.TwistedElliptic.TorusResolution`) asserts, over a
field \(F\) of characteristic zero and for a rational quasi-semisimple point
\(p\theta\) of a twisted space under a connected reductive group \(G\), two
things: every `TorusResolution` of the stable centralizer inclusion
\(I\to G\) is exact on geometric points, and some resolution exists whose
maximal torus \(T\) is stable under \(\operatorname{Ad}(p)\circ\theta\).
This module isolates the group-theoretic facts that the existence half uses
and states, as `TorusResolutionReductionStatement`, that they imply
`TorusResolutionStatement`. It states these facts and the implication and
proves none of them.

## The construction being followed

Labesse, *Stable twisted trace formula: elliptic terms* (2004), IV.1,
pp. 509–510, starts from a maximal torus \(S_{\rm sc}\) of the simply
connected cover \(I_{\rm sc}\) of the derived group of \(I^\circ\). On p. 509:
"Let \(S\) be the centralizer of the image of \(S_{\rm sc}\) in \(I\) and let
\(T\) be the centralizer of \(S\) in \(G\). The torus \(T\) is a
\(\delta\)-stable maximal torus." The maximal torus \(T_{\rm sc}\) of
\(G_{\rm sc}\) is the inverse image of \(T\), and Lemma IV.1.1, p. 510, uses
the torus \(V=T/S\). Each field of the structure `TorusResolution` is one
piece of this construction; the five statements below supply the pieces that
are not formal.

## The five inputs

All groups are group schemes over \(\operatorname{Spec}F\) or \(\operatorname{Spec}k\).

1. `StableIdentityReductiveStatement`. In characteristic zero, for
   quasi-semisimple \(p\theta\), the identity component of `stable hG θ p` is
   connected reductive. This is what makes the simply connected cover of the
   derived group of \(I^\circ\) and its maximal tori available. It is the
   reductivity of the identity component of the fixed points of a
   quasi-semisimple automorphism, due to Steinberg (Kottwitz–Shelstad,
   *Foundations of twisted endoscopy*, 1999, Theorem 1.1.A(1), p. 13,
   applied to \(\operatorname{Int}(p)\circ\theta\)), stated here for the
   stable centralizer itself. The automorphism \(\theta\) is arbitrary, not
   assumed of finite order.

2. `StableToralCentralizerStatement`. This is the sentence of Labesse quoted
   above. For a simply connected derived cover \(d_I,\pi_I\) of \(I^\circ\)
   and a maximal torus \(s:S_{\rm sc}\to I_{\rm sc}\), let
   \(S\) = `toralCentralizer (stableι hG θ p) a`, where \(a\) is the
   composite \(S_{\rm sc}\to I_{\rm sc}\to D_I\to I^\circ\to I\). Then \(S\)
   is represented by a closed subgroup of \(G\), and some maximal torus
   \(t:T\to G\) satisfies \(S\le T\), \(T=Z_G(S)\) (as subgroup functors, via
   `SubgroupFunctor.centralizer`), and \(\operatorname{Ad}(p)\circ\theta\)
   maps \(T\) onto itself. Over an algebraic closure this is the shape of
   Kottwitz–Shelstad, Theorem 1.1.A(4): for a stable pair \((B,T)\) and
   \(T^1=T\cap G^1\), one has \(T=\operatorname{Cent}(T^1,G)\).

3. `DerivedCoverLiftStatement`. In characteristic zero, a homomorphism
   \(\varphi:H\to G\) between groups with simply connected derived covers
   \(C_H\to D_H\to H\) and \(C_G\to D_G\to G\) lifts to \(C_H\to C_G\)
   compatibly with the maps to \(G\). Mathematically, \(C_H\) is semisimple,
   hence perfect, so its image lies in the derived group of \(G\), and a
   simply connected group lifts through the multiplicative isogeny
   \(C_G\to D_G\) (Milne, *Algebraic Groups*, 2017, Proposition 18.8, used in
   the same way in Remark 19.30).

4. `DerivedCoverMaximalTorusComapStatement`. Over any field, the inverse
   image of a maximal torus \(T\) of \(G\) under \(C\to D\to G\) is
   represented by a maximal torus of \(C\). The Library's
   `Langlands.GroupScheme.DerivedCoverMaximalTorusPreimageStatement` says that
   the scheme-theoretic inverse image `subgroupIntersection (π ≫ d) i` is a
   torus; the present statement asks in addition for a maximal torus of
   \(C\), as a commutative group scheme with a closed embedding, whose image
   is the subgroup functor `(SubgroupFunctor.range t).comap (π ≫ d)`. That is
   the form of the field `preimage` of `TorusResolution`.

5. `TorusClosedQuotientStatement`. Over any field, the fppf quotient of a
   torus by a closed subgroup exists and is a torus (Milne 2017, §12.e: a
   quotient of a torus is a torus). It is stated with
   `RelativeRoot.IsFppfQuotient`, the form of the field `quotient` of
   `TorusResolution`.

## How they assemble

`TorusResolutionReductionStatement` is the implication from the five inputs
to `TorusResolutionStatement`. The intended argument, with the geometric
exactness half proved separately for every resolution, is:

- choose simply connected derived covers of \(G\) and of \(I^\circ\)
  (the latter by input 1), lift \(I^\circ\to G\) to the covers (input 3), and
  choose a maximal torus \(S_{\rm sc}\) of \(I_{\rm sc}\);
- input 2 gives \(S\) closed and the \(\operatorname{Ad}(p)\theta\)-stable
  maximal torus \(T=Z_G(S)\supseteq S\);
- input 4 gives \(T_{\rm sc}\); the image of \(S_{\rm sc}\) in \(G\) lies in
  \(S\subseteq T\), which yields \(f:S_{\rm sc}\to T_{\rm sc}\), and the image
  of \(T_{\rm sc}\) lies in \(T\), which yields \(r:T_{\rm sc}\to T\);
- the inverse image of \(S\) in \(T\) is closed, and input 5 gives
  \(v:T\to V\) with kernel that inverse image; the composite
  \(S_{\rm sc}\to T_{\rm sc}\to T\to V\) is trivial because the image of
  \(S_{\rm sc}\) lies in \(S\).
