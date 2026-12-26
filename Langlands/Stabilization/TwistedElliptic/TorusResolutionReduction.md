# Assembling the torus resolution from its inputs

`torusResolution_of_steps` proves `TorusResolutionReductionStatement`: the
five inputs stated in `TorusResolutionSteps` imply
`TorusResolutionStatement`. The geometric exactness half is
`TorusResolution.geometricExact`, which holds for every resolution; the proof
here builds a resolution of the stable centralizer inclusion
\(I\to G\) whose maximal torus is \(\operatorname{Ad}(p)\theta\)-stable,
following Labesse, *Stable twisted trace formula: elliptic terms* (2004),
IV.1, pp. 509–510.

## Two auxiliary lemmas

- `range_comp_le_toralCentralizer`: for a commutative group \(A\) and
  \(a:A\to I\), the image of \(A\) in \(G\) lies in
  `toralCentralizer i a`. It lies in \(I\), and it centralizes the image of
  \(A\) after every change of test scheme because \(A\) is commutative.
- `isClosedRepresentable_comap_of_le`: if a subgroup functor \(N\) of \(G\)
  is represented by a closed subgroup and is contained in a closed subgroup
  \(t:T\to G\), then its inverse image in \(T\) is represented by a closed
  subgroup of \(T\). The representing morphism \(C\to G\) factors through
  \(T\) (`SubgroupFunctor.IsRepresentedBy.liftOfLE`), the factor is a
  monomorphism, and it is a closed immersion because its composite with the
  closed immersion \(t\) is (`IsClosedImmersion.of_comp_isClosedImmersion`).

## The construction

Fix a field \(F\) of characteristic zero, a connected reductive \(G\), an
automorphism \(\theta\) and a rational point \(p\) with \(p\theta\)
quasi-semisimple.

1. `simplyConnectedDerivedCoverExistence` gives a simply connected derived
   cover \(C_G\to D_G\to G\), and, since \(I^\circ\) is connected reductive
   (`StableIdentityReductiveStatement`), a cover \(C_I\to D_I\to I^\circ\).
   `DerivedCoverLiftStatement` lifts \(I^\circ\to I\to G\) to
   \(C_I\to C_G\); this is the field `square`.
2. \(C_I\) is semisimple, hence smooth and affine over \(F\), so
   `maximalTorusExistence` gives a maximal torus \(s:S_{\rm sc}\to C_I\).
3. `StableToralCentralizerStatement` gives that
   \(S\) = `toralCentralizer` of the image of \(S_{\rm sc}\) is closed, and a
   maximal torus \(t:T\to G\) with \(S\le T\), \(T=Z_G(S)\) and
   \(\operatorname{Ad}(p)\theta(T)=T\).
4. `DerivedCoverMaximalTorusComapStatement` gives a maximal torus
   \(t_{\rm sc}:T_{\rm sc}\to C_G\) whose image is the inverse image of
   \(T\).
5. The image of \(S_{\rm sc}\) in \(G\) through \(C_G\) equals its image
   through \(I\), by the square, so it lies in \(S\) by the first lemma, hence
   in \(T\). Thus \(S_{\rm sc}\to C_G\) lands in the inverse image of \(T\),
   which is \(T_{\rm sc}\), and factors as \(f:S_{\rm sc}\to T_{\rm sc}\).
   Likewise \(T_{\rm sc}\to G\) lands in \(T\) and factors as
   \(r:T_{\rm sc}\to T\).
6. By the second lemma the inverse image of \(S\) in \(T\) is closed, and
   `TorusClosedQuotientStatement` gives a torus \(V\) with an fppf quotient
   \(v:T\to V\) whose kernel is that inverse image.
7. The composite \(S_{\rm sc}\to T_{\rm sc}\to T\to V\) is trivial: a point
   of \(S_{\rm sc}\) maps under \(r\circ f\) and \(t\) to its image in \(G\),
   which lies in \(S\), so its image in \(T\) lies in the kernel of \(v\).
   This is the field `complex`.

These data form a `TorusResolution` of the stable centralizer inclusion, and
the stability of \(T\) under \(\operatorname{Ad}(p)\theta\) is the remaining
clause of `TorusResolutionStatement`.
