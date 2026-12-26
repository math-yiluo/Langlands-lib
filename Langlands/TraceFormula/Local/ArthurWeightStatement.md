# The weight of a family of chamber heights

`Langlands.TraceFormula.Local.ArthurWeightStatement` identifies the hull volume
used by `ArthurData.weight` (module `ArthurWeighted`) with the value at zero of
Arthur's \((\tilde G,\tilde M)\)-family of heights.

## Setting

`A : ArthurHeights θ τ R a` (module `ArthurWeighted`) gives a height
\(H_S(g)\) in the relative space `relativeSpace R a` for every chamber
\(S\in\)`parabolics R a` and every \(g\in G(F)\). Here \(R\) is a root set in a
Euclidean space \(E\) and \(a=\mathfrak a_{\tilde M}\) is a Levi space. Fix
\(g\). For a finite set \(S\) of roots, \(H(S)\) is \(H_S(g)\) as a vector of
\(a\) when \(S\) is a chamber, and \(0\) otherwise; only the chambers enter
below.

- `heightFamily a H` is the function
  \(v_S(\Lambda)=e^{-i\Lambda(H(S))}\) of \(\Lambda\in a^*\). This is
  \(v_P(g;\lambda)=e^{-\lambda(H_P(g))}\) at \(\lambda=i\Lambda\).
- `IsFamily R a` (module `GMFamilies`) says that it is a
  \((\tilde G,\tilde M)\)-family: every \(v_S\) is smooth, and
  \(v_S(\Lambda)=v_{S'}(\Lambda)\) for adjacent chambers \(S,S'\) along \(v\)
  whenever \(\Lambda(v)=0\).
- `twistedWeight R a H` (module `TwistedUnitIntegral`) is the value at zero of
  the family. It is the limit at \(\Lambda\to0\) over regular parameters of
  \(c_M(\Lambda)=\sum_S v_S(\Lambda)\theta_S(\Lambda)^{-1}\).
- `arthurWeight volume (fun S => -A.height S g)` is the volume of the convex
  hull of the points \(-H_S(g)\) in `relativeSpace R a`, for its Lebesgue
  measure as a Euclidean space. This is the weight of `ArthurData.weight` at
  the Levi space \(a\) itself.

## Statement

For every \(g\in G(F)\), `heightFamily a H` is a
\((\tilde G,\tilde M)\)-family and
\[
 v^{\tilde G}_{\tilde M}(g)=\lim_{\Lambda\to0}\sum_{S}
 \frac{e^{-i\Lambda(H_S(g))}}{\theta_S(\Lambda)}
 =\operatorname{vol}\bigl(\operatorname{conv}\{-H_S(g)\}_S\bigr).
\]

## Mathematical origin

C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, chapter II, §1.2, printed pp. 185–186
(`moeglin-waldspurger-2016-twisted-stabilization-1`). They define the weight
\(v^{\tilde G}_{\tilde M}(g)\) as the value at \(\lambda=0\) of Arthur's
family \(v_{\tilde P}(g;\lambda)\), with the Euclidean measure on
\(\mathcal A^{\tilde G}_{\tilde M}\) fixed on p. 185 from an invariant
quadratic form. The identification with the hull volume is Arthur's. The
points \(-H_P(g)\) form a positive \((G,M)\)-orthogonal set, and the value at
zero of the associated family is the volume of their convex hull.

The Lean statement is an internal consequence of library results.

- The field `ArthurHeights.positive` says that
  \(H_{S'}(g)-H_S(g)\) is a nonnegative multiple of the direction \(v\) of
  the common wall of adjacent chambers. Hence \(\Lambda(H_S)=\Lambda(H_{S'})\)
  when \(\Lambda(v)=0\), which is the family condition.
- The negated heights form a positive orthogonal set
  (`GMFamily.IsPositiveOrthogonalSet`), and
  `Endoscopy.Weighted.weightHull` computes the value at zero as the volume of
  the hull projected to `relativeSpace R a`. The heights already lie in that
  space, so the projection changes nothing.

This file states the identity and does not prove it.
