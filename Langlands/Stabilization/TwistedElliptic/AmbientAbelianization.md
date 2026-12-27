# Existence and uniqueness of the ambient abelianization class

Module `Langlands.Stabilization.TwistedElliptic.AmbientAbelianization`.

Write \(B=\bar F\otimes_F\mathbb A_F\) for the coefficient ring of the geometric adelic points
`WidePoints`, and fix a torus resolution `R : TorusResolution i`. The relation
`TorusResolution.HasAmbientAb g z` (module `Langlands.Stabilization.TwistedElliptic.AdelicAbelianization`)
says that the adelic point \(g\in G(\mathbb A_F)\) has a decomposition
\[
g=\pi(X)\,t,\qquad X\in C_G(B),\ t\in T(B),\qquad X={}^\sigma X\,w_\sigma\ (\sigma\in\Gamma_F),
\]
with \(w_\sigma\in T_{\rm sc}(B)\), where \(\pi=d_G\circ\pi_G : C_G\to G\) is the simply connected
cover of the derived subgroup followed by its inclusion into \(G\), and that \(z\) is the class of the cycle \((1,w,t)\) in \(H^0\) of the ambient complex
\([1\to T_{\rm sc}\to T]\) (`R.AmbientH0`). This module proves that \(z\) depends only on \(g\),
and that every decomposition \(g=\pi(X)t\) as above, without the condition on \(w\), produces such
a class. The decomposition \(G(B)=\pi(C_G(B))\,T(B)\) itself is not proved here: the module's last
result takes it as a hypothesis.

For \(f:G\to H\) and \(g:H\to K\), `wideMap_comp` from `CriterionTransporter` gives
\((g\circ f)_* = g_*\circ f_*\) on geometric adelic points.
The theorem `InnerAbCore.wideMap_injective` in
[`SpecialBracketReductionProof`](SpecialBracketReductionProof.md) gives injectivity on these
points for morphisms of group schemes whose underlying scheme map is a monomorphism.

## Results

- `TorusResolution.exists_tsc_of_toral`: if \(X\in C_G(B)\) and \(\pi(X)=t(s)\) for some
  \(s\in T(B)\), then \(X=t_{\rm sc}(v)\) for some \(v\in T_{\rm sc}(B)\).
- `TorusResolution.hasAmbientAb_unique`: `R.HasAmbientAb g z` and `R.HasAmbientAb g z'` imply
  \(z=z'\).
- `TorusResolution.isLocallyConstant_action_cover`: for \(X\in C_G(B)\) the orbit map
  \(\sigma\mapsto{}^\sigma X\) on \(\Gamma_F\) is locally constant.
- `TorusResolution.exists_hasAmbientAb_of_eq`: if `extend G g` equals \(\pi(X)\,t(s)\) with
  \(X\in C_G(B)\), \(s\in T(B)\), then `R.HasAmbientAb g z` for some \(z\).
- `TorusResolution.existsUnique_hasAmbientAb`: if every point of \(G(B)\) is a product
  \(\pi(X)\,t(s)\), then every \(g\in G(\mathbb A_F)\) has exactly one ambient abelianization
  class.

## Proofs

`wideMap_comp` is associativity of composition of morphisms of schemes, and `InnerAbCore.wideMap_injective`
is cancellation of the monomorphism after `wideMap_apply` unfolds the point map.

`exists_tsc_of_toral` evaluates the field `TorusResolution.preimage`, the equality of subgroup
functors \(\operatorname{range} t_{\rm sc}=\pi^{-1}(\operatorname{range} t)\), at the \(B\)-point
\(X\). The hypothesis says that \(X\) lies in the right-hand side, so it lies in the range of
\(t_{\rm sc}\).

For `hasAmbientAb_unique`, take the decompositions \((X,t,w)\) for \(z\) and \((X',t',w')\) for
\(z'\). From \(\pi(X)t=\pi(X')t'\) one gets \(\pi(X'^{-1}X)=t(t't^{-1})\), using that \(T\) is
commutative. By `exists_tsc_of_toral` there is \(v\in T_{\rm sc}(B)\) with
\(X=X'\,t_{\rm sc}(v)\). The maps \(t_{\rm sc}\) and \(t\) are monomorphisms because they are
maximal tori (`IsMaximalTorus`, through `mono_overHom`), so `InnerAbCore.wideMap_injective` applies to them.

1. Degree \(0\): applying \(t\) and the field `r_spec` (\(t\circ r=\pi\circ t_{\rm sc}\)) gives
   \(t(r(v))=\pi(t_{\rm sc}(v))=t(t't^{-1})\), hence \(r(v)=t^{-1}t'\).
2. Degree \(-1\): substituting \(X=X'\,t_{\rm sc}(v)\) and \(X'={}^\sigma X'\,t_{\rm sc}(w'_\sigma)\)
   into \(X={}^\sigma X\,t_{\rm sc}(w_\sigma)\), using that \(t_{\rm sc}\) is Galois equivariant
   (`wideMap_action`), and cancelling \({}^\sigma X'\) gives
   \(t_{\rm sc}(w'_\sigma v)=t_{\rm sc}({}^\sigma v\,w_\sigma)\). Injectivity of \(t_{\rm sc}\)
   and commutativity of \(T_{\rm sc}\) give \(w'_\sigma=w_\sigma\cdot{}^\sigma v\,v^{-1}\).

These two equalities say that \((1,w,t)^{-1}(1,w',t')\) is the boundary of the cochain
\((1,v)\) of the ambient complex; the degree \(-2\) component is the trivial group `PUnit`.
So the two cycles have the same class in the quotient `R.AmbientH0`, by `QuotientGroup.eq`.

`isLocallyConstant_action_cover` applies `AdelicCoefficient.exists_open_fix`, which gives an open
subgroup of \(\Gamma_F\) fixing \(X\), and `AdelicCoefficient.isLocallyConstant_orbit`. The scheme
\(C_G\) is affine and smooth over \(F\) because it is semisimple (`IsSimplyConnectedCover`, through
`IsSemisimple.isConnectedReductive`).

For `exists_hasAmbientAb_of_eq`, the point `extend G g` is Galois invariant (`action_extend`).
Applying \(\sigma\) to \(g=\pi(X)t\) gives \(\pi({}^\sigma X)\,{}^\sigma t=\pi(X)\,t\), hence
\(\pi(({}^\sigma X)^{-1}X)=t({}^\sigma t\,t^{-1})\). By `exists_tsc_of_toral` there is
\(w_\sigma\in T_{\rm sc}(B)\) with \(t_{\rm sc}(w_\sigma)=({}^\sigma X)^{-1}X\), that is,
\(X={}^\sigma X\,t_{\rm sc}(w_\sigma)\). The triple \((1,w,t)\) is a cycle of the ambient complex:

1. \(w\) is locally constant: by injectivity of \(t_{\rm sc}\),
   \(w_\sigma=t_{\rm sc}^{-1}(({}^\sigma X)^{-1}X)\) is a function of \({}^\sigma X\), which is
   locally constant in \(\sigma\) by `isLocallyConstant_action_cover`.
2. The degree \(-2\) conditions hold in the trivial group `PUnit`.
3. \({}^\sigma w_\tau\,w_\sigma=w_{\sigma\tau}\): both sides map under \(t_{\rm sc}\) to
   \(({}^{\sigma\tau}X)^{-1}X\), using that \(t_{\rm sc}\) is Galois equivariant and that the
   action is multiplicative in \(\sigma\).
4. \({}^\sigma t=r(w_\sigma)\,t\): applying \(t\) and `r_spec` gives
   \(t(r(w_\sigma))=\pi(t_{\rm sc}(w_\sigma))=t({}^\sigma t\,t^{-1})\), and \(t\) is injective.

Its class is the required \(z\). `existsUnique_hasAmbientAb` combines this with
`hasAmbientAb_unique`.
