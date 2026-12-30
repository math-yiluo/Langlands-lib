# Unique transported measure on the adelic stabilizer of an admissible point

This module states, as a result of its own, the measure assertion in the
second part of `SpecialTransportStatement` (module
`Langlands.Stabilization.TwistedElliptic.SpecialTransport`): the existence
and uniqueness of the transported Haar measure on the stabilizer of an
admissible point.

## Setting

`Enlargement M R` is the connected enlargement \(I_1^*\subset G_1^*\) of
Labesse, *Stable twisted trace formula*, §IV.2, with connected reductive group
`P.H` (\(G_1^*\)) and closed subgroup `P.i : P.I ⟶ P.H`
(\(I_1^*\to G_1^*\)). For a twisted inner form `D : TwistedInnerForm θ L`,
an inner model `Y : P.Inner D` (module `SpecialTransport`) is a connected
reductive group `Y.B` (\(G_1\)) over \(F\) with an isomorphism `Y.e`
(\(\psi_1\)) from `Y.B` to `P.H` over \(\overline F\), descending by the
twisting cochain of `D`.

For a point \(x\in G_1^*(\overline{\mathbb A})\) (`x : WidePoints P.H`, with
\(\overline{\mathbb A}=\overline F\otimes_F\mathbb A_F\)), `Y.stabilizer x` is
the subgroup
\[
  I_{x,1}(\mathbb A_F)=\{\,g\in G_1(\mathbb A_F) :
    x\,\psi_1(g)\,x^{-1}\in I_1^*(\overline{\mathbb A})\,\}
\]
of \(G_1(\mathbb A_F)\), the stabilizer of the adelic endpoint in Labesse
§V.3, p. 526. The hypothesis `P.Admissible D x` (module `SpecialSpace`) is the
condition \(x\,u_\sigma\,\sigma(x)^{-1}\in b_\sigma I_1\) of Labesse §V.3
making \(x\) an adelic point of the special space, and `D.IsSpecialPoint q`
(module `SpecialPrenorm`) is the special-point condition of Labesse III.4.3.

## The transport predicate

`Y.IsTransport x m` (module `SpecialTransport`) says that the measure `m` on
`Y.stabilizer x` is a left and right Haar measure and that there are

- an adelic measure `di` on \(I_1^*(\mathbb A_F)\) satisfying
  `IsConnectedTamagawa` (module `ConnectedTamagawa`: its covolume is the
  cohomological order \(\#H^1_{\rm ab}(\mathbb A_F/F,I_1^*)/\#\ker^1(F,I_1^*)\)),
- matrix representations `ρ` of `Y.B` and `τ` of `P.H` that are closed
  embeddings and become conjugate over \(\overline F\) through \(\psi_1\)
  (`Y.Matched ρ τ`),
- a finite set `s` of places and a homeomorphism `e` between the elements of
  `Y.stabilizer x` and of the image of \(I_1^*(\mathbb A_F)\) that are trivial
  at the places of `s`, satisfying `Y.OutsideMap x s e` as in
  `SpecialTransport`,
- for each place \(p\in s\), shrinking neighbourhoods `U p`, `V p` of the
  identity and a positive number `a p` comparing the local trace-form
  densities of the two representations (`RatioAt`),

such that the group of elements trivial on `s` has a compact neighbourhood of
the identity, and for every such compact neighbourhood \(C\) the ratio of the
`m`-measure of the box \(C\cdot\prod_{p\in s}U_p(r)\) to the measure, under
the push-forward of `di`, of the box \(e(C)\cdot\prod_{p\in s}V_p(r)\) tends
to \(\prod_{p\in s}a_p\) as \(r\to0^+\).

The placewise form of the outside comparison uses the same adelic
homeomorphism \(e\) at every place. For each \(v\notin s\) there is a
point \(y_v\in I_1^*(\overline F\otimes_F F_v)\) such that
\[
 (e g)_v=\operatorname{Int}(i(y_v)x_v)\bigl(\psi_{1,v}(g_v)\bigr)
\]
for every \(g\) in the domain of \(e\). Here the subscript \(v\) uses
\(\mathrm{id}_{\overline F}\otimes\mathrm{ev}_v\) on geometric adelic
coefficients. If the comparison is given in the stronger uniform form
by a single \(y\in I_1^*(\overline{\mathbb A})\), its specializations
give such \(y_v\). The placewise formula alone imposes no common finite
field of definition on these points.

## Statement

`InnerTransportStatement` asserts that for every number field \(F\), every
connected reductive group scheme \(G\) over \(F\) with automorphism \(\theta\),
every twisted inner form `D` of a quasi-split chart `L`, every special point
`q` (`D.IsSpecialPoint q`), every stable model `M` with torus resolution `R`,
every connected enlargement `P : Enlargement M R`, every inner model
`Y : P.Inner D` and every admissible point `x` (`P.Admissible D x`), there is
exactly one measure `m` on `Y.stabilizer x` with `Y.IsTransport x m`.

The binders and hypotheses are exactly those of `SpecialTransportStatement`;
the conclusion is its uniqueness-and-existence conjunct for the given `Y` and
`x`.

## Mathematical justification

This is the transport of measures of Labesse §V.3, p. 526: the stabilizer
\(I_{x,1}\) is an inner form of \(I_1^*\), and Haar measures are transported
along the inner twist. Existence uses a Tamagawa-normalized measure on
\(I_1^*(\mathbb A_F)\) (`ConnectedTamagawaStatement`, module
`ConnectedTamagawa`, which follows Labesse, *Nombres de Tamagawa des groupes
réductifs quasi-connexes*, Theorem 3.5 and Corollary 3.6)
and the comparison of local top-degree invariant forms: because the twist is
inner, the adjoint determinant is trivial and the transport of invariant top
forms does not depend on the choices. Uniqueness says that any two choices of
`di`, representations, places and neighbourhoods in the predicate determine
the same measure, which again rests on the canonicity of the inner transport
of invariant forms and on the equality of the local trace-form densities of
geometrically equivalent representations.
