# Transport of the geometric stable centralizer

The subgroup \(I_q\) used in Labesse, *Stable twisted trace formula:
elliptic terms* (2004), §§II.1 and III.3, enters the error condition in
`LPair.Equivalent`. This module derives its transport laws from the
product description in `stableCentralizer` and the scheme isomorphism in
`TwistedInnerForm`. All base fields in these applications have
characteristic zero.

## The two factors

Let \(c:C\to G\) represent the full fixed subgroup of the action
\(\operatorname{Int}(p)\circ\theta\). The functors `central c` and
`neutral c` are the intersection of the centre with the image of \(c\)
and the image of \(C^\circ\to C\to G\), respectively. On the centre,
the fixed condition reduces to being fixed by \(\theta\).
`stable_product` therefore expresses membership in the stable centralizer
on an algebraically closed test field as a product \(z d\) of points of
these two functors, in that order. `stable_points_product` uses the
isomorphism of the field's own test scheme with the base to obtain the
same criterion for rational points over an algebraically closed field.

`same_neutral` uses the isomorphism of identity components induced by two
representations of a single subgroup functor. If a group isomorphism
intertwines two endomorphisms, it identifies their fixed functors. Apply
`same_neutral` after composing one inclusion with this isomorphism. The
centre also transports under the isomorphism. Hence the two factors and
their products correspond (`product_iso`, `stable_iso`).

For extension to \(\bar F\), `central_bc` and `neutral_bc` use base change
of the centre, subgroup images and the identity component. The adjoint
action base changes to the adjoint action at the extended point, by base
change of inner automorphisms. Thus the extended full fixed subgroup
represents the required fixed functor. Comparing its two factors with
those of the full group over \(\bar F\) proves `stable_bc`, which
identifies `geomStable` with the stable subgroup on rational points over
\(\bar F\) via `geomEquiv`.

## The two transports

Write \(q^y=y^{-1}q\theta^*(y)\). Conjugation by \(y\) intertwines the
adjoint actions at \(q^y\) and \(q\). Applying `stable_iso` to this inner
automorphism and converting to coefficient coordinates gives `I_conj`,
\[
 z\in I_{q^y}\quad\Longleftrightarrow\quad y z y^{-1}\in I_q.
\]

Let \(e\) be the inner-form isomorphism of groups over \(\bar F\),
\(o\) the image of the origin, and \(\phi(v)=e(v)o\). The compatibility
of the twists means
\(e\circ\theta=\operatorname{Int}(o)\circ\theta^*\circ e\) over
\(\bar F\). Consequently \(e\) intertwines the adjoint actions at
\(v\) and \(\phi(v)\) (`stable_origin`). Combining this with `stable_bc`
gives `I_phi` for a rational point \(p\) with geometric image \(\bar p\),
\[
 z\in\operatorname{geomStable}(p)\quad\Longleftrightarrow\quad
 e(z)\in I_{\phi(\bar p)}.
\]
Finally, right multiplication by \(o\) preserves injectivity of \(e\)
(`phi_injective`). Evaluating twist compatibility on points and using
naturality of the coefficient equivalence gives `phi_endpoint`,
\[
 \phi(s^{-1}\bar p\,\theta(s))=\phi(\bar p)^{e(s)}.
\]
