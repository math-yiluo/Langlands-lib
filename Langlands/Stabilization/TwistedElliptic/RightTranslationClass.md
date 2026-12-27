# Right translation and the ambient class

This is a calculation with `AdelicPair.Factors.Defects`, `TorusResolution.HasAb`
and `TorusResolution.HasAmbientAb` from `AdelicAbelianization`. It uses the
lifted conjugation action of `ChangeRepresentative` and the uniqueness of
ambient classes in `AmbientAbelianization`. It assumes
`LiftedConjugationStatement` and the indicated fixed point property of the
action on the simply connected torus. All point equations below are over the
geometric adeles.

## Translation of a presentation

Fix an enlargement $P$. Write $\pi$ for its ambient cover map, $[t]$ for
`torusAction` on the cover by a point of the enlarged torus, and $\iota$ for
`P.incl`. Suppress the embeddings of the tori in the groups. For factors of
$x=\pi(X)t$, write $b_\sigma$ for `Factors.toral` and $(d,w)$ for the defects.
Suppose $g$ is an adelic point with ambient data $(Y,s,w')$. Its image in the
enlarged ambient group is $\pi(Y)\iota(s)$, and $Y=\sigma(Y) w'_\sigma$.
The factors `rightTranslate` of the translated point use

$$
 X_{\rm new}=X[t]Y,\qquad t_{\rm new}=t\iota(s).
$$

Projection of $[t]Y$ is conjugation of $\pi(Y)$ by $t$, giving the point
equation. The right multiplier is Galois fixed, so the discrepancy and its
two locally constant factors are unchanged. The stable defect is still $d$.

By `LiftedCocycle.toral_action` the toral discrepancy satisfies
$b_\sigma\sigma(t)=\pi(w_\sigma)t$ (`toral_twist`). Galois equivariance,
composition and the action of projected cover points by inner conjugation
give `torusAction_twist`,

$$
 [b_\sigma]\sigma([t]Y)=w_\sigma[t](\sigma Y)w_\sigma^{-1}.
$$

In the ambient defect equation multiply the old lifted conjugate on the right
by this term. The action of $t$ fixes $w'_\sigma$, so the new ambient defect
is $w_\sigma w'_\sigma$. Finally `P.v_spec` identifies the image of $\iota(s)$
in the quotient torus. Thus the new triple is the original one times the
image of $(1,w',s)$ under `fromAmbient`. This proves `CosetClass.translate`
using `presents_translate` and multiplicativity of `classOf`. Choosing the
enlargement in the witness of `HasAb` proves `hasAb_translate` when the fixed
point property holds in every enlargement.

## Multiplication of ambient classes

For two ambient presentations $(X,t,w)$ and $(Y,s,w')$, `hasAmbientAb_mul`
uses $(X[\iota(t)]Y,ts,ww')$. The point equality can be checked in a single
enlargement since its closed embedding of the ambient group is injective on
points. The first cycle equation involving $t$ gives
$\sigma(t)=r(w_\sigma)t$. After applying $\iota$ this gives the same twist
formula with $b_\sigma=1$. The action of the identity is trivial by inner
conjugation, so the two equations for $X$ and $Y$ combine into the defect
equation for the product. The resulting cycle is the componentwise product.

Assuming the cover times torus factorization on geometric adelic points of
$G$, `exists_ambientHom` chooses the unique ambient class of each adelic point
by `existsUnique_hasAmbientAb`. Uniqueness and the product calculation make
this a group homomorphism with graph `HasAmbientAb`. Continuity is a separate
condition.
