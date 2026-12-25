# Assembling the component forms

The theorem `componentForms` proves `ComponentFormsStatement.{u, v, i}`
from the module `Langlands.Stabilization.StandardModel.ComponentForms`.
It assumes the hypotheses of the statement: `ParameterImageStatement`,
`ComponentSignsStatement`, `FinitePlaceProductStatement` and
`AdjointSignStatement`. Each conclusion is a separate lemma.

## The finite abelian property

`ParameterImage.Determinants.finiteAbelian` derives `ψ.FiniteAbelian`
from a determinant presentation `d : Determinants B ψ`. The first
assertion of `ComponentSignsStatement` gives a group isomorphism $e$ from
`ψ.Components` to the multiplicative version of the finite additive
sign quotient `(signPresentation B).S`. Its injectivity transfers
finiteness (`Finite.of_injective`). For commutativity, $e(xy) = e(x)e(y)
= e(y)e(x) = e(yx)$, and injectivity of $e$ gives $xy = yx$.

## The identities for component data

Fix `X : ComponentForms ψ D σ p`. The global forms `X.op hs x` and
`X.endo hs x` are chosen from the unique existence in the second
assertion of `FinitePlaceProductStatement`.

* `ComponentForms.factorizes`: the defining property of these choices
  gives the two product evaluations.
* `ComponentForms.mem_ell`: the elliptic finset of `X.terms hs ha` is
  the `Set.toFinset` of `ψ.ellipticSet X.barred`, so membership in one
  is membership in the other (`Set.mem_toFinset`).
* `ComponentForms.sign_proj`: the sign of `X.terms hs ha` is the
  character chosen from the first assertion of `AdjointSignStatement`,
  and its defining property is the identity with `X.roots.value g`.
* `ComponentForms.generic`: for a generic parameter the fourth assertion
  of `ParameterImageStatement` gives $s_\psi = 1$. The third assertion
  of `AdjointSignStatement` gives `X.roots.value g = 1` for all $g$, so
  the trivial character satisfies the defining property of the sign.
  By uniqueness the sign is trivial.
* `ComponentForms.intertwining`: if `X.opHere x = X.endoHere (ψ.s * x)`
  and `X.opAway x = X.endoAway (ψ.s * x)`, then `X.endo hs (ψ.s * x)`
  satisfies the product formula that characterizes `X.op hs x`. The
  uniqueness in `FinitePlaceProductStatement` gives
  `X.op hs x = X.endo hs (ψ.s * x)`.
