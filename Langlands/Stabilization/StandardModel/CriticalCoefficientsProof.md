# Evaluation of the twisted coefficients

The theorem `criticalCoefficients` proves
`CriticalCoefficientsStatement.{u, v}` from the module
`Langlands.Stabilization.StandardModel.CriticalCoefficients`. It assumes
the two hypotheses of the statement, `Coefficient.KerOneStatement` and
`Global.KappaOrdersStatement.{u}`, and a global datum `A : GlobalData F D`
with `SimpleTwist A`. The Weyl evaluations come from the module
`Langlands.Stabilization.StandardModel.WeylWeightsProof`.

## The factors of the coefficient

`Coefficient.arthurCoefficient A` is the product of the inverses of
`componentOrder (kappaG L)` and `barredCentreOrder D`, the ratio `k A`,
and the inverse of $|O|$ for the outer group $O$ = `D.Out`, which is
finite by `SimpleTwist.outer`. Three private lemmas evaluate the first
three factors.

* `twistedKappa` splits `ClassicalGLTwist L` into its split and quadratic
  alternatives. To these it applies the first and the second assertion of
  `Global.KappaOrdersStatement` respectively, with the same coordinate
  data. The second component of either conclusion is
  `componentOrder (kappaG L) = 2`.
* `cyclicRatio` applies `KerOneStatement` to the Galois representations
  `A.G.ρ` and `A.H.ρ` of the two centre models. Their images are cyclic
  by `SimpleTwist.cyclicG` and `SimpleTwist.cyclicH`, so both localization
  kernels are subsingletons. Being nonempty, they have exactly one
  element. Thus both values of `kernelOrder` are one and `k A = 1/1 = 1`.
* `barredCentreOrder D` is the relative index of the ambient fixed centre
  in the endoscopic one. `Subgroup.relIndex_eq_one` and the containment
  `SimpleTwist.centre` make it one.

Substitution gives `arthurCoefficient A = 1/(2|O|)`, which completes the
first conjunct.

## Orbit cancellation

`orbitCancellation` proves, for a finite group $O$, a subgroup $H$ and
any type $S$,

$$
\frac{1}{2|O|}\cdot\texttt{classicalConstant}\ H\ S=\frac{1}{2|H||S|}.
$$

It writes $|O|=|H|\,[O:H]$ (`Subgroup.card_mul_index`) and cancels the
index from `classicalConstant`, which is nonzero because $O$ is finite
(`Subgroup.index_ne_zero_of_finite`). Only the index is cancelled, so no
condition on $S$ is needed. With the first conjunct this is the second
conjunct.

## Positivity

Let $S$ be finite and nonempty and let $x$ be the all-negative sign
vector in dimension $q$. Then `torusWeight_eq` gives
`torusWeight x = 1/2^q`. The orders of $H$, finite as a subgroup of $O$,
and of $S$ are positive (`Nat.card_pos`). Hence `positivity` shows that
$\frac{1}{2|H||S|}\cdot\frac{1}{2^q}>0$.

## The doubled specializations

For the trivial subgroup $H=\bot$ the order of $H$ is one.

* For `Case1 1 1`, `MokComponents.card_case1` gives $|S|=2^{1-0}=2$, since
  `tIndex 1 1 = 0`. `torusWeight_eq` gives $1/2$ for the single sign $-1$.
  The product is $\tfrac14\cdot\tfrac12=\tfrac18$.
* For `Case2 1`, the private lemma `companionOrder` gives $|S|=1$: the
  index type `{i : Fin 1 // i ≠ 0}` of the orthogonal factors is empty,
  so the sign group and its quotient have one element. The first
  assertion of `weylWeights` gives the rank-one value $-1/4$ for every
  $a>0$. The product is $\tfrac12\cdot(-\tfrac14)=-\tfrac18$.

## Trivial outer group

If `D.Out` is a subsingleton, then $|O|=1$ and
`arthurCoefficient A = 1/2`. Multiplying `unitaryWeight_eq` by $1/2$
gives $\tfrac12\cdot 2^{-(q+r-t)}=2^{-(q+r-t+1)}$ (`pow_succ`) on
`ell1 q r` and zero off it.
