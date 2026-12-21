# Extension of the proper Levi transfer from the rational base point: proof

The theorem `transferExtension` proves
[`TransferExtensionStatement`](TransferExtensionStatement.md). This is the
Hilbert-space step in the construction of the operator $\gamma_\omega$ of
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.5.1, pp. 1204–1205
(`moeglin-waldspurger-2016-twisted-stabilization-2`). The group $G$ is
arbitrary. The proof uses no measure and no adelic structure. It uses only
`Realization`, `RealizesTransfer`, `eq_of_eval_eq` from the module `Operator`
and the pointwise operator `transfer` from the module `Pointwise`.

Notation: $u=d\theta$ is the rational base point, $\Gamma'=\operatorname{Ad}(u)\Gamma$
is the target invariance group, $\gamma_{\omega,a}$ is `transfer θ ω Γ hω d a`
(the operator at $\gamma=a\theta$), and $V_P$, $V_Q$ are the spaces of forms
`RP.forms`, `RQ.forms`.

## 1. The correspondence of forms

`baseEval` is the linear map $x\mapsto\gamma_{\omega,d}(\mathrm{ev}_P\,x)$ on
$V_P$. By `baseEval_injective` it is injective: if
$\gamma_{\omega,d}(\mathrm{ev}_P\,x)=0=\mathrm{ev}_Q(0)$, the norm hypothesis
applied to $x$ and $y=0$ gives $\|x\|=0$.

The range hypothesis states that the ranges of `baseEval` and of
$\mathrm{ev}_Q$ are equal as sets, so they are equal as submodules. Both maps
are injective. `formsTransfer` composes three linear equivalences:
`LinearEquiv.ofInjective` from $V_P$ onto the range of `baseEval`, the
identification `LinearEquiv.ofEq` of the two equal ranges, and the inverse
of `LinearEquiv.ofInjective` for $\mathrm{ev}_Q$. The result is a linear
equivalence $f:V_P\simeq V_Q$. By `eval_formsTransfer` it satisfies
$$\mathrm{ev}_Q(f x)=\gamma_{\omega,d}(\mathrm{ev}_P\,x)\qquad(x\in V_P).$$
The norm hypothesis then gives $\|f x\|=\|x\|$.

## 2. Extension to a unitary operator at the base point

$V_P$ is dense in $H_P$ and $V_Q$ is dense in $H_Q$ (`Realization.dense`), and
both Hilbert spaces are complete. Mathlib's `LinearEquiv.extendOfIsometry`,
applied to $f$ along the inclusions $V_P\to H_P$ and $V_Q\to H_Q$, extends $f$
to a linear isometric equivalence $T_0:H_P\simeq H_Q$. By
`LinearEquiv.extendOfIsometry_eq`, $T_0 x=f x$ for $x\in V_P$. The inverse of
$T_0$ extends $f^{-1}$, so surjectivity comes from the density of $V_Q$.

## 3. The operators at every point $a\theta$

Because $\rho_Q$ preserves norms, `translationIsometry` makes each $\rho_Q(g)$
a linear isometric automorphism of $H_Q$ with inverse $\rho_Q(g^{-1})$. Put
$$T(a)=\rho_Q(a d^{-1})\circ T_0 .$$
Then $T(d)=\rho_Q(1)\circ T_0=T_0$, which gives the translation identity
$T(a)x=\rho_Q(ad^{-1})\,T(d)x$ on all of $H_P$.

`rightAction_transfer_self` is the pointwise identity
$$R(ad^{-1})\,\gamma_{\omega,d}\,\varphi=\gamma_{\omega,a}\,\varphi ,$$
which holds because
$\theta^{-1}(d^{-1}(g a d^{-1})d)=\theta^{-1}(d^{-1} g a)$, that is,
$u^{-1}(gad^{-1})u=u^{-1}g\gamma$.

For $x\in V_P$, the vector $T(a)x=\rho_Q(ad^{-1})(f x)$ lies in $V_Q$ by
`Realization.invariant`. By `Realization.equivariant`, `eval_formsTransfer` and
the identity above,
$$\mathrm{ev}_Q(T(a)x)=R(ad^{-1})\,\mathrm{ev}_Q(f x)
=R(ad^{-1})\,\gamma_{\omega,d}(\mathrm{ev}_P\,x)=\gamma_{\omega,a}(\mathrm{ev}_P\,x).$$
Hence `RealizesTransfer θ ω Γ hω d a RP RQ (T a)` holds for every $a$.

## 4. Uniqueness

Let $S$ satisfy `RealizesTransfer` at $a$. On every form, the evaluations of
$S x$ and of $T(a)x$ are both $\gamma_{\omega,a}(\mathrm{ev}_P\,x)$. So
`eq_of_eval_eq` gives $S=T(a)$: the two operators agree on the dense subspace
$V_P$ by injectivity of $\mathrm{ev}_Q$, and they are continuous.
