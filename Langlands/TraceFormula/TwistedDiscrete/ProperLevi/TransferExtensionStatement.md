# Completing the proper Levi transfer at the rational base point

`TransferExtensionStatement` isolates the extension step for the pointwise
operator of Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, X.5.1, pp. 1204–1205
(`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
It is a derived statement, valid for an arbitrary group.

At the rational base point $u=d\theta$, the function sent across is
$$g\longmapsto \omega(\operatorname{Ad}(u)^{-1}g)\,
\varphi(\operatorname{Ad}(u)^{-1}g).$$
Suppose the images of the two dense domains under evaluation correspond
exactly by this formula, and corresponding vectors have equal norms.
The evaluations are linear, injective and equivariant on invariant domains
by `Realization`. Hence the correspondence defines a linear isometry there,
with dense range. Completeness allows extension to a surjective isometry.
For $\gamma=a\theta$ use
$$u^{-1}g\gamma = \operatorname{Ad}(u)^{-1}(g a d^{-1}).$$
Thus the family is obtained by composing the base transfer with the
norm-preserving action of $a d^{-1}$ on the **target**. The conclusion
requires `RealizesTransfer` at every point, this translation identity on
the whole Hilbert space and uniqueness at each point.

For a parabolic with Levi $M$ one takes $\Gamma=M(F)U_P(\mathbb A)$.
The required target invariance group is exactly $\operatorname{Ad}(u)\Gamma$.
The statement assumes the two realizations, triviality of $\omega$ on
$\Gamma$, the target norm law and the two function-level comparisons at
$u$. It makes no assumption of a right-invariant measure on the quotient
by the split component. This module states the extension result and does
not prove the comparisons or the extension.
