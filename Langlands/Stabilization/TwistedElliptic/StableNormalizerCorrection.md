# Lifting the action of a stable normalizer

`TorusResolution.stableNormalizerCorrection` is an auxiliary result for the construction of corrections in `InnerComparison`. Over a number field, let $R$ resolve the inclusion of a stable subgroup in a quasi-split group. Suppose $k$ belongs to that subgroup on geometric points and conjugates the chosen maximal torus $T$ into itself. Write $t$ for the inclusion of $T$, $v:T\to V$ for the quotient and $r,f$ for the maps from the ambient and stable covering tori.

Over the algebraic closure there are homomorphisms $Z:T\to S_{\rm sc}$ and $K:V\to T_{\rm sc}$ with
\[
 k t(x) k^{-1} t(x)^{-1}=t\bigl(r(f(Z(x))K(v(x)))\bigr).
\]
Also $Z(x)=1$ if $v(x)=1$ and $t(x)$ is central in the ambient group. All the pointwise conditions here concern geometric points.

## Proof

`NormalizerLift.correction` proves the formula for any resolution with an `AdelicPair` and any geometric point of the subgroup whose image normalizes the ambient torus. For a stable model, `enlargement_nonempty` supplies the pair and `InnerComparison.lift_mem` lifts $k$ to a subgroup point.

Use the central enlargement in the pair. Denote its ambient and stable tori by $T^+$ and $S^+$, with $S^+$ the kernel of $T^+\to V$. The image of $k$ still normalizes $T^+$, since each geometric point of $T^+$ is a product of an auxiliary central point and the image of a point of $T$.

`NormalizerLift.lift_commutator` uses the lifting property of a simply connected derived cover on the test scheme given by a torus over the algebraic closure. Take the commutator of the constant point and the torus inclusion. The inclusion and its conjugate factor through the ambient torus, as can be tested on geometric points since the source is reduced. The cover preimage condition then places the lifted commutator in the covering torus. Divide the lift by its value at the identity. This preserves its image and makes it a pointed morphism of tori, hence a homomorphism.

Apply this construction first in the enlarged ambient group on $T^+$ to get $U$, then in the enlarged stable group on $S^+$ to get $Z_0$. The derived covers can be used in these enlargements by the central factor property. Extend $Z_0$ to $Z^+$ on $T^+$ by a retraction onto $S^+$. Such a retraction comes from splitting the surjection of character lattices over the algebraic closure. On $S^+$ the ratio $U/f(Z^+)$ has trivial image under $r$. Its values therefore have bounded exponent. Divisibility of geometric points forces this ratio to be trivial there, and equality on geometric points gives equality of morphisms. Faithfully flat descent gives the map $K$ on $V$. Restricting $Z^+$ to $T$ now yields the formula.

Finally a central point of $T$ in the kernel of $v$ lies, after enlargement, in the auxiliary central torus by the overlap property. Take a root there of order equal to an exponent bound for the kernel of $r f$. This root belongs to $S^+$ and has trivial commutator, so its image under $Z^+$ is killed by $r f$. Raising to the chosen power proves the asserted vanishing even on the possibly disconnected central intersection.
