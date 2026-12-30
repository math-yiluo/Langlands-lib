# Torsion on the joint fixed points of the dual torus

For an endoscopic torus $T$, `jointFixed` is the subgroup of $\widehat T$ fixed by both the twist and the absolute Galois group. We need to control the restriction of these points to the covering torus when testing ellipticity of matrix data in the sense of Kottwitz–Shelstad §2.1.

Suppose $\theta^n=1$ on $X_*(T)$. Write $r:T_{\rm sc}\to T$ and $j:U_{\rm sc}\to T_{\rm sc}$ for the covering map into $T$ and the inclusion of the fixed torus. `jointFixed_pow` proves that for $t$ in the joint fixed group and $x\in X_*(T_{\rm sc})$,

$$t(r_* x)^{n\,\operatorname{Nat.card}(X_*(U_{\rm sc})_\Gamma)}=1.$$

Indeed, the twist sum of $r_*x$ lifts through $r_*$ by equivariance. Its image under the difference map to $V$ is zero by `twistSum_v`, so `push_fixed_iff` shows that the lift comes from $j_*$. This gives `twistSum_lift`. Evaluation at $t$ on the sum gives $t(r_*x)^n$ by twist invariance. Galois invariance makes the restriction along $r_*j_*$ factor through the coinvariants, whose cardinality kills every element when finite. `Nat.card` is zero in the infinite case, where the displayed identity is vacuous.

Over a number field, `jointFixed_exponent` gives a **positive** common exponent under the two hypotheses of ellipticity of the torus and finite order of its twist. The finiteness of the coinvariants comes from `geometricCharacter` applied to the anisotropic fixed torus. This argument only uses the cocharacters of the tori and the two actions.
