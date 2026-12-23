# Adjoint lines for the split torus of SL₂

`OutsideRatios.SplitDual` computes the dual weights used for the outside
factors in Arthur, *A stable trace formula I. General expansions*, §3,
(3.7)–(3.10). This is a calculation in the matrix model of
`Langlands.Endoscopy.Data.SL2EllipticTorus`. We use its ambient group
`dualGroup` and its diagonal subgroup `torusGroup`. For the **split** Levi
we take their diagonal torus with trivial Weil action. No quadratic
extension or norm-one torus enters the construction.

In the adjoint basis $(e,h,2f)$ the class of $\operatorname{diag}(t,1)$
in $\mathrm{PGL}_2(\mathbb C)$ acts by $D(t)=\operatorname{diag}(t,1,t^{-1})$.
The group of `levi` is the product of this torus with the unramified Weil
quotient. `splitLevi` exposes the coordinates of `levi.untwisted`.
All the torus elements commute with this product and with the trivial twist.
Conversely every element of the fixed centre lies in the torus. Thus
`fixed` identifies the full fixed centre with $\mathbb C^\times$.
The two `AdjointTest`s `positive` and `negative` use the coordinate $t$
and its inverse respectively. `action_torus` reads the scalar action off
the simultaneous eigenspace definition of `adjointWeight`.

To verify the dimension in the curve definition of `matrixLie`,
`rootVector_lie` differentiates the upper unipotent subgroup entry by entry.
Its derivative $X$ has $X_{01}=-2$, $X_{12}=2$ and all other entries zero,
with indices starting at zero. Conjugation by $D(t)$ multiplies it by $t$.
For any tangent $Y$, differentiating the $(1,2)$ entry of the orthogonality
identity `dualGroup_orthogonal` gives $Y_{01}+Y_{12}=0$.
Conjugation by $D(2)$ with eigenvalue $2$ forces every other entry to vanish.
Hence $Y=(Y_{12}/2) X$ on the positive weight space, proving
`positive_space` and `positive_finrank`. Conjugation by `weyl` transports
curves and interchanges $D(t)$ and $D(t^{-1})$. Its square is the identity,
so `weylEquiv` gives `negative_finrank` as well.

This calculation concerns the dual group. It does not assert that any
particular automorphic representation has specified Satake parameters.
