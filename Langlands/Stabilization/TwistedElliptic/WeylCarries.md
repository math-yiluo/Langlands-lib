# Fixed cocharacters and torus representatives

Suppose `S.Carries S x r` holds. On torus points, conjugation by \(x\)
then intertwines the torus twists. The compatibility in `S.Geometric`
identifies these twists with the ambient action on the image of the
torus. Consequently conjugating a fixed point of the torus by \(x\)
again gives a fixed point.

For `WeylRestriction.fixed_conjugate`, the cocharacter is fixed by
the twist and has the given torus as centralizer. Its image lies in
that centralizer. Apply the preceding argument to its values on
rational points over the algebraic closure, using `geomEquiv` to pass
between points of the scalar extension and geometric points of the
original group. These values determine a morphism from the smooth,
reduced multiplicative group to the affine ambient group. Thus the
conjugated cocharacter is fixed as a morphism.

`WeylRestriction.replace_point` treats a second representative \(y\)
with \(y^{-1}x\) in the torus. Multiplying the inverse transporter
\(x^{-1}\) on the left by this torus point gives \(y^{-1}\) with the
same inverse action by `Carries.incl_mul`. Inverting again gives the
original action \(r\) with representative \(y\).
