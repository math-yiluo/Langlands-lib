# Evaluation at all conjugate local projections

For a place $p$ with a fixed embedding $i_p$ of the algebraic closure, `place p g` sends $x\otimes a$ to $i_p(g x)a_p$. This is the absolute version of `atPlace` in `AdelicTorusScalars`. Restriction to a finite Galois level recovers that map. Any two scalar tensors lie in a common finite level, so the finite-level separation lemma proves that these maps separate all geometric adelic scalars.

`ev` evaluates points by the same scalar homomorphisms. A global Galois action on the input multiplies the index on the right. Local Galois action on the output multiplies it on the left through the decomposition homomorphism. Evaluation is natural in the group scheme and locally constant in the index for affine groups locally of finite type, by finite-level descent of the point. Affine coordinates transfer separation to group points.

Evaluation at an infinite place factors through `atInfinity`. Conversely equality at every conjugate projection over every infinite place implies equality after every `atInfinity` for affine groups. Multiply scalar coordinates by the tensor of $1$ with the adele $(1,0)$ supported at infinity. All finite projections of these products vanish, so scalar separation applies, and specialization at infinity removes the idempotent.
