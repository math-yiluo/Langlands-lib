# Finite order from a matrix lift of the twist

For a marked torus $T$, put $Y=X_*(T_{\bar F})$. An `EndoscopicTorus.MatrixTwist`
consists of a faithful embedding $j$ of $\widehat T=\operatorname{Hom}(Y,\mathbf C^\times)$
with a diagonal weight presentation and a matrix $A$ satisfying

$$
A j(z) A^{-1}= j(z\circ t_*).
$$

Here $t_*$ is `T.twistX` on $Y$. The convention is the one giving the adjoint
map on characters of the dual centre in `CentreTwist`. The matrix may include
an inner factor so that the marked torus is preserved.

The finite order hypothesis on the pinned twist occurs in Mœglin–Waldspurger,
vol. 1, I.1.5, p. 8. For the split lattice used in the coefficient of vol. 2,
VI.6.2, p. 706, the required semisimplicity follows from the displayed matrix
condition alone. This does not assert existence of a matrix lift for every
abstract torus automorphism.

In a diagonal basis let the weights be $w_i$. The $i$th row of the conjugated
matrix $A$ contains a nonzero entry, say in column $k$. At that entry the
intertwining equation gives $z(w_k)=z(t_*w_i)$ for every $z$. Characters
separate elements, as seen by composing a separating rational circle character
with the exponential embedding into $\mathbf C^\times$. Thus `weight` shows
that $t_*$ preserves the finite set of weights. By faithfulness these weights
span $Y$ over the integers (`GaloisTransfer.span_eq_top`). Two distinct powers
agree on the full list of weights by finiteness, and hence on $Y$. Cancelling
gives `twist_finite`.

`centre_finite` and `split_finite` descend the resulting power identity through
the two surjections of `CentreTwist`. Finally write $d=u-1$ on the torsion-free
split lattice for $u=$ `T.splitPull`. If $d^2x=0$, induction gives
$u^k x=x+kdx$. A positive power is the identity, so torsion-freeness gives
$dx=0$. This proves `split_semisimple`, the condition used by
`Coefficient.GlobalData`.
