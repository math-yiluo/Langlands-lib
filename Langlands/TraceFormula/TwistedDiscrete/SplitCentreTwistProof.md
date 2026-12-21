# The normalized central twist by cyclic averaging

`splitCentreTwist` proves `SplitCentreTwistStatement`. Write $A=A_G$ for
the positive split centre, $t$ for the restriction of $\tau$ to $A$ and
$w=\omega|_A$. The normalization is
$$
\chi|_{A^t}=1,\qquad \chi(tz)=\chi(z)w(z)\quad(z\in A).
$$
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.5.1, pp. 1203–1204, identify the fixed subgroup and single out
this character. The forward action agrees with the formula on p. 1205,
since $\chi(z^{-1}tz)=w(z)$. The construction below uses only a positive
period of $t$ on $A$. It assumes $w|_{A^t}=1$, which the equation forces.

## The cyclic identity

In logarithmic coordinates let $L$ be the action of $t$, with $L^n=1$
for $n>0$. Put
$$
S=\sum_{j=0}^{n-1}jL^j,\qquad Q=\sum_{j=0}^{n-1}L^j.
$$
`weighted_geometric` proves $SL+QL=S+nL^n$ by induction, before imposing
periodicity. In `cyclic_averages` the two geometric sum identities give
$QL=LQ=Q$. Also $S$ commutes with $L$ term by term. Thus $B=S/n$ and
$P=Q/n$ satisfy
$$
LB=BL,\qquad LP=P,\qquad BL+P=B+1.
$$

## The character on the centre

`central_character` works with a topological group isomorphism to the
additive group of a real topological vector space. Let $k$ denote the
inverse of this logarithm. The map $L=k^{-1}tk$ is continuous and
additive, hence real linear. Iteration gives $k(L^j x)=t^j(k(x))$, so
the period of $t$ gives the required identity $L^n=1$.

Define $\chi(k(x))=w(k(Bx))$. This is a continuous character by composition.
If $Lx=x$, then $LBx=BLx=Bx$, so $\chi(k(x))=1$. Also $k(Px)$ is fixed.
Applying $w$ to
$$
k(BLx)k(Px)=k(Bx)k(x)
$$
gives the transformation law. For any second solution $\psi$, apply
$\psi$ to the same identity. Using $BL=LB$ and the transformation law
at $k(Bx)$ gives
$$
\psi(k(Bx))w(k(Bx))=\psi(k(Bx))\psi(k(x)).
$$
Cancellation gives $\psi(k(x))=\chi(k(x))$ for every $x$, without any
continuity assumption on $\psi$.

## The adelic extension

For the adelic group, `positiveCentreLogEquiv` gives the isomorphism
$H_G|_A$ and `splitCentreTwist` verifies the period after restricting
$\tau$ to $A$. Set
$$
z(g)=(H_G|_A)^{-1}(H_G(g)),\qquad \xi(g)=\chi(z(g)).
$$
The map $z$ is continuous and fixes $A$ pointwise. Its value on the
norm-one subgroup is the identity by `characterLogHom_ker`. These facts
give `splitCentreExtension_continuous`, `splitCentreExtension_apply` and
`splitCentreExtension_normOne`. In particular the two central identities
hold for $\xi$ on $A$.

`splitCentreExtension_heightTwist` applies `exists_realParameter_of_unitary`
to the complex-valued function underlying $\xi$, obtaining its description
on $A$ by an imaginary parameter $i\nu$. Evaluate this description at
$z(g)$. Since $H_G(z(g))=H_G(g)$, the identity
`complexParameterPairing_imaginaryParameter_eq_mul_I` gives
$$
\xi(g)=\exp\bigl(i\,p(H_G(g))\bigr),\qquad
p=\texttt{realParameterPairing}\ F\ G\ \nu.
$$
This is `heightTwist F G p`. Finally every adelic solution in the statement
has restriction $\chi$ by central uniqueness. Its projection formula then
determines its value at every $g$.
