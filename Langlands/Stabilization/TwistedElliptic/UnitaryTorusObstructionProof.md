# The determinant contradiction

`unitaryTorusObstruction` proves `UnitaryTorusObstructionStatement`. Write
$X=YHY^*$, $B=YKY^t$ and $C=W^t K W$, where $W$ is inverse to $Y$ and
$*$ means conjugate transpose. Since $K$ is skew, so are $B$ and $C$.
Using $DY=YN$ and $NK=KN^t$ gives $DB=BD$. The two off-diagonal blocks
of $B$ therefore equal their negatives and vanish (`blocks`).

Suppose $X=\operatorname{diag}(bV,T)$ as in the statement. Hermitian
symmetry of $X$ implies that $bV$ is Hermitian. Taking the conjugate
transpose of $(bV)(bV)^t=b^2 I_4$ and using $V^tV=I_4$ gives
$\overline{b^2}=b^2$. Thus the upper determinant is $-\lvert b^2\rvert^2$
by the determinant condition on $V$ (`upper`).

The two identities in `identities` follow by multiplying out and using
$K^2=-I$ and $H^t K H=K^*$.
$$
 CB=-I,\qquad X^t C X=B^*.
$$
Extract their lower right blocks (`compare`). With $C_2,B_2$ the
corresponding blocks of $C,B$, this gives $C_2 B_2=-I_2$ and
$T^t C_2 T=B_2^*$. The entry calculation `plane` gives
$T^t C_2 T=\det(T) C_2$ for a skew matrix $C_2$ of size two. Multiply
on the right by $B_2$ and take the second diagonal entry. The result is
$\det(T)=-\lvert (B_2)_{12}\rvert^2$ (`lower`, with mathematical indices
starting at one).

The product of the two block determinants is nonnegative, whereas
$\det X=-\lvert\det Y\rvert^2$ is strictly negative since $Y W=I$.
The final contradiction uses real squared norms after comparing their
images in the complex numbers.
