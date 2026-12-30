# From the two real structures to a pinned twisted inner form

`of_forms` uses the matrix actions on two given real groups. Write $P$ for
$\operatorname{diag}(1,1,1,-1)$ and $J$ for the signed antidiagonal matrix
with entries $1,-1,1,-1$ in row order. In common geometric coordinates,
let $X$ and $Y$ denote the two images of $t$ under conjugation of the
coefficient field and set $A=\overline{\rho(t)}^t$. By hypothesis

$$
X P A=P,\qquad Y J A=J.
$$

The chosen matrix $R=aP J^{-1}$ has determinant $-a^4=1$ and satisfies
$RJ=aP$. Using $JA=Y^{-1}J$ gives

$$
X R Y^{-1} J = X R J A = a X P A = R J.
$$

Canceling $J$ gives $X=R Y R^{-1}$. The determinant and image hypotheses
supply a lift of $R$, and injectivity gives the group descent law for this
lift at the nonidentity Galois element. At the identity the cochain is one.

`exists_pinnedTwist` gives a rational pinned twist on the quasi-split group,
a compatible pinning over the algebraic closure and the geometric origin.
The construction of `InnerFormCochain.nonempty_twistedInnerForm_of_pinned`
then supplies the central cochain, its defect, and twisted space descent
as in Labesse (2004), III.2. Here `pinned` retains the equality of the
pulled-back group cochain with the original input. Thus the prescribed
matrix is available in the resulting `TwistedInnerForm` without identifying
the origin with the lift of $R$.
