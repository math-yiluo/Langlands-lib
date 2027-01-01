# The adjoint action in tensor coordinates

`formAdjoint` proves [FormAdjointStatement](FormAdjoint.md). Let $J$ be
an invertible complex matrix with $J^t=-\eta J$ and $\eta^2=1$. Suppose
$G$ consists of isometries of $J$ and contains every isometry of determinant
one. The map $Z\mapsto ZJ$ identifies the transpose eigenspace of eigenvalue
$\eta$ with the tangent matrices of $G$ at the identity.

## From curves to the infinitesimal equation and back

A witness to `CurveTangent G X` is a curve $a\colon\mathbb C\to G$ with
$a(0)=I$ and entrywise derivative $X$ at zero. In `deriv_mul`, the scalar
product rule applied to each summand in a matrix product gives its
entrywise derivative. Applying this twice to $a(t)^tJa(t)=J$ gives

$$X^tJ+JX=0$$

by uniqueness of the derivative of each constant entry (`equation`).

Conversely, suppose $X$ satisfies this equation and set $E(t)=\exp(tX)$.
Then $(tX)^t=J(-tX)J^{-1}$. The matrix exponential respects transpose
and conjugation, so `exp_preserves` gives

$$E(t)^tJE(t)=JE(-t)E(t)=J.$$

To see why $E(t)$ lies in $G$, apply the same identity at $t/2$. Taking
determinants and cancelling $\det J\ne0$ gives $\det(E(t/2))^2=1$.
Since $E(t)=E(t/2)^2$, this proves $\det E(t)=1$ (`exp_special`). Hence
$t\mapsto E(t)$ is a curve in $G$ through $I$, with inverse matrices
$E(-t)$. In `exp_entries`, composing the derivative of the exponential
curve at zero with each continuous linear entry map yields the derivative
$X_{ij}$ of the corresponding entry. This supplies the witness in `tangent`.

## The tensor and its action

For $X=ZJ$, `skew` rewrites the left side of the infinitesimal equation as

$$(ZJ)^tJ+J(ZJ)=J(Z-\eta Z^t)J.$$

Cancelling $J$ on both sides and using $\eta^2=1$ gives the equivalent
condition $Z^t=\eta Z$. Thus the tensor is alternating for a symmetric
form and symmetric for an alternating form. For any tangent $X$, the
unique solution of $ZJ=X$ is $Z=XJ^{-1}$, which satisfies this condition.

Finally, every isometry $g$ satisfies $Jg^{-1}=g^tJ$. Substitution gives

$$g(ZJ)g^{-1}=(gZg^t)J.$$

The proof in `conjugate` works for every matrix $Z$ and requires neither
$g\in G$ nor a determinant condition on $g$.
