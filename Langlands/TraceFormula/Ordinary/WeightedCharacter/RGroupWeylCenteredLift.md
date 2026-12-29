# A local family through a prescribed inducing representative

`RGroup.WeylCenteredLiftStatement` takes an actual Weyl comparison family
$T$ between two semistandard parabolics with common compact subgroup. The
base inducing representation is $\pi$ and the comparison is attached to a
compact lift $n$ of the Weyl transporter. Choose any actual representative
$A$ of the unitary unramified orbit of $\pi$. Write $B$ for its conjugate
by $n$, and $A_z,B_z$ for the literal unitary twists of $A$ and their
conjugates, respectively.

The assertion factors $T(A)$ in the `intrinsicTensor` coordinates as
$U\otimes V$, where $U$ intertwines the normalized inductions of $A,B$
and $V$ those of their smooth contragredients. Both are equivalences.
There are also intertwining equivalences $U_z$ for the normalized
inductions of $A_z,B_z$ with the following properties. For each compact
section $x$ of $A$ and target compact point $k$, put
\[
 f(z) = \big(U_z(\kappa_z^{-1}x)\big)(k),
\]
using the compact chart for $A_z$. Then $f(1)$ equals the evaluation at
$k$ of $U(\kappa^{-1}x)$ for the untwisted compact chart $\kappa$.
Every algebraic scalar evaluation of $f$ is continuous on one open
neighborhood of the identity common to all tests.

The purpose is to use the original representative at the center of a
family, even when the identity parameter gives a different bundled object.
This follows by changing the base in the unitary orbit and using naturality
of the comparison at the trivial twist. Evaluation at $k=1$ then gives the
central value required for the Jacquet quotients in the dimension criterion.
