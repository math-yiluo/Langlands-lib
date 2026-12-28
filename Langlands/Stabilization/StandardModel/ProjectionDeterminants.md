# Determinants on invariant summands

These auxiliary facts provide polynomial equations for a normal subgroup
that contains all unipotent elements. They are used to study central tori
in the construction of the normalizer quotient for `SigmaStatement`.

For a matrix group $G$, let $P$ run over idempotents commuting with $G$.
The matrix $B_P(x)=1+P(x-1)$ acts by $x$ on the image of $P$ and by the
identity on its kernel. Expanding a product using $P^2=P$ proves
$B_P(xy)=B_P(x)B_P(y)$ for $x\in G$. The common kernel of all the
determinants on $G$ is therefore normal. If $G$ is algebraic, this
kernel is algebraic too. Substitute the generic matrix in each block
and take the determinant minus one to get the extra equations.

If $x-1$ is nilpotent then so is $P(x-1)$, by commutation. Evaluating
the characteristic polynomial of $1-B_P(x)$ at one gives determinant
one. Conversely, `vanishing` tests an idempotent $P$ by varying a scalar.
If $\det(1+(t-1)P)=1$ for every nonzero complex $t$, the polynomial
identity also holds at zero. Then $1-P$ is invertible and $(1-P)P=0$,
so $P=0$.
