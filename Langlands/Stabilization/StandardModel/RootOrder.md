# Shifted standard factors at the central point

Arthur, *The Endoscopic Classification of Representations*, §4.6,
pp. 219–222, (4.6.8)–(4.6.12), and Mok, *Endoscopic classification of
representations of quasi-split unitary groups*, arXiv v5, §5.8,
pp. 145–148, (5.8.20)–(5.8.26), evaluate the normalizing factor using
the standard factors of the relative root spaces. `RootOrderStatement`
is the local calculation in the complex variable for one such factor.

A `Factor` supplies a function $L$ and integers $a_k$ with
$$
L(k/2+z)/z^{a_k}\longrightarrow c_k\ne 0\qquad(z\to 0,\ z\ne 0).
$$
These are signed orders of vanishing, so a pole has negative order. This
reverses the pole convention in Arthur without changing $(-1)^{a_k}$.
We assume $a_k=0$ for $k<0$ or $k>2$. This is the half-integer consequence
of the nonvanishing and pole bounds used on Arthur p. 221 and Mok p. 146.
The application supplies the analytic data for the relevant standard
$L$-functions.

For the $n$-dimensional $\mathrm{SL}_2$ factor put $k_j=n+1-2j$ for
$0\le j<n$. These are twice the arguments in (4.6.10) at one, with
indices starting at zero. Write $L_{A,n}(z)=\prod_j L_A(k_j/2+z)$,
$a_{A,n}=\sum_j a_{k_j}$ and $c_{A,n}=\prod_j c_{k_j}$. For two factors
with identical orders, as supplied by the adjoint relation in the dual
case, the first assertion gives
$$
\lim_{z\to0}\frac{L_{B,n}(-z)}{L_{A,n}(z)}
=(-1)^{a_{A,n}}\frac{c_{B,n}}{c_{A,n}}.
$$
This retains the possibly different leading coefficients of dual factors.

In the self-dual case `Equation` assumes equality of orders at zero and
one and the functional equation near $1/2$ with continuous epsilon factor
there. For $n>0$ the second assertion gives the limit for $B=A$ as
$\varepsilon(1/2)$ if $n$ is even, $(-1)^{a_2}$ if $n=1$, and $1$ for
all other odd $n$. Identifying the pole at one by the trivial constituent
and evaluating the epsilon factor for an orthogonal representation are
separate representation-theoretic steps.
