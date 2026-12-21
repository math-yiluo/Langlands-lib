# Conjugation and the shifted geometric diagonal

Use the left chart $g\mapsto g\delta_0$ of the twisted space, with
$\theta=\operatorname{Ad}(\delta_0)$. For an adelic point $z$, define
$$
f^z(g)=f(zg\theta(z)^{-1}).
$$
This is the pullback in Labesse–Waldspurger, *La formule des traces tordue
d'après le Friday Morning Seminar* (2012), `1204.2888.tex`, lines 11457–11462
in “Action de la conjugaison”. Compare the kernel conventions at lines
9444–9451 and 9513–9519 and the change of variables at lines 11492–11505.
The pullbacks compose in reverse order. `Adelic.conjugation` acts linearly
on two-sided adelic tests by stability under two-sided translation.

For an arbitrary selection $s$ of rational terms, the identity
$$
z((xz)^{-1}p\theta(nyz))\theta(z)^{-1}=x^{-1}p\theta(ny)
$$
leaves the summation index and the radical variable unchanged. The
central average commutes with pullback because the averaging subgroup is
central. The auxiliary factor in the kernel changes from $\omega(y)$ to
$\omega(yz)$, giving
$$
 K_{P,s}(f^z;xz,yz)=\omega(z)K_{P,s}(f;x,y).
$$
The proof moves a single scalar through the sum and the integral. No
exchange of summation and integration or convergence argument is involved.

`Adelic.diagonal_conjugate` evaluates the modified diagonal of $f^z$ at
$xz$. It gives $\omega(z)$ times `shiftedDiagonal` of $f$ at $x$, with
$H_0(\xi xz)-T$ in the cutoff and the kernel evaluated at $\xi x$. Thus
the character factor is explicit before any redistribution into Levi
terms. It is one for a trivial auxiliary character. For $z$ in the
Iwasawa compact, right invariance of the height removes the shift.
The identities here concern the signed diagonal before integration on
the automorphic quotient.
