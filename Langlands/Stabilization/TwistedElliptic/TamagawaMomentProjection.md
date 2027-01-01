# A real coordinate with null level sets

`TraceDensity.exists_null_projection` starts with a measurable family $\chi_x$
of complex algebra characters of a finitely generated complex algebra, with
finite measure $\mu$ on the parameter space and integrable squared evaluations.
Assume every character $\psi$ violates every real bound
$|\psi(f)|^2\le C\int |\chi_x(f)|^2\,d\mu(x)$ for some $f$. Then there is a
single algebra element $a$ for which all level sets of
$\operatorname{Re}\chi_x(a)$ have measure zero.

For two real measurable functions $f,g$, a pair of points differing in at least
one coordinate has equal values of $f+tg$ for at most one real $t$. Interchanging
the almost-everywhere quantifiers for the product of $\mu\times\mu$ with
Lebesgue measure gives a parameter for which equality implies agreement in
both coordinates for almost every pair. Induction combines the real parts of
the evaluations on a finite generating set and on its multiples by $i$.
The latter supply the imaginary parts up to sign. Agreement on the generators
gives agreement on the whole algebra.

If a level set $S$ of the resulting coordinate has positive measure, choose
$x\in S$ for which almost every $y\in S$ has $\chi_y=\chi_x$. Integrating
squared evaluations over $S$ gives the bound with $C=1/\mu(S)$ for the
character $\chi_x$, contradicting the hypothesis. This argument needs only
almost-everywhere separation of pairs.
