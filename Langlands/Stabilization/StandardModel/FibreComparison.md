# Comparing the regular Weyl and elliptic fibres

`FibreComparisonStatement` isolates the passage to component sums in
Arthur, *The Endoscopic Classification of Representations*, §§4.3–4.5,
pp. 189–191 and 197–200, especially (4.3.9), (4.4.11) and (4.5.2)–(4.5.4).
The difference also enters (4.5.13), p. 209. See Mok, *Endoscopic
Classification of Representations of Quasi-Split Unitary Groups*,
pp. 121, 129–130 and 135, (5.5.19)–(5.5.20), (5.6.32), (5.7.2)
and (5.7.14).

For a parameter with component forms `X`, the component $x$ maps to
the component of the barred centralizer via `barredEquiv`. `Fibres`
allows a choice of Weyl coset and a transversal of elliptic classes in
that component. The values of the spectral summands can depend on the
Weyl element. The endoscopic values are given **after** the change of
variable by $s_\psi$ on p. 198. In particular the outside sign in both
sums is $\epsilon_\psi(x)$.

`Grouped` assumes the two grouped trace-formula expansions with a common
real normalization $c$. The remainders in `Distributions` stand for
${}^0r$ and ${}^0s$. `Descends` assumes that the value on each regular
Weyl term is the operator form at $x$, and the value on each elliptic
representative is the endoscopic form at $s_\psi x$. These two assumptions
do not equate the operator and endoscopic forms. Constructing the grouped
expansions, proving descent, and identifying the remainders and $c$ for a
particular group are separate problems.

`Compared` gives both component expansions and the equality of the
canonical coefficients $i_\psi=e_\psi$. In particular it gives

$$
{}^0s(f)-{}^0r(f)=c\sum_x i_\psi(x)\epsilon_\psi(x)
\bigl(f_G(\psi,x)-f'_G(\psi,s_\psi x)\bigr).
$$

A global intertwining identity therefore implies equality of the two
remainders. `Single` also treats one fibre in isolation. Its final
implication uses equality of the two weights as an input, allowing it
to apply to a twisted fibre without choosing a component group there.
