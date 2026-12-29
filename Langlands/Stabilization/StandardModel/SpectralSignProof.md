# Proof of the spectral sign comparison

`Langlands.Stabilization.StandardModel.spectralSign` proves both parts of
[`SpectralSignStatement`](SpectralSign.md). The determinant calculation
uses only `SpectralSign.Action`. The comparison also assumes
`AdjointSignStatement`, the weight splittings and the root expansion of
the normalizing factor.

## Determinant on the opposite weights

For each index of $S$, exchange the two basis vectors paired by $J$.
This preserves $J$ because each basis vector pairs to one with its
partner and to zero with every other vector, including itself.
Induction on $S$ writes each new exchange as multiplication by one
transposition, so the permutation has sign $(-1)^{|S|}$.

Permuting the columns of $T$ this way gives a matrix $X$ with
$X^t J X=J$. The first group of columns now consists of the positive
columns for $j\notin S$ and the negative columns for $j\in S$.
Both have zero lower coordinates by the two column conditions. Thus
$$
X=\begin{pmatrix}A&B\\0&D\end{pmatrix},\qquad
J=\begin{pmatrix}0&I\\I&0\end{pmatrix}.
$$
The upper right block of the form identity gives $A^tD=I$. The lemma
`triangular` takes determinants to obtain $\det X=\det A\det D=1$.
The permutation is its own inverse, so applying it again recovers
$T$ and gives $\det T=(-1)^{|S|}$.

## From coordinates to root multiplicities

Write $I=I_w(\Phi)$ for `inversions Φ w`. For each $k$ in `R.minus`,
let $S_k$ be the positive coordinates of weight in $I$. Taking
determinants in `Splitting.decomposition` cancels the nonzero
change-of-basis determinant. The lemma `splitting` therefore gives
$$
\det\lambda_k(s)=\det(\mathrm{levi}_k)(-1)^{|S_k|}.
$$
The reduced product in `AdjointSignStatement` lets `ambient` multiply
these equalities over `R.minus`. The exponent counts the same coordinates
as the sum of the root multiplicities, since
$$
\sum_k |S_k|
=\sum_k\sum_{\alpha\in I}\#\{i:\mathrm{weight}_k(i)=\alpha\}
=\sum_{\alpha\in I}m_\alpha.
$$
Lean uses `Finset.sum_comm` and `Finset.sum_card_fiberwise_eq_card_filter`
for this count. The character provided by `AdjointSignStatement` takes
the value `R.value s` on the component $x_s$. Hence
$$
\varepsilon_\psi(x_s)=\varepsilon'_\psi(u)
\prod_{\alpha\in I_w(\Phi)}(-1)^{m_\alpha}.
$$
The assumed expansion of $r$ multiplies the same root product by
$s^0_\psi(w)$, the sign `rootSign Ψ w` for the connected centralizer.
Reordering the complex factors gives
$$
r\,\varepsilon'_\psi(u)=\varepsilon_\psi(x_s)s^0_\psi(w).
$$
