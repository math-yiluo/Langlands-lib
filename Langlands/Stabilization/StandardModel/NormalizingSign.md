# The normalizing factor on a regular line

Arthur, *The Endoscopic Classification of Representations*, §4.6,
pp. 219–225, (4.6.8)–(4.6.16), and Mok, *Endoscopic classification of
representations of quasi-split unitary groups*, arXiv v5, §5.8,
pp. 145–148, (5.8.20)–(5.8.29), evaluate a quotient of global $L$-functions
after applying a functional equation. `NormalizingSignStatement` uses
`RootOrderStatement` to calculate this quotient along a regular line
and `SpectralSignStatement` for the ordinary comparison.

## Factors and analytic inputs

`Blocks P Φ w` indexes the constituents $j$ at positive relative roots
$\alpha_j$ inverted by $w$. It supplies a representation $\rho_j$ of $P$,
an $\mathrm{SL}_2$ dimension $n_j>0$, a standard factor $A_j$ including its
half-integer leading terms, and an involution $j\mapsto j^*$ indexing
dual constituents. The dimension and orders agree within each pair. A
fixed index has the self-dual functional equation of `RootOrder.Equation`.
The slope $b_\alpha$ on the chosen line must be nonzero at every indexed
root. With the shifted products of `RootOrder`, `value` is
$$
\prod_j\frac{L_{A_{j^*},n_j}(-b_{\alpha_j}z)}
                  {L_{A_j,n_j}(b_{\alpha_j}z)}.
$$
The application must exhibit the decomposition and the pairing and
identify these analytic data with the factors of its normalizing quotient.
In particular `dual` records the pairing, without constructing a duality
of representations from their matrices.

`Inputs` specifies the following consequences on self-dual factors.

* For $n_j=1$ the order of vanishing at one is $-1$ when $\rho_j$ has a
  nonzero invariant vector and zero otherwise. This uses the simple-pole
  criterion of Arthur p. 221, invoking Theorem 1.5.3(a) for the square
  factors, and Mok p. 148, invoking Theorem 2.5.4(a) for Asai factors,
  as well as the Rankin–Selberg criterion.
* For even $n_j$ the central epsilon value is one if $\rho_j$ has no
  invariant nonsingular alternating form. For the irreducible self-dual
  factors here this is the orthogonal case of Arthur Theorem 1.5.3(b),
  pp. 221 and 224–225, and Mok Theorem 2.5.4(b), p. 147. The assertion
  takes this input for each such factor. Arthur p. 225 explains a weaker
  hypothesis for an even number of contributions from the same pair.
  Mok Remark 5.8.2 distinguishes the lower-degree condition $N_1+N_2<N$
  for the ordinary argument from the possible equality for a twisted
  group. No same-degree assertion is deduced from lower degrees here.

## Sign calculation

The first conclusion gives the limit $(-1)^{|H^-|}(-1)^{|H^0|}$.
`minus` is $H^-$, the self-dual indices of even dimension with
symplectic $\rho_j$ and central epsilon value $-1$. `ordinary` is $H^0$,
the self-dual indices of dimension one with an invariant vector.

For the second conclusion, the fibres of $H^-$ over each inverted root
must have the multiplicities in `SpectralSign.Family`, and the root map
must identify $H^0$ bijectively with the inverted positive roots of the
connected parameter centralizer. Then every limit $r$ of `value` satisfies
$$
r\,\varepsilon'_\psi(u)=\varepsilon_\psi(x_s)s^0_\psi(w).
$$
Here the Levi sign is the zero-weight determinant, the ambient sign is the
character of `AdjointSignStatement`, and the ordinary root sign is
`rootSign Ψ w`. Relating the full meromorphic normalizing factor to this
line limit is required when applying this formula.
