# Counting and reindexing the regular spectral sum

The module proves `WeylRegroupingStatement` as the theorem `weylRegrouping`.
The statement separates the two finite counts in Arthur, *The endoscopic
classification of representations* (2013), §4.3, pp. 187–190, and Mok,
*Endoscopic classification of representations of quasi-split unitary groups*,
§5.5, pp. 117–120. The proof is a direct calculation with finite sums. It does
not use the hypotheses `Nonempty W` and `Nonempty M` of the statement.

## The order identity for the normalizer classes

`count` proves the first conjunct
$$|W||M|=|I||W_0|.$$
It writes $|W||M|$ as the cardinality of $W\times M$, transports it along the
equivalence `Diagram.horizontal` to the dependent sum $\Sigma_{x\in I}(D_x).W$,
whose cardinality is the sum of the cardinalities of the fibres
(`Fintype.card_sigma`). Each fibre has $|W_0|$ elements by `Diagram.connected`,
so the sum is the constant sum $|I|\cdot|W_0|$.

## The orbit coefficient

`orbit` computes the inner factor of `lifted` for one lift $l$ and any value $z$:
$$|\Gamma_l|^{-1}\sum_{\Gamma_l/\mathrm{stab}_l} z=|W|^{-1}z.$$
Lagrange's theorem in the form `Subgroup.index_mul_card`, with the index
rewritten as the cardinality of the quotient and the stabilizer order replaced by
$|W|$ through `Lifts.order`, gives $|\Gamma_l|=|\Gamma_l/\mathrm{stab}_l|\,|W|$.
The constant sum over the quotient is $|\Gamma_l/\mathrm{stab}_l|\,z$. The
quotient is nonempty, so its cardinality is a nonzero complex number and cancels.
`lifts` applies `orbit` to every lift. The resulting summand no longer depends on
the lift, and the constant sum over $L$ gives the second conjunct
$$\mathrm{lifted}=\frac{|L|}{|W|}\sum_{w\in W}\mathrm{row}(w).$$

## From the Weyl index to the component index

The auxiliary function `term` is the summand
$d(w)^{-1}\,r(w)\varepsilon(w,j)a(w,j)$ at $p=(w,j)\in W\times M$.
`horizontalSum` expands the sum over $W\times M$ as an iterated sum
(`Fintype.sum_prod_type`) and takes the common factor $|M|^{-1}$ of each `row`
outside, so that
$$\sum_{w}\mathrm{row}(w)=|M|^{-1}\sum_{p\in W\times M}\mathrm{term}(p).$$

`verticalSum` treats one component $x\in I$. Its hypothesis is `Matches`, and it
proves
$$|W_0|^{-1}\sum_{j\in (D_x).W}\mathrm{term}(\mathrm{horizontal}(x,j))
  =\kappa^{-1}\,\mathrm{sign}(x)\,\mathrm{spectral}(D_x,\mathrm{op}_x).$$
After unfolding `spectral`, `Diagram.connected` rewrites the factor $|W_0|$ on
the left as the normalizing cardinality $|(D_x).W|$ of `spectral`, and
`Finset.sum_filter` turns the sum
restricted to the regular elements, those with
$\det(\mathrm{action}(j)-1)\neq0$, into a sum over all of $(D_x).W$ whose
summand is a conditional. The regular determinant filter is thus kept: the two
sides are compared term by term.

- At a regular $j$, `Matches.det` writes $d$ as $\kappa\,|\det(\mathrm{action}(j)-1)|$,
  `Matches.signs` replaces $r\varepsilon$ by $\mathrm{sign}(x)$ times the
  positive-root sign, and `Matches.operators` replaces $a$ by $\mathrm{op}_x(j)$.
  After the casts from $\mathbb{Q}$ through $\mathbb{R}$ to $\mathbb{C}$ are
  pushed inside, the inverse of the product $\kappa\,|\det|$ splits into the two
  inverses (`mul_inv_rev`) and the identity is a ring identity.
- At a singular $j$ the conditional summand of `spectral` is zero, and so is the
  transported term: by `Matches.det` its determinant $d$ is
  $\kappa\cdot 0=0$, whose inverse is zero in $\mathbb{C}$.

`weylRegrouping` proves the third conjunct. Starting from the second conjunct
and `horizontalSum`, it reindexes the sum over $W\times M$ along
`Diagram.horizontal` (`Equiv.sum_comp`) and expands the resulting sum over the
dependent pairs as an iterated sum over $x\in I$ and $j\in(D_x).W$
(`Fintype.sum_sigma`). The coefficient $|W|^{-1}|M|^{-1}$ is rewritten as
$(|W||M|)^{-1}$, then by the cast of `count` as $(|I||W_0|)^{-1}=|I|^{-1}|W_0|^{-1}$,
and the factor $|W_0|^{-1}$ is distributed over the sum on $I$. Each summand then
has exactly the form of the left side of `verticalSum`. After this substitution,
the factor $\kappa^{-1}$ is taken out of the sum and a ring identity collects
the coefficient
$$\frac{|L|}{\kappa\,|I|}\sum_{x\in I}\mathrm{sign}(x)\,\mathrm{spectral}(D_x,\mathrm{op}_x).$$
The calculation never cancels $\kappa$ against its inverse, so it needs no
hypothesis $\kappa\neq0$.
