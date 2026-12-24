# Regrouping the regular spectral sum

`WeylRegroupingStatement` isolates the two finite counts in Arthur, *The endoscopic classification of representations* (2013), §4.3, pp. 187–190, (4.3.2)–(4.3.8), and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, §5.5, pp. 117–120, (5.5.3)–(5.5.15). It concerns the **full** regular sum. When the torus has rank zero the ambient connected group contributes. In the application this means first restoring the expected term removed in the definition of the remainder, as in Arthur (4.3.7)–(4.3.8). In positive rank the identity is singular.

## The two counts

`Lifts` records a finite set $L$ of ambient lifts and for each lift a Weyl group $\Gamma_l$ acting transitively on the Levi parameters. Only the coset description of that orbit is used. The supplied stabilizer has order $|W|$, where $W$ labels the parameter Weyl elements. Transport to one representative has already identified the summands. Even after this identification `lifted` sums the separate cosets with weight $1/|\Gamma_l|$.

The index $M$ labels the fibre of normalizer classes over a Weyl element. For each $w$, `row` is

$$
 \frac{1}{d(w)|M|}\sum_{j\in M} r(w)\varepsilon(w,j)a(w,j).
$$

Here $d$ is the absolute determinant on the Levi space, $r$ the normalizing scalar, $\varepsilon$ the Levi sign and $a$ the individual test value. A zero determinant gives a zero row. The first reduction of `lifted` is $|L|/|W|$ times the sum of these rows.

`Diagram.horizontal` identifies the same normalizer classes with the disjoint union over components $x\in I$ of the Weyl fibres `D x` of the matrix group. Each fibre is identified with a common finite set $W_0$ by `connected`. These data give

$$|W||M|=|I||W_0|.$$

## Passing to component terms

`Matches.det` splits $d$ into the central determinant $\kappa$ and the absolute determinant of the torus action minus the identity. On regular elements `Matches.signs` is the sign identity of Arthur, Lemma 4.3.1, or Mok, Lemma 5.5.1, including the positive-root sign. `Matches.operators` identifies the individual values under reindexing. All three are hypotheses. In particular the spectral sign identity must also be justified when Mok's extra condition on an epsilon parameter applies.

The last equality gives

$$
 \frac{|L|}{\kappa |I|}\sum_{x\in I} \mathrm{sign}(x)\,
    \mathrm{spectral}(D_x,\mathrm{op}_x).
$$

This is the factor $C_\psi$ of Arthur (4.3.5) when $|L|=m_\psi$, $\kappa=|\kappa_G|$ and $I$ is the component set in that formula. The empty set of lifts gives zero. The index set may also be a singleton for a single twisted component. Constancy of the values on the regular fibre is separate and enters `FibreComparison.Descends`. The calculation uses no packet or multiplicity formula at the ambient degree.
