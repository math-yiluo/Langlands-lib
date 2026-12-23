# Proper Levi multiplicities in the exceptional correction

`ExceptionalLeviStatement` isolates the character calculation in Arthur,
*The Endoscopic Classification of Representations*, pp. 209–210, from
(4.5.13) to (4.5.14), and Mok, *Endoscopic Classification of Representations
of Quasi-Split Unitary Groups*, pp. 135–136, (5.7.16)–(5.7.20).

`ExceptionalLevi.Packet` describes the proper Levi component group $S_M$,
the identification $x\mapsto x_M$ from $C.S$, and the agreement of signs
$\varepsilon^G_\psi(x)=\varepsilon_{\psi_M}(x_M)$. For each member $i$
the pairing is a sign character $\chi_i$ of $S_M$. The positive integer
$m$ is the packet multiplicity factor. The function `multiplicity` uses
the lower-degree selection rule of Arthur's Theorem 1.5.2 as applied on
p. 210, or its unitary counterpart with $m=1$. It assigns $m$ to members
with $\chi_i=\varepsilon_{\psi_M}$ and zero to the others. The first
conclusion gives its Fourier formula
$$
 m_i=\frac m{|S_M|}\sum_{x\in C.S}\varepsilon^G_\psi(x)\chi_i(x_M).
$$
Identifying this rule with the discrete spectrum of the proper Levi is an
inductive input in the source.

For a compatible family $Y$, `test Y` is the argument of the induced
actions $T_i$. The two hypotheses `Expansions` are the operator packet
formula and the endoscopic formula after local classification on the
proper Levi and adjunction to the induced character. In the latter the
pairing is evaluated at $(s_\psi x)_M$. `Supported` allows an infinite
packet but requires the induced test operator to vanish off a finite set
for each $Y$.

The coefficient $c>0$ is the factor in `ExceptionalFamilies.correction`,
including the weight of the datum. The result gives a convergent sum for
this correction, with $I_i$ the induced test operator and $R_i$ its
normalized involution. Its summands are
$$
 \frac{8c|S_M|m_i}{m}\cdot\frac18
 \left(\operatorname{tr} I_i-\operatorname{tr}(R_i I_i)\right).
$$
The first factor, `scale`, is nonnegative. The second is normalized as in
`CompanionTraceStatement` for passage to the negative eigenspace. For
$c=\iota(g)m_\psi/(4|S_M|)$ their scalar product before $m_i$ is
$\iota(g)m_\psi/(4m)$, the weighted version of Arthur's $n_\psi$.
The statement does not assume an identity between the two trace forms.
