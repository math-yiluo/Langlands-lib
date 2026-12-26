# Proof of the matrix-unit identities for the lifted R-group

`RGroup.matrixUnits` proves `MatrixUnitsStatement`. The proof derives the
finite algebra calculation used in the multiplicity decomposition before
(2.3) of Arthur, *On elliptic tempered characters*, Acta Math. 171 (1993),
pp. 87–88. It uses the matrices $M_a$ and the units
$e^a_{ij}=\frac{d_a}{|E|}\sum_g M_a(g)_{ij}R(g)$ of `RGroupMatrixUnits`.
The translation formula and the two multiplication laws hold for every
monoid homomorphism $R$ from $E$ to a unital complex algebra. Only the
decomposition of $1$ and the reverse implication for the commutant use
that $Z$ is central and that $R(z)=\chi(z)^{-1}1$.

## Schur orthogonality

For two labels $a,b$ and a linear map $X$ from the space of $b$ to that
of $a$, sum the translates $M_a(g) X M_b(g^{-1})$ over $g\in E$.
Reindexing by left translation shows that the sum intertwines the two
actions. For distinct labels the two representations are not isomorphic,
so the sum vanishes by Schur's lemma. For equal labels it is a scalar,
since $\mathbb C$ is algebraically closed. Taking the trace shows that
multiplying it by $d_a/|E|$ gives $\operatorname{tr}(X)$ times the
identity. Taking $X$ to be the elementary matrix in position $(j,k)$ and
reading the entry in position $(i,t)$ gives
\[
  \frac{d_a}{|E|}\sum_{g\in E} M_a(g)_{ij}\,M_b(g^{-1})_{kt}
  = \begin{cases}\delta_{jk}\delta_{it} & a=b,\\ 0 & a\neq b,\end{cases}
\]
which are `orth_same` and `orth_ne`.

## Products and translation

Left multiplication by $R(r)$ translates the summation variable in a
matrix unit: $R(r)e^a_{ij}=\frac{d_a}{|E|}\sum_g M_a(r^{-1}g)_{ij}R(g)$.
Factoring $M_a(r^{-1}g)=M_a(r^{-1})M_a(g)$ gives the coefficients
$M_a(r^{-1})_{ik}$ of the dual action, the translation formula
`left_action`. In a product $e^a_{ij}e^b_{kl}$, expand the first factor
as a sum of the $R(g)$ and apply the translation formula to each
$R(g)e^b_{kl}$. The coefficient of $e^b_{tl}$ is then precisely the
left side of the orthogonality relation. This gives the two
multiplication laws.

## The identity and the commutant

Expand the indicator $\delta$ of the identity in irreducible characters
using `CharacterCompleteness.eq_sum_pairing_smul`. The coefficient of the
character of an irreducible class is its degree divided by $|E|$. Since
$\sum_g\delta(g)R(g)=R(1)=1$, substituting this expansion of $\delta$
gives a decomposition of $1$ into the character sums
$\sum_g \chi_a(g)R(g)$, scaled by $d_a/|E|$, over all irreducible
classes of $E$. If such a character sum is nonzero, some
$\mathbb C$-linear functional $L$ on $A$ is nonzero on it. The function
$g \mapsto L(R(g^{-1}))$ transforms by $\chi$ under $Z$, because
$R(z^{-1})=\chi(z)1$. Its pairing with the character is nonzero, by
substituting $g^{-1}$ for $g$ in the group sum.
`CharacterCompleteness.hasScalarCharacter_of_pairing_ne_zero` then shows
that the irreducible class has central character $\chi$, so it is one of
the labels. The remaining terms vanish. For each label the scaled
character sum is the sum of its diagonal matrix units, by the matrix
trace formula. This proves `total`.

Commuting with every $R(g)$ implies commuting with each matrix unit by
linearity. Conversely, multiply the decomposition of $1$ on the left by
$R(g)$ and apply the translation formula. This expresses $R(g)$ as a
linear combination of the units, which proves the reverse implication.
