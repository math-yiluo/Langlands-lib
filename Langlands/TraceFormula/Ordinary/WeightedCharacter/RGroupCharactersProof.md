# Character inversion and essential support on the R-group cover

`RGroup.characterExpansion` proves `RGroup.CharacterExpansionStatement` in
[`RGroupCharacters`](RGroupCharacters.md). The result concerns the finite
character calculation of Arthur, *On elliptic tempered characters*, pp. 86–88,
92–93, 95 and 99, and the order of the places in *A stable trace formula III*,
§6 pp. 74–76.

## Inversion and central translation

`inversion` expands the virtual vector, interchanges the finite sums and
moves each scalar sum inside the corresponding singleton. The coefficient
at the summand indexed by $\beta$ is
$$
 |E|^{-1}\sum_{r\in E} t_\alpha(r)t_\beta(r^{-1}).
$$
`FiniteRep.VirtualCharacter.pairing_irreducible` makes this the Kronecker
delta. The calculation is valid even if the chosen labels in $P$ coincide.

`trace_translate` pulls the scalar action of $z$ out of the trace.
For the inverse argument, cyclicity puts $z^{-1}$ on the left. Thus
`translate` gets reciprocal scalars in the tensor and cancels them.
`trace_inv` uses `FiniteCharacter.character_inv_eq_star`, so conjugacy
invariance of both vectors follows from that of the trace. For an inessential
lift, some $z$ acts by a nonidentity scalar but preserves the conjugacy
class. The first vector must vanish, hence so does the tensor.

## Detecting an essential lift

For an essential lift $r$, `detecting_function` forms the class function
$$
 F(x)=\sum_{z\in Z}\chi(z)\,\mathbf 1_{\{z^{-1}x\sim r\}}.
$$
Centrality of $Z$ gives conjugation invariance, and reindexing by left
translation gives $F(wx)=\chi(w)F(x)$ for $w\in Z$. Every contributing
term at $r$ is one by essentiality, including the term for the identity.
Thus $F(r)\ne 0$.

`exists_trace_ne_zero` expands $F$ using
`CharacterCompleteness.eq_sum_pairing_smul`. For any nonzero coefficient,
`hasScalarCharacter_of_pairing_ne_zero` puts the corresponding irreducible
class in `Label Z χ`. Since $F(r)\ne0$, some such character is nonzero at
$r$. For injective labelling, evaluation at its own label isolates the
conjugate of this value in the virtual vector. This proves `essential_iff`.

## The paired term

`weightedSum_eq` expands the tensor of the two sums. The linear equivalence
`finsuppTensorFinsuppLid` sends a tensor of two singletons to the singleton
at their ordered pair with the product coefficient. Applying $L$ reduces
each term to the assumed comparison at that pair. Commutativity of the
scalar product puts the two traces in the order of (4.3).

`weightedSum_factored` expands both linear evaluations of the first
virtual vector and distributes the product of the two sums. Complex
conjugation changes the trace at $r^{-1}$ back to the trace at $r$,
which gives the coefficients of the second vector.
