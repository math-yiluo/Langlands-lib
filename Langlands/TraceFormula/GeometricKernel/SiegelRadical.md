# Measurability and radical invariance of Siegel indicators

`siegelIndicator_radical` assumes a Siegel covering and the relative
Siegel partition. It gives a depth threshold valid simultaneously for
all standard parabolics $S$. Above that threshold the complex-valued
cast of $F^S(x,p)$ is measurable and

$$F^S(nx,p)=F^S(x,p) \qquad (n\in N_S(\mathbb A)).$$

This is an internal consequence of the partition identity. For $R$
contained in $S$, `siegelBlock` sums the complex casts of
`relativePartitionCoefficient` over $R(F)\backslash S(F)$. The block
with $R=S$ has just one coset and chamber factor one. Rational
invariance identifies it with $F^S$. Finiteness in the partition
justifies casting the integer sums to complex sums, and
`siegelIndicator_rec` writes the upper indicator as one minus the sum
of the proper lower blocks.

Induct on the set of simple roots of $S$. For each proper $R$, the
indicator is measurable by induction and the relative chamber factor
is measurable by `measurable_tau_relative`. The coset space is
countable, giving measurability of the block. A representative
$a\in S(F)$ conjugates $n$ into $N_S(\mathbb A)$, which lies in
$N_R(\mathbb A)$. Thus the indicator at $ax$ is unchanged by the
translation by $ana^{-1}$, and so is the height in the chamber factor.
This proves radical invariance term by term in `siegelBlock_radical`.
The recursion gives both conclusions for $S$.
