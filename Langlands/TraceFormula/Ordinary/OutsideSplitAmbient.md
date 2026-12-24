# Ambient Frobenius classes for the split torus of SL₂

For the split torus in SL₂, the outside coefficient of Arthur,
*A stable trace formula I. General expansions*, §3, (3.7)–(3.10),
can be compared after passing to the ambient dual group. This is a
rank-one consequence of the paired Euler factor formula in `OutsideUnordered`.

`SplitDual.ambientLift` views the diagonal parameter $t\in\mathbf C^\times$
as a Frobenius lift in the split ambient L-group. `ambientClass` uses the
parametrization of Levi classes to take its ambient conjugacy class.
`ambientClass_eq_iff` identifies each fiber with a Weyl orbit. In the
three-dimensional model the trace is $t+1+t^{-1}$. Cyclicity of the trace
and conjugacy give equality of traces for two parameters $t,s$ in a fiber.
Clearing denominators gives $(t-s)(t-s^{-1})=0$. Conversely, inversion is
realized by the Weyl element.

Let $\chi,\psi$ be Hecke characters unramified outside the same finite set
$V$, with $\chi$ unitary. At a place outside $V$ where their ambient classes
agree, either their torus parameters agree, or the parameter of $\psi$
is the parameter of $\chi^{-1}$. In the latter case `conjugateFactors`
interchanges the two terms of the paired product
$F(z)\overline{F(\bar z)}$. This proves `paired_eq_of_ambient` separately
at each place.

`coefficient_eq_of_ambient` compares the coefficients at parameters $x,y$
in the quotient for a Levi space $L$. It assumes equality at every place
outside $V$ of the ambient classes of the **twisted** families for
$(\chi,x)$ and $(\psi,y)$. Translating each coefficient to zero preserves
unitarity of the first character. The finite-order theorem for the two
twists and `Satake.r_paired_zero` now give equality. The Weyl element may
vary with the place. The conclusion concerns the outside coefficient and
does not identify the global inducing characters.
