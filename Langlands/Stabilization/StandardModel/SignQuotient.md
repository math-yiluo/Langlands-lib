# A faithful realization of the quotient by scalar signs

Arthur, *The Endoscopic Classification of Representations*, §4.1, printed
p. 168, (4.1.10), uses $\bar S_\psi=S_\psi/Z(\widehat G)^\Gamma$. When
the fixed centre in a faithful matrix realization is exactly
$S_\psi\cap\{I,-I\}$, `signQuotientEquiv` gives a matrix model for this
group. The tensor-square construction here is an elementary way of realizing
that quotient. The identification of the fixed centre for a given parameter
is separate.

For any $S\leq\mathrm{GL}_n(\mathbb C)$, `matrixSigns n` consists of the
two scalar signs, which coincide for $n=0$. The representation `tensorSquare`
sends $x$ to $x\otimes x$ in the product basis, using `finProdFinEquiv` for
the indices. Multiplicativity is the Kronecker product rule. `signImage S`
is the range of the restriction to $S$, and `signProjection S` maps $S$
onto that range.

The proof of `tensorSquare_eq_one` uses `tensorSquare_entry`. If the image
is the identity and $n>0$, fix $i$. Then $x_{ii}x_{kl}=\delta_{kl}$ for
all $k,l$. In particular $x_{ii}^2=1$, and the same sign determines every
entry of $x$, giving $x=I$ or $x=-I$. Both signs act trivially on the tensor
square. In dimension zero the source group is trivial by matrix extensionality.

Thus the kernel on $S$ is the inverse image of `matrixSigns n` under the
inclusion of $S$. The first isomorphism theorem gives the multiplicative
equivalence `signQuotientEquiv S` from the quotient by this subgroup to
`signImage S`. On classes it agrees with `signProjection S`. In particular
the projection remains faithful if $-I\notin S$.
