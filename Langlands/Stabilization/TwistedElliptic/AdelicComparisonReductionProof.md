# Proof of the reduction to geometric adelic torsors

`adelicComparisonReduction` proves
[`AdelicComparisonReductionStatement`](AdelicComparisonReduction.md).
Assume [`GeomAdelicTorsorStatement`](GeomAdelicTorsor.md). Fix an
`AdelicPair` with maps $i:I\to G$, $a:A\to H$ and $j:G\to H$. Use the
[common quotient presentations](AdelicQuotientPoint.md)
$q:H\to Q$ and $r=q\circ j:G\to Q$. Write $D=\mathbb A_F$,
$B=\bar F\otimes_F D$ and $\pi:\operatorname{Spec}B\to\operatorname{Spec}D$.

For an adelic coset $c$ choose its value $d_c\in Q(D)$ for $r$.
This value is unique by checking it on a cover carrying a section of
$c$ and cancelling the cover (`HasValue.unique`). Conversely the value
determines all the sections, hence the coset (`HasValue.coset_eq`).
Choose $x_c\in H(B)$ with $q(x_c)=d_c\circ\pi$. This is where the
torsor hypothesis is used, with the connected reductive group $A$.

`mk_eq_iff` identifies equality of two classes in $a(A(B))\backslash H(B)$
with equality of their images in $Q(B)$. Lean's `QuotientGroup.rightRel`
tests $yx^{-1}$ for representatives $x,y$, so the proof interchanges
the two sides of the equality before applying the fibre criterion.
`invariant_iff_fixed` expresses invariance of a representative by
Galois fixedness of its image under $q$. Every representative of
$[x_c]$ has image $d_c\circ\pi$, which is fixed since the Galois action
preserves $\pi$. Thus $c\mapsto[x_c]$ takes values in `P.Fixed`.

`comparison_of_presentation` proves bijectivity. Equality of classes
gives $d_c\circ\pi=d_{c'}\circ\pi$. Since $\pi$ is an effective
epimorphism, the values agree, hence $c=c'$. In the other direction,
take a representative $y$ of a fixed class. Its image $q(y)$ is fixed
and [descends](GeomAdelicDescent.md) to $d\in Q(D)$. Taking the fibres
of $r$ over $d$ gives an adelic coset $c$. Uniqueness gives $d_c=d$,
so $[x_c]=[y]$.

For every $c$ and every $y\in H(B)$, equality $[x_c]=[y]$ is equivalent
to $d_c\circ\pi=q(y)$. By `presents_iff_value` this is exactly
`P.Presents c y`, including its test on all schemes over $B$. This
verifies the representative clause of the comparison.
