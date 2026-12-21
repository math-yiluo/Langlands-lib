# Hilbert space resolution for the lifted R-group

This is the bounded-operator part of the decomposition preceding (2.3)
in Arthur, *On elliptic tempered characters*, Acta Math. 171 (1993),
pp. 87–88. It derives a `Resolution` as used by `RGroupTrace` from an
action of the finite group with prescribed inverse central character.

## The constituent spaces

Let $E$ be finite with central subgroup $Z$ and character $\chi$ of $Z$.
Let $H$ be a complex Hilbert space. Suppose that $R$ is a unital action
of $E$ by bounded linear operators on $H$ and $R(z)=\chi(z)^{-1}1$ on
$Z$. Write $U^a_{ij}$ for the Fourier matrix units of `RGroupMatrixUnits`.
For a label $a$ let $o_a$ be `firstCopy a`, the first index of the fixed
basis. Such an index exists because an irreducible has positive dimension.
Define `constituent R a` by
\[
 V_a=\{x\in H:U^a_{o_a o_a}x=x\}.
\]
This is a closed linear subspace, the equalizer of two continuous linear
maps. Since the diagonal unit is idempotent under these hypotheses, its
range is exactly $V_a$.

## Resolution and commutant

`ResolutionStatement` asserts the existence of the maps $I_{ai},P_{ai}$
of a `Resolution` with label map the identity and constituent spaces $V_a$.
Thus $P_{ai}I_{aj}=\delta_{ij}1$, the sum of $I_{ai}P_{ai}$ is the
identity on $H$, and the inclusions transform under the dual representation.
In addition, $I_{a o_a}$ is the subspace inclusion, $I_{ai}P_{aj}=U^a_{ij}$,
and $P_{ai}I_{bj}=0$ for distinct labels.

A bounded operator $A$ commutes with every $R(g)$ if and only if there is
a unique family of bounded operators $T_a$ on $V_a$ satisfying
$AI_{ai}=I_{ai}T_a$ for every $a,i$. These are precisely the intertwining
relations for the trace identity in `TraceStatement`. This construction
allows zero constituent spaces. Whether the nonzero spaces carry distinct
irreducible representations of a further acting group depends on additional
information about the two actions.
