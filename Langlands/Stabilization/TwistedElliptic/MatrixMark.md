# Changes of section for a marked dual torus

Kottwitz–Shelstad, *Foundations of twisted endoscopy*, §7.1, pp. 105–106,
allow a change of an $L$-homomorphism by a cocycle with values in the dual
torus. Their construction on pp. 107–108 passes between these presentations
and a datum with a specified torus. `MatrixMark.equivalentAt_iff` proves
the equivalence criterion at this step, with the same conjugating element
on both sides. The datum and its equivalences are those of
`Endoscopy.Data.Basic` (compare KS §2.1, pp. 17–18).

## Marking

In `MatrixMark`, $U$ is a topological abelian group with a Weil action.
The intended application is the complex dual of the coinvariant torus.
A marking is a closed embedding $j$ of $U$ into the connected centralizer
$H$ of the twisted matrix, self-centralizing there, such that conjugation
by the section $c(w)$ induces the given action. `Marks` expresses the
same conditions for an `EndoscopicDatum`, asking for existence of a
compatible splitting. The lemma `marks_iff` follows by reading the
splitting as a `MatrixSection` and recovering the original extension.
The statements assume the ambient dual group is closed. They leave the
existence of a torus in the required conjugacy class and the identification
of its cohomological parameter to separate arguments.

## Equivalence

Write $(S,c,j)$ and $(S',c',j')$ for two marked presentations. Here $S$
includes the twisting matrix. Suppose $x$ in the dual group carries $S$
to $S'$ modulo the centre and $j$ to $j'$. It carries the centralizer of
$S$ to that of $S'$ since the discrepancy is central. By continuity the
same holds for their identity components. `Conjugates.extension_iff`
therefore tests equality of the conjugated extensions by the condition
$$
 d(w)=x^{-1}c'(w)x c(w)^{-1}\in H
$$
on the Weil sections. Indeed any element over $w$ differs from the
corresponding section by a kernel element.

Both sections implement the same action on $U$ in the identified
coordinates. Consequently $d(w)$ centralizes $j(U)$. By self-centrality
inside $H$, there is a unique $u(w)$ with $j(u(w))=d(w)$. The embedding
implies continuity of $u$ since $d$ is continuous. Multiplicativity of
the two sections and the action formula give
$u(vw)=u(v)\,{}^v u(w)$. This is the cocycle of §7.1 and
$x j(u(w)) c(w)x^{-1}=c'(w)$. Conversely this identity puts $d(w)$ in
$j(U)\subset H$, giving the required equivalence of the matrix data.
