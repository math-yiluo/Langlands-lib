# Common regular points by central translation

For a strongly regular Levi point $p$, `ArchLevi.generic` finds a central
cocharacter $\psi$ of $M$ such that

$$
 j(\psi(t)p) \text{ is strongly regular in } G
 \quad\text{for all but finitely many } t\in F^\times.
$$

This adapts the algebraic argument of
[LeviSeparation](../../../Endoscopy/SimultaneousTransfer/LeviSeparation.md)
to [ArchLevi](Archimedean.md). The construction works before any choice
of analytic realization or compatibility of measures.

## A cocharacter fixed by the twist

`invariantCocharacter` starts with a central cocharacter of the given
rational Levi presenting the parabolic. Its iterates under $\beta$ are
central. They present the same parabolic by `sameParabolic` of
[LeviCentralizer](../../../Endoscopy/SimultaneousTransfer/LeviCentralizer.md),
since the adjoint action at $j(1)$ preserves the Levi and radical factors.
Finite geometric outer order gives a positive period on this cocharacter.
Factor each iterate through a split component and sum one period in its
cocharacter lattice. Shifting the sum shows that the resulting $\psi$ is
fixed by $\beta$. The lemma `sum_parabolic` shows that it still presents
the parabolic. Thus the centralizer of $i\circ\psi$ in $G$ is $i(M)$.

## The translated regular model

The square `leviSquare` intertwines the adjoint actions at $p$ and $j(p)$.
Centrality and invariance of $\psi$ imply that the latter action fixes
$i\circ\psi$. The lemma `genericFixed` of `LeviSeparation` then places
the full fixed subgroup at $j(\psi(t)p)$ inside $i(M)$ outside a finite
exceptional set. Here one uses finite geometric outer order on the
ambient side. The argument controls all components of the subgroup.

Central translation leaves the Levi adjoint automorphism unchanged, so
`translate` gives a strongly regular Levi point at each parameter.
`ambientSemisimple` extends its invariant Borel pair over the algebraic
closure by `extendPair`. The torus maps into $G$ by the Levi inclusion
and the Borel extends by the unipotent radical. The two action squares
supply invariance. For each nonexceptional parameter, `ambientRegular`
uses `leviSquare` and monicity of the Levi inclusion to identify the
ambient fixed subgroup functor with the image of the Levi fixed subgroup
functor on every test scheme. The same model, with its inclusion composed
with the Levi inclusion, therefore supplies commutativity and a toral
identity component in the ambient group.
