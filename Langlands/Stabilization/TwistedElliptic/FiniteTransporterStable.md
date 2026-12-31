# Neutralizing the changed stable equation

Start with a solution of the two defect equations in
[ObstructionClass](ObstructionClass.md). For a cycle $(e,u,v)$ and
the stable torus correction $r$, the new stable torus cochain is $sr$ and
the desired degree-two cochain is $de$. Here the cycle is trivial at all
infinite places. The abbreviations `cycleTwo` and `cycleOne` express $e$
and $u$ as cochains with values in geometric adelic points of $S_{\rm sc}$
and $T_{\rm sc}$, respectively.

`stable_atInfinity` chooses a lifted conjugation for $sr$ and compares it
with the original one using `lifted_atInfinity`. The corrections $r$ and
$e$ restrict to the identity at every infinite place. Consequently the old
simply connected cochain $k$ solves the changed equation after each such
restriction.

`change_stable` applies [AdelicToralNeutralization](AdelicToralNeutralization.md)
under its stated hypothesis. The group is the simply connected stable cover,
the torus is $S_{\rm sc}$, and the subgroup functor is the image of the
enlarged stable group. The geometric frame supplies kernel centrality,
image membership and toral lifts. The cocycle law for $de$ follows by
multiplying the laws for $d$ and $e$. The relation modulo the centralizer
is `stable_compatibility` from [FiniteTransporterAlgebra](FiniteTransporterAlgebra.md).
The resulting cochain $k'$ has the prescribed infinite components.
