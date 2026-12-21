# Twisted standard parabolics, signs and cutoffs on split SL₂

This module states checks of the interfaces of [Based](Based.md) and [Cutoff](Cutoff.md) on split SL₂, over an arbitrary field $F$; $F=\mathbb Q$ is a special case. The checks are collected in `SingleRootTable` of [SingleRoot](SingleRoot.md). The upper triangular form of the minimal standard parabolic is stated separately in [SpecialLinearTwoBorelStatement](SpecialLinearTwoBorelStatement.md). The module states these facts and does not prove them.

`SpecialLinearTwoStatement` takes `SpecialLinear.groupScheme (Fin 2)` with the torus `SpecialLinear.FinSucc.diagonalTorus 1`, $\tau\mapsto\mathrm{diag}(\tau,\tau^{-1})$. The cocharacter is `GeneralLinear.cocharacterOfWeights F (fun _ => 1)` of the rank one split torus, so the composite is $t\mapsto \mathrm{diag}(t,t^{-1})$. It asserts that the torus is maximal split, that the cocharacter is generic, and that `SingleRootTable` holds, with `SpecialLinear.isConnectedReductive F (Fin 2) 0`. The simple root in the table is `SpecialLinear.FinSucc.rootChar 1 F 0 1`, the character $\tau^2$ of the upper right root group. It pairs to $2$ with the cocharacter.

## Specialization to ℚ

The statement quantifies over a field `F : Type u`. Since `ℚ : Type`, a proof `h : SpecialLinearTwoStatement.{0}` gives `h ℚ`, the maximal split torus, the genericity of the cocharacter and `SingleRootTable` for split SL₂ over $\mathbb Q$ with base ring `CommRingCat.of ℚ`.

## Sources

The twisted standard parabolics, the orbit index and the cutoff follow the rational class sum of Labesse–Waldspurger, `labesse-waldspurger-2012-friday-morning-seminar`, `1204.2888.tex` SHA-256 `05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`, ch. 2 lines 4495–4576 and ch. 3 lines 5643–5665, as in [CutoffStatement](CutoffStatement.md). This case is a direct computation from those definitions and is not quoted from a source.
