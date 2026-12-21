# The minimal standard parabolic of split SL₂

This module states the shape of the minimal standard parabolic of split SL₂ over an arbitrary field $F$, for the torus and cocharacter of [SpecialLinearTwoStatement](SpecialLinearTwoStatement.md). The torus is `SpecialLinear.FinSucc.diagonalTorus 1`, $\tau\mapsto\mathrm{diag}(\tau,\tau^{-1})$, and the cocharacter is `GeneralLinear.cocharacterOfWeights F (fun _ => 1)`, so the composite is $t\mapsto\mathrm{diag}(t,t^{-1})$. The module states this fact and does not prove it.

`SpecialLinearTwoBorelStatement` asserts that, for the same torus and cocharacter, on every test scheme a point lies in `standardParabolic i ν ∅` exactly when the lower left entry of its matrix under `SpecialLinear.pointsEquiv` vanishes, that is, the minimal standard parabolic is the upper triangular Borel subgroup.

Mathematically, `standardParabolic i ν ∅` is the dynamic parabolic of the composite cocharacter (`StandardParabolicEndpointsStatement`). Conjugation by $\mathrm{diag}(t,t^{-1})$ multiplies the upper right entry by $t^2$ and the lower left entry by $t^{-2}$. The upper right root, `SpecialLinear.FinSucc.rootChar 1 F 0 1`, pairs to $2$ with the cocharacter. The convention matches GL₂. There `Aubert.General.RationalPointFamily.GL.upperCocharacter F 2` ($t\mapsto\mathrm{diag}(1,t^{-1})$) pairs positively with $e_0-e_1$. `Global.GeneralLinearStandardFamily.blockStructure` identifies its minimal standard parabolic with the upper triangular subgroup.

## Specialization to ℚ

The statement quantifies over a field `F : Type u`. Since `ℚ : Type`, a proof `h : SpecialLinearTwoBorelStatement.{0}` gives `h ℚ`, the description of the minimal standard parabolic of split SL₂ over $\mathbb Q$ on every test scheme over `Spec (CommRingCat.of ℚ)`.

## Sources

This is a direct computation of `standardParabolic` for the simplest split semisimple group and is not quoted from a source.
