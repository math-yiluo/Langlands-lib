# Twisted standard parabolics, signs and cutoffs on split GL₂

This module states checks of the interfaces of [Based](Based.md) and [Cutoff](Cutoff.md) on split GL₂, over an arbitrary field $F$; $F=\mathbb Q$ is a special case. The checks are the standard parabolics, the orbit index of the twisted standard parabolics, the signs $(-1)^{\dim \mathfrak a_{\tilde P}^{\tilde G}}$ and the strict dual cone cutoff `tauHat`, collected in `SingleRootTable` of [SingleRoot](SingleRoot.md). The module states these facts and does not prove them.

`GeneralLinearTwoStatement` takes `GeneralLinear.groupScheme (Fin 2)` with the diagonal torus `GeneralLinear.diagonalTorus`, the cocharacter `Aubert.General.RationalPointFamily.GL.upperCocharacter F 2` ($t\mapsto \mathrm{diag}(1,t^{-1})$) and the simple root `GeneralLinear.simpleRootCharacter F 0` ($e_0-e_1$). It asserts `SingleRootTable` for these data, with the Library's proofs `isConnectedReductive_generalLinear` and `GeneralLinear.isMaximalSplitTorus_diagonalTorus`. It also asserts that on every test scheme $S$ a point lies in `standardParabolic i ν ∅` exactly when the lower left entry of its matrix under `GeneralLinear.pointsEquiv` vanishes. So the minimal standard parabolic is the upper triangular Borel subgroup. The Library identifies standard parabolics of block shapes with block upper triangular subgroups in `Global.GeneralLinearStandardFamily.blockStructure`.

## Specialization to ℚ

The statement quantifies over a field `F : Type u`. Since `ℚ : Type`, a proof `h : GeneralLinearTwoStatement.{0}` gives `h ℚ`, the same conclusions for split GL₂ over $\mathbb Q$ with base ring `CommRingCat.of ℚ`; for instance `(h ℚ).1` is `SingleRootTable` for `upperCocharacter ℚ 2` and `simpleRootCharacter ℚ 0`.

## Sources

The twisted standard parabolics, the orbit index and the cutoff follow the rational class sum of Labesse–Waldspurger, `labesse-waldspurger-2012-friday-morning-seminar`, `1204.2888.tex` SHA-256 `05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`, ch. 2 lines 4495–4576 and ch. 3 lines 5643–5665, as in [CutoffStatement](CutoffStatement.md). This case is a direct computation from those definitions and is not quoted from a source.
