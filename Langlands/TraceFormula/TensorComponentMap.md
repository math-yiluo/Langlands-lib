# Component maps of the completed tensor algebra on matrix groups

Module `Langlands.TraceFormula.TensorComponentMap`, namespace `Langlands.TraceFormula`.

Let `F` and `E` be number fields with `E` an `F`-algebra, `v` a finite place of `F` and `w` a
place of `E` above `v` (`w : FinitePlacesAbove E v`). The canonical comparison
`finiteTensorMap v : F_v ⊗_F E → ∏_{q | v} E_q` of `Langlands.Global.AdelicFunctoriality`
sends `x ⊗ y` to the family `(x · y)_q` of products in the completions above `v`.

## Definition

`tensorComponentMap n v w : GeneralLinear n (F_v ⊗_F E) →* FiniteLocalGL E n w.1` applies to
every matrix entry the ring homomorphism `F_v ⊗_F E → E_w` obtained by composing
`finiteTensorMap v` with evaluation at the coordinate `w`
(`Matrix.GeneralLinearGroup.map`). It is the map from `GL_n(F_v ⊗_F E)` to the factor
`GL_n(E_w)` through which a local component of a presentation over `E` at `w` is viewed as a
representation of `GL_n(F_v ⊗_F E)`.

The definition is a direct construction from `finiteTensorMap` and involves no external source.
