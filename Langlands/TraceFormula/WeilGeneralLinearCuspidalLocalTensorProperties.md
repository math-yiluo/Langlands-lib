# Topology and representation properties of the local Weil tensor

Module `Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTensorProperties`, namespace
`Langlands.TraceFormula`. It contains one public definition, two theorems and two private
definitions:

- `finiteTensorGLHomeomorph v n`;
- `finiteTensorGLHomeomorph_apply`;
- `weilLocalTensor_admissible_irreducible`.

## Setting

`L/K` is an extension of number fields and `v : Langlands.Global.FinitePlace K` a finite place
of `K` with completion `K_v`. The algebra `E_v = K_v ⊗_K L` carries a topology that is the
module topology over `K_v` (instance arguments
`[TopologicalSpace (K_v ⊗[K] L)] [IsModuleTopology K_v (K_v ⊗[K] L)]`), as in
`Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTensorTraceStatement`.
`FinitePlacesAbove L v` is the finite type of finite places `w` of `L` above `v`, and
`finiteTensorMap v : E_v →ₐ[K_v] ∏_{w | v} L_w` is the map `x ⊗ y ↦ (x y)_w`; it is bijective by
`(completedTensorComparison K L).1 v` (module
`Langlands.Global.AdelicFunctoriality.CompletedTensorComparisonProof`). For `w` above `v`, write
`h w` for its `w`-component, `Pi.evalRingHom _ w` composed with `finiteTensorMap v`.

## Statements

- `finiteTensorGLHomeomorph v n : GL_n(E_v) ≃ₜ* ∏_{w | v} GL_n(L_w)` is a continuous group
  isomorphism with continuous inverse, where each `L_w` has its completion topology and the
  product has the product topology.
- `finiteTensorGLHomeomorph_apply`: its `w`-component of `g` is
  `Matrix.GeneralLinearGroup.map (h w) g`, the matrix obtained by applying `h w` to every entry.
- `weilLocalTensor_admissible_irreducible`: let `ρ w` be a representation of `GL_n(L_w)` on a
  complex vector space `V w` for each `w` above `v`. If every `ρ w` is admissible and
  irreducible, then so is the representation
  `tensorPullbackRepresentation n h ρ` of `GL_n(E_v)` on `⨂_{w | v} V w`, that is
  `g ↦ ⨂_w ρ w (h w (g))`.

## Proof

The bijective algebra map `finiteTensorMap v` gives an algebra equivalence
`E_v ≃ ∏_{w | v} L_w`. Both sides carry the module topology over `K_v`: on `E_v` by assumption,
on each `L_w` because it is finite-dimensional over the nontrivially normed field `K_v`
(`isModuleTopologyOfFiniteDimensional`), and on the finite product by the product rule for
module topologies. The equivalence and its inverse are `K_v`-linear, hence continuous
(`IsModuleTopology.continuous_of_linearMap`). Applying them entrywise gives a homeomorphic
multiplicative equivalence of matrix rings (private `completedFiniteMatrixEquiv`). Taking
units, and then the equivalence `GL_n(∏_w L_w) ≃ₜ* ∏_w GL_n(L_w)` built from
`Matrix.piRingEquiv` and `ContinuousMulEquiv.piUnits` (private `generalLinearPiEquiv`), gives
`finiteTensorGLHomeomorph v n`. Its components are those of `h w` by unfolding
(`finiteTensorGLHomeomorph_apply`).

By `finiteTensorGLHomeomorph_apply`, `tensorPullbackRepresentation n h ρ` is the external
tensor product `FiniteTensor.external ρ` of the representations `ρ w` of the product group,
composed with `finiteTensorGLHomeomorph v n`. The external tensor product of finitely many
admissible representations is admissible (`FiniteTensor.isAdmissible_external`), and
admissibility is transported along the topological group isomorphism
(`isAdmissible_comp_continuousMulEquiv`). The external tensor product is irreducible
(`FiniteTensor.isIrreducible_external`) because every factor satisfies Schur's lemma: each
endomorphism commuting with an admissible irreducible `ρ w` is a scalar
(`admissibleSchur_scalarEndomorphism`). Irreducibility is preserved by pulling back along the
surjective group map (`CuspidalSupport.isIrreducible_comp_of_surjective`). Smoothness, which is
needed for local occurrence, is part of admissibility.

## Provenance

In Henniart–Lemaire, *Changement de base et induction automorphe pour GL_n en caractéristique
non nulle* (2011), the local factor of the spectral expansion at a place `v` of the base field is
an already grouped representation of `G(E_v)` (II.6.4, printed p. 120), where
`E_v = E ⊗_F F_v = ∏_{w | v} E_w` (II.6.1, printed p. 118). Describing that factor as the tensor
of given local components at the places `w | v` is not taken from the source; this module
proves the local properties of such a tensor. The irreducibility and admissibility of a tensor
product of irreducible admissible representations is Flath, *Decomposition of representations
into tensor products*, Proc. Sympos. Pure Math. 33, part 1 (1979), Theorem 1 and its proof,
printed pp. 179–180, stated for two factors; for finitely many factors it is the Library's
`FiniteTensor.isIrreducible_external` and `FiniteTensor.isAdmissible_external`.
This module transports those results to `GL_n(K_v ⊗_K L)` through the Library's completed
tensor comparison.

## Dependencies

- `Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTensorTraceStatement`:
  `tensorPullbackRepresentation`.
- `Langlands.Global.AdelicFunctoriality.CompletedTensorComparisonProof`: `finiteTensorMap`,
  `completedTensorComparison`.
- `Langlands.Representation.Tensor.FiniteProperties`: `FiniteTensor.isAdmissible_external`,
  `FiniteTensor.isIrreducible_external`; through it `Langlands.Representation.Tensor.Finite`:
  `FiniteTensor.external`.
- `Langlands.Representation.Smooth.Schur.Proof`: `admissibleSchur_scalarEndomorphism`.
- `Langlands.Representation.CuspidalSupport.GroupTransport`:
  `isAdmissible_comp_continuousMulEquiv`; `CuspidalSupport.isIrreducible_comp_of_surjective`
  (module `Langlands.Representation.CuspidalSupport.CuspidalTensorAssociationProof`).
- `Mathlib.Topology.Algebra.Group.Units`: `Units.mapContinuousMulEquiv`,
  `ContinuousMulEquiv.piUnits`.
