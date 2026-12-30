import Langlands.Automorphic.GroupSchemeFullAEL2Integrated
import Langlands.Global.AdelicLocalInclusion
import Langlands.Global.FiniteAdelicGL.LocalFactor
import Langlands.GroupScheme.GeneralLinearPointTopology
import Langlands.GroupScheme.GeneralLinearSmoothProof
import Langlands.Representation.Twist.Definitions
import Langlands.Representation.Classification.Supercuspidal
import Langlands.Group.GL.UnramifiedCharacter
import Langlands.LocalField.PadicBridge

/-!
# Globalization of a supercuspidal representation of `GL_n`, unramified at all other finite places

This module states, without proof, a fixed-field variant of Arthur's Lemma 2.3.3.
Let `K` be a number field, `u` a finite place of `K`, and `τ` an
irreducible supercuspidal representation of `GL_n(F)`, where `F` is a `p`-adic field identified
with `K_u`. Then `τ`, up to an unramified twist, is the component at `u` of an irreducible
summand of the cuspidal spectrum of `GL_n` over `K`. That summand has a vector fixed by
`GL_n(𝒪_v)` at every finite place `v ≠ u`. Unlike the module
`Langlands.TraceFormula.GeneralLinearSupercuspidalGlobalizationStatement`, the statement allows
no auxiliary ramified place. The predicate `IsUnramifiedCuspidalGlobalization` names the global
datum: the summand `P` and an equivariant embedding of the local representation into it whose
image is fixed by `GL_n(𝒪_v)` at all finite places `v ≠ u`.

Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, Lemma 2.3.3 (p. 84), permits a simultaneous choice of field and place. Shahidi's
Proposition 5.1 (1990, p. 300) also gives an existential conclusion. The adaptation of
its proof (pp. 300–302) to a fixed pair for `GL_n` and the unramified twist are explained in
`GeneralLinearSupercuspidalUnramifiedGlobalizationStatement.md`.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj Langlands.PadicField.CanonicalLocalField
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula

local instance generalLinearUnramifiedGlobalizationIsAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance generalLinearUnramifiedGlobalizationSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

set_option hygiene false in
/-- The `GL_n` group scheme over `K`, for the bound variables `K` and `n`. -/
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

/-- **Cuspidal globalization datum for `GL_n`.** Let `K` be a number field and `GL_n` the general
linear group scheme over `K`, with group data as in the Library's cuspidal spectrum
`S = L²_cusp([GL_n])` and its right action `πc` of `GL_n(𝔸_K)`. Let `u` be a finite place of
`K`, `F` a `p`-adic field with a ring isomorphism `eu : F ≃ K_u`, and `ρ` a representation of
`GL_n(F)` on `W`. Write `incl_u : GL_n(F) → GL_n(𝔸_K)` for `eu` applied to the matrix entries
followed by the inclusion at `u`, and `incl v : GL_n(K_v) → GL_n(𝔸_K)` for the inclusion at a
finite place `v`. A submodule `P` of `S` with a linear map `Tu : W → P` is a *cuspidal
globalization of `ρ` at `u`, unramified at the other finite places*, when

1. `P` is closed, nonzero and `πc`-invariant, and every closed `πc`-invariant `Q ≤ P` is `⊥` or
   `P`;
2. `Tu` is nonzero and `Tu (ρ g y) = πc (incl_u g) (Tu y)`;
3. every vector `Tu y` is fixed by `incl v (GL_n(𝒪_v))`, for every finite place `v ≠ u`. -/
def IsUnramifiedCuspidalGlobalization (K : Type u) [Field K] [NumberField K] (n : ℕ)
    (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive GLₙ)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ GLₙ)
    (hi : Function.Injective (characterRestrict i))
    [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I]
    (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
    [(Measure.haar : Measure (normOneSubgroup K GLₙ)).IsMulRightInvariant]
    (u : Langlands.Global.FinitePlace K) {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (eu : F.Carrier ≃+* placeCompletion K (.inr u))
    {W : Type w} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (GeneralLinear n F.Carrier) W)
    (P : Submodule ℂ (fullAEL2CuspidalSubmodule K GLₙ hPD hG T i hi I e hc))
    (Tu : W →ₗ[ℂ] P) : Prop :=
  let S := fullAEL2CuspidalSubmodule K GLₙ hPD hG T i hi I e hc
  let πc := fullAEL2CuspidalBoundedRightAction K GLₙ hPD hG T i hi I e hc
  let inclu : GeneralLinear n F.Carrier →* AdelicGroupPoints K GLₙ :=
    (ofPlace K GLₙ (.inr u)).comp
      ((GroupScheme.GeneralLinear.affinePointsHomeomorph (Fin n) (CommRingCat.of K)
        (placeCompletion K (.inr u))).symm.toMulEquiv.toMonoidHom.comp
          (Matrix.GeneralLinearGroup.map eu.toRingHom))
  let incl : ∀ v : Langlands.Global.FinitePlace K,
      GeneralLinear n (v.adicCompletion K) →* AdelicGroupPoints K GLₙ := fun v =>
    (ofPlace K GLₙ (.inr v)).comp
      (GroupScheme.GeneralLinear.affinePointsHomeomorph (Fin n) (CommRingCat.of K)
        (placeCompletion K (.inr v))).symm.toMulEquiv.toMonoidHom
  IsClosed (P : Set S) ∧ P ≠ ⊥ ∧
    (∀ (a : AdelicGroupPoints K GLₙ), ∀ x ∈ P, πc a x ∈ P) ∧
    (∀ Q : Submodule ℂ S, Q ≤ P → IsClosed (Q : Set S) →
      (∀ (a : AdelicGroupPoints K GLₙ), ∀ x ∈ Q, πc a x ∈ Q) → Q = ⊥ ∨ Q = P) ∧
    Tu ≠ 0 ∧
    (∀ (g : GeneralLinear n F.Carrier) (y : W), (Tu (ρ g y) : S) = πc (inclu g) (Tu y)) ∧
    ∀ (y : W) (v : Langlands.Global.FinitePlace K), v ≠ u →
      ∀ k ∈ FiniteAdelicGL.localIntegral K n v, πc (incl v k) (Tu y) = Tu y

/-- **Globalization of a supercuspidal representation of `GL_n` unramified outside one finite
place (fixed-field variant of Arthur, Lemma 2.3.3).** Let `K` be a number field and `GL_n` the general linear group
scheme over `K`, with group data as in the Library's cuspidal spectrum `S = L²_cusp([GL_n])` and
its right action `πc` of `GL_n(𝔸_K)`. Let `u` be a finite place of `K`, `F` a `p`-adic field and
`eu : F ≃ K_u` a ring isomorphism that is a homeomorphism. Let `τ` be an irreducible
supercuspidal representation of `GL_n(F)` on `W`. Then there are an unramified character `χ` of
`Fˣ`, a submodule `P` of `S` and a linear map `Tu : W → P` forming a cuspidal globalization of
`ρ = τ ⊗ (χ ∘ det)` at `u`, unramified at the other finite places
(`IsUnramifiedCuspidalGlobalization`): `P` is an irreducible closed invariant subspace, `Tu` is
nonzero and `GL_n(F)`-equivariant from `ρ` through `GL_n(F) ≃ GL_n(K_u)`, and the image of `Tu`
is fixed by `GL_n(𝒪_v)` at every finite place `v ≠ u`. -/
def GeneralLinearSupercuspidalUnramifiedGlobalizationStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ)
    (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive GLₙ)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ GLₙ)
    (hi : Function.Injective (characterRestrict i))
    [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I]
    (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
    [(Measure.haar : Measure (normOneSubgroup K GLₙ)).IsMulRightInvariant]
    (u : Langlands.Global.FinitePlace K) (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p)
    (eu : F.Carrier ≃+* placeCompletion K (.inr u)) (_heu : Continuous eu)
    (_heu' : Continuous eu.symm)
    (W : Type w) [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ (GeneralLinear n F.Carrier) W),
    τ.IsIrreducible → GeneralLinear.IsSupercuspidal τ →
    ∃ χ : F.Carrierˣ →* ℂˣ, F.canonicalTopologicalData.IsUnramifiedCharacter χ ∧
      ∃ (P : Submodule ℂ (fullAEL2CuspidalSubmodule K GLₙ hPD hG T i hi I e hc))
        (Tu : W →ₗ[ℂ] P),
        IsUnramifiedCuspidalGlobalization K n hPD hG T i hi I e hc u F eu
          (Langlands.twist (χ.comp GeneralLinear.determinant) τ) P Tu

end Langlands.TraceFormula
