import Langlands.TraceFormula.WeilGeneralLinearCuspidalTransport
import Langlands.TraceFormula.GeneralLinearWeilAdelicTwistProof
import Langlands.TraceFormula.GroupSchemeCuspidalTwistEquiv
import Langlands.Automorphic.CuspidalOperatorMultiplicityOneProof
import Langlands.Automorphic.OperatorArithmeticTransportClasses

/-! # Preservation of Weil cuspidal form classes under a Galois twist -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.QuotientIntegration

namespace Langlands.TraceFormula

open AdelicGroupAutomorphism WeilGeneralLinearCuspidalTransport
open AdelicGLTransport

local instance (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance (K : Type u) [Field K] (n : ℕ) :
    Smooth (GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local notation "GLᵣ(" K ", " r ")" =>
  GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)

local notation "Wᵣ(" K ", " L ", " r ")" => weilGroup K L GLᵣ(K, r)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
/-- The ambient pullback preserves the closed span of the classes of a Galois
stable cuspidal realization over the upper field. -/
def WeilCuspidalRealizationTwistInvariantStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [CompactSpace (AdeleQuotient L)] (r : ℕ)
    (hPD : ParabolicDynamicStatement.{u}) (hW : IsConnectedReductive Wᵣ(K, L, r))
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ Wᵣ(K, L, r))
    (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I]
    (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
    [(Measure.haar : Measure (normOneSubgroup K Wᵣ(K, L, r))).IsMulRightInvariant],
    let W := Wᵣ(K, L, r)
    let S := fullAEL2CuspidalSubmodule K W hPD hW T i hi I e hc
    let Γ := positiveRationalSubgroup K W T i
    let mQ := positiveRationalQuotientHaarMeasure K W T i
    ∀ σ : L ≃ₐ[K] L,
      let Θ := adelicAut K (unitGaloisAut K L GLᵣ(K, r) σ)
      ∀ (hΘ : ∀ g, Θ g ∈ Γ ↔ g ∈ Γ)
        (hΘμ : MeasurePreserving (quotientAutomorphism Γ Θ hΘ).symm mQ mQ)
        (R : CuspidalOperatorRealization L r),
        R.isoClass.IsGaloisStable σ →
        ∀ (P : Submodule ℂ S) (Ψ : R.Space →ₗ[ℂ] S),
          (∀ f, IsWeilFormClass K L r T i (Ψ f).val (R.realization.toContinuous f)) →
          (LinearMap.range Ψ).topologicalClosure = P →
          ∀ x ∈ P, ∃ y ∈ P, (y : S).val = twistOperator Γ Θ hΘ mQ hΘμ (x : S).val

private theorem exists_sameForm
    {L : Type u} [Field L] [NumberField L] [CompactSpace (AdeleQuotient L)] {n : ℕ}
    (R' R : OperatorRealization L n) (h : R' = R) (f : R'.Space) :
    ∃ g : R.Space, R.toContinuous g = R'.toContinuous f := by
  subst R
  exact ⟨f, rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem matrixPoint_twist_symm
    (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (r : ℕ) (σ : L ≃ₐ[K] L)
    (g : AdelicGroupPoints K Wᵣ(K, L, r)) :
    matrixPoint K L r ((adelicAut K (unitGaloisAut K L GLᵣ(K, r) σ)).symm g) =
      adelicEquiv (r + 1) σ.toRingEquiv.symm (matrixPoint K L r g) := by
  let Θ := adelicAut K (unitGaloisAut K L GLᵣ(K, r) σ)
  have h := (generalLinearWeilAdelicTwist K L (r + 1)).2.1 σ (Θ.symm g)
  change matrixPoint K L r (Θ (Θ.symm g)) =
    adelicEquiv (r + 1) σ.toRingEquiv (matrixPoint K L r (Θ.symm g)) at h
  rw [Θ.apply_symm_apply] at h
  change matrixPoint K L r (Θ.symm g) = _
  rw [h, ← ContinuousMulEquiv.trans_apply, ← adelicEquiv_trans, RingEquiv.self_trans_symm,
    adelicEquiv_refl]
  rfl

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4800000 in
set_option backward.isDefEq.respectTransparency false in
theorem weilCuspidalRealizationTwistInvariant :
    WeilCuspidalRealizationTwistInvariantStatement.{u} := by
  intro K _ _ L _ _ _ _ _ r hPD hW T i hi _ I _ e hc _ W S Γ mQ σ Θ hΘ hΘμ R hStable P Ψ
    hForms hClosure
  let : IsAffine W.X.left := by
    let : IsAffineHom W.X.hom := hW.isAffineHom
    exact isAffine_of_isAffineHom W.X.hom
  let : LocallyOfFiniteType W.X.hom := by
    let : Smooth W.X.hom := hW.smooth
    infer_instance
  let α := (unitGaloisAut K L GLᵣ(K, r) σ).asIso
  obtain ⟨U, hU, _⟩ :=
    groupSchemeCuspidalTwistEquiv K W hPD hW T i hi I e hc α Θ (fun _ => rfl) hΘ hΘμ
  let R' := R.arithmeticComap σ.toRingEquiv.symm
  have hClass : R'.isoClass = R.isoClass :=
    (CuspidalOperatorRealization.IsoClass.isGaloisStable_iff σ _).mp hStable
  have hReal := cuspidalOperatorMultiplicityOne L r R' R
    ((R'.isoClass_eq_iff R).mp hClass)
  let q := quotientAutomorphism Γ Θ hΘ
  have hRange (f : R.Space) : U (Ψ f) ∈ LinearMap.range Ψ := by
    let f' : R'.Space := R.realization.arithmeticComapEquiv σ.toRingEquiv.symm f
    obtain ⟨z, hz⟩ := exists_sameForm R'.realization R.realization hReal f'
    obtain ⟨F₀, hF₀, hAe₀⟩ := hForms f
    obtain ⟨F₁, hF₁, hAe₁⟩ := hForms z
    have hpoint (x : PositiveRationalQuotient K W T i) : F₀ (q.symm x) = F₁ x := by
      refine Quotient.inductionOn x fun g => ?_
      change F₀ (LeftCosetSpace.mk Γ (Θ.symm g)) = F₁ (LeftCosetSpace.mk Γ g)
      have key₀ := hF₀ (Θ.symm g)
      have key₁ := hF₁ g
      change F₀ (LeftCosetSpace.mk Γ (Θ.symm g)) =
        ContinuousRationalFunctions.evaluate L (r + 1) (R.realization.toContinuous f)
          (matrixPoint K L r (Θ.symm g)) at key₀
      change F₁ (LeftCosetSpace.mk Γ g) =
        ContinuousRationalFunctions.evaluate L (r + 1) (R.realization.toContinuous z)
          (matrixPoint K L r g) at key₁
      rw [key₀, key₁, hz, matrixPoint_twist_symm]
      exact (R.realization.evaluate_arithmeticComapEquiv σ.toRingEquiv.symm f
        (matrixPoint K L r g)).symm
    have hAe : ((U (Ψ f)).val : PositiveRationalQuotient K W T i → ℂ) =ᵐ[mQ] F₁ := by
      rw [hU]
      have hAlong : (fun x => (Ψ f).val (q.symm x)) =ᵐ[mQ] fun x => F₀ (q.symm x) :=
        hΘμ.quasiMeasurePreserving.ae hAe₀
      exact (twistOperator_coeFn Γ Θ hΘ mQ hΘμ (Ψ f).val).trans
        (hAlong.trans (Filter.Eventually.of_forall hpoint))
    refine ⟨z, ?_⟩
    apply Subtype.ext
    exact Lp.ext (hAe₁.trans hAe.symm)
  have hclosed : IsClosed (P : Set S) := by
    rw [← hClosure]
    exact isClosed_closure
  have hsub : (LinearMap.range Ψ : Set S) ⊆ U ⁻¹' (P : Set S) := by
    rintro _ ⟨f, rfl⟩
    change U (Ψ f) ∈ P
    rw [← hClosure]
    exact Submodule.le_topologicalClosure _ (hRange f)
  have hcl := closure_minimal hsub (hclosed.preimage U.continuous)
  intro x hx
  refine ⟨U x, hcl ?_, hU x⟩
  change x ∈ (LinearMap.range Ψ).topologicalClosure
  rwa [hClosure]

end Langlands.TraceFormula
