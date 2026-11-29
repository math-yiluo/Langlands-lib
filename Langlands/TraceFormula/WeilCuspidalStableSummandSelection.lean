import Langlands.TraceFormula.WeilGeneralLinearCuspidalRealizationSummandProof
import Langlands.TraceFormula.WeilCuspidalRealizationTwistInvariant
import Langlands.TraceFormula.WeilGeneralLinearCuspidalMultiplicityOne
import Langlands.TraceFormula.UnitarySchurHilbertSumProof

/-! # The fixed Weil cuspidal summand of a stable operator realization -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj InnerProductSpace
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme
open Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.QuotientIntegration Langlands.Analysis

namespace Langlands.TraceFormula

open AdelicGroupAutomorphism WeilGeneralLinearCuspidalTransport

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 3300000

private theorem irreducible_mem_of_cuspidalHilbertSum
    {S M : Type u} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S] [Group M]
    (π : M →* (S →L[ℂ] S)) (hnorm : ∀ g x, ‖π g x‖ = ‖x‖)
    (A : Set (Submodule ℂ S)) [∀ P : A, CompleteSpace P.val]
    (hA : ∀ P ∈ A, IsIrreducibleClosedSummand π P)
    (hSum : IsHilbertSum ℂ (E := S) (fun P : A => P.val) (fun P : A => P.val.subtypeₗᵢ))
    (hOne : ∀ P Q, IsIrreducibleClosedSummand π P → IsIrreducibleClosedSummand π Q →
      ∀ (hP : ∀ g x, x ∈ P → π g x ∈ P) (U : P ≃ₗᵢ[ℂ] Q),
        (∀ g (x : P), (U ⟨π g x, hP g x x.2⟩ : S) = π g (U x)) → P = Q)
    (P : Submodule ℂ S) (hP : IsIrreducibleClosedSummand π P) : P ∈ A := by
  obtain ⟨Q, hQ, U, hU⟩ := unitarySchurHilbertSum.2 S M π hnorm A
    (fun Q hQ => ⟨(hA Q hQ).2.2.1, (hA Q hQ).2.2.2⟩) hSum
    P hP.1 hP.2.1 hP.2.2.1 hP.2.2.2
  rw [hOne P Q hP (hA Q hQ) hP.2.2.1 U hU]
  exact hQ

private theorem eq_summand_of_common_vector {S : Type u}
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]
    {A : Set (Submodule ℂ S)} [∀ P : A, CompleteSpace P.val]
    (hSum : IsHilbertSum ℂ (E := S) (fun P : A => P.val) (fun P : A => P.val.subtypeₗᵢ))
    {p q : A} {x : S} (hp : x ∈ p.val) (hq : x ∈ q.val) (hx : x ≠ 0) : p = q := by
  by_contra hne
  exact hx ((inner_self_eq_zero (𝕜 := ℂ)).mp (hSum.OrthogonalFamily hne ⟨x, hp⟩ ⟨x, hq⟩))

local instance (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance (K : Type u) [Field K] (n : ℕ) :
    Smooth (GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local notation "GLᵣ(" K ", " r ")" => GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "Wᵣ(" K ", " L ", " r ")" => weilGroup K L GLᵣ(K, r)

private theorem eq_of_isWeilFormClass
    (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (r : ℕ)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ Wᵣ(K, L, r))
    {x y : Lp ℂ 2 (positiveRationalQuotientHaarMeasure K Wᵣ(K, L, r) T i)}
    {f : Langlands.Automorphic.ContinuousRationalFunctions L (r + 1)}
    (hx : IsWeilFormClass K L r T i x f) (hy : IsWeilFormClass K L r T i y f) : x = y := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  have hab : a = b := by
    ext1 q
    exact Quotient.inductionOn q fun g => (ha g).trans (hb g).symm
  subst b
  exact Lp.ext (hxa.trans hyb.symm)

/-- A Galois-stable cuspidal realization that descends to the positive quotient
specifies a unique fixed member of any cuspidal Hilbert sum equipped with the
twist permutation. Its space is the closure of the actual automorphic classes. -/
def WeilCuspidalStableSummandSelectionStatement : Prop :=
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
    let π := fullAEL2CuspidalBoundedRightAction K W hPD hW T i hi I e hc
    let Γ := positiveRationalSubgroup K W T i
    let mQ := positiveRationalQuotientHaarMeasure K W T i
    ∀ σ : L ≃ₐ[K] L,
      let Θ := adelicAut K (unitGaloisAut K L GLᵣ(K, r) σ)
      ∀ (hΘ : ∀ g, Θ g ∈ Γ ↔ g ∈ Γ)
        (hΘμ : MeasurePreserving (quotientAutomorphism Γ Θ hΘ).symm mQ mQ)
        (R : CuspidalOperatorRealization L r),
        R.isoClass.IsGaloisStable σ →
        (∀ f : R.Space, ∃ h : C(PositiveRationalQuotient K W T i, ℂ),
          ∀ g : AdelicGroupPoints K W,
            h (LeftCosetSpace.mk Γ g) = Langlands.Automorphic.ContinuousRationalFunctions.evaluate L (r + 1)
              (R.realization.toContinuous f) (matrixPoint K L r g)) →
        ∀ (A : Set (Submodule ℂ S)) [∀ P : A, CompleteSpace P.val] (τ : A ≃ A),
          (∀ P ∈ A, IsIrreducibleClosedSummand π P) →
          IsHilbertSum ℂ (E := S) (fun P : A => P.val) (fun P : A => P.val.subtypeₗᵢ) →
          (∀ (P : A) (x : S), x ∈ P.val →
            ∃ y ∈ (τ P).val, (y : Lp ℂ 2 mQ) = twistOperator Γ Θ hΘ mQ hΘμ x.val) →
          ∃! P : A, τ P = P ∧ ∃ Ψ : R.Space →ₗ[ℂ] S,
            (∀ f, IsWeilFormClass K L r T i (Ψ f).val (R.realization.toContinuous f)) ∧
            (LinearMap.range Ψ).topologicalClosure = P.val

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme

set_option maxHeartbeats 3500000 in
/-- Recognize the cuspidal form classes by Schur's lemma and Weil cuspidal
multiplicity one, then apply orthogonality to a nonzero twisted vector. -/
theorem weilCuspidalStableSummandSelection : WeilCuspidalStableSummandSelectionStatement.{u} := by
  intro K _ _ L _ _ _ _ _ r hPD hW T i hi _ I _ e hc _ W S π Γ mQ σ Θ hΘ hΘμ R hStable hDesc
    A _ τ hA hSum hτ
  let : IsAffine W.X.left := by
    let : IsAffineHom W.X.hom := hW.isAffineHom
    exact isAffine_of_isAffineHom W.X.hom
  let : LocallyOfFiniteType W.X.hom := by
    let : Smooth W.X.hom := hW.smooth
    infer_instance
  obtain ⟨P, Ψ, hP, hForms, hClosure⟩ :=
    weilGeneralLinearCuspidalRealizationSummand K L r hPD hW T i hi I e hc R hDesc
  have hOne := weilGeneralLinearCuspidalMultiplicityOne K L r hPD hW T i hi I e hc
  have hnorm : ∀ g x, ‖π g x‖ = ‖x‖ :=
    norm_fullAEL2CuspidalBoundedRightAction K W hPD hW T i hi I e hc
  have hMem := irreducible_mem_of_cuspidalHilbertSum π hnorm A hA hSum hOne P hP
  let p : A := ⟨P, hMem⟩
  have hFix : τ p = p := by
    obtain ⟨x, hx, hx₀⟩ := (Submodule.ne_bot_iff P).mp hP.1
    obtain ⟨y, hy, hyeq⟩ := hτ p x hx
    obtain ⟨z, hz, hzeq⟩ := weilCuspidalRealizationTwistInvariant K L r hPD hW T i hi I e hc
      σ hΘ hΘμ R hStable P Ψ hForms hClosure x hx
    have hyz : y = z := Subtype.ext (hyeq.trans hzeq.symm)
    let α := (unitGaloisAut K L GLᵣ(K, r) σ).asIso
    obtain ⟨B, hB, _⟩ :=
      groupSchemeCuspidalTwistEquiv K W hPD hW T i hi I e hc α Θ (fun _ => rfl) hΘ hΘμ
    have hyB : y = B x := Subtype.ext (hyeq.trans (hB x).symm)
    have hy₀ : y ≠ 0 := by
      rw [hyB]
      intro hBx
      exact hx₀ (B.injective (hBx.trans (map_zero B).symm))
    exact eq_summand_of_common_vector hSum hy (hyz.symm ▸ hz) hy₀
  refine ⟨p, ⟨hFix, Ψ, hForms, hClosure⟩, ?_⟩
  rintro q ⟨_, Ξ, hForms', hClosure'⟩
  have hΨΞ : Ψ = Ξ := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    exact eq_of_isWeilFormClass K L r T i (hForms f) (hForms' f)
  have hC : (LinearMap.range Ξ).topologicalClosure = P := hΨΞ ▸ hClosure
  exact Subtype.ext (hClosure'.symm.trans hC)

end Langlands.TraceFormula
