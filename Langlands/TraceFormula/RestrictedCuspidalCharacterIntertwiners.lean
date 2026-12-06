import Langlands.Representation.Twist.SmoothProof
import Langlands.Representation.Twist.SubquotientProof
import Langlands.TraceFormula.GroupSchemeCuspidalRestrictedTraceFactorizationProof
import Langlands.TraceFormula.RestrictedCuspidalTraceFactors

/-! # Local character intertwiners on a fixed cuspidal summand -/

noncomputable section

universe u uG uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula

section Normalization

variable {Gv : Type uG} [Group Gv] {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ Gv V) (weight : Gv →* Circle)

private theorem exists_normalizedCharacterIntertwiner
    (B : V ≃ₗ[ℂ] V) (hB : ∀ g x, ρ g (B x) = (weight g : ℂ) • B (ρ g x))
    (K : Subgroup Gv) (hKη : ∀ g ∈ K, weight g = 1) (hK : Module.finrank ℂ (fixedVectors ρ K) = 1) :
    ∃ A : V ≃ₗ[ℂ] V, (∀ g x, ρ g (A x) = (weight g : ℂ) • A (ρ g x)) ∧
      ∀ x ∈ fixedVectors ρ K, A x = x := by
  have : Nontrivial (fixedVectors ρ K) :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hK]; exact Nat.one_pos)
  obtain ⟨w, hw⟩ := exists_ne (0 : fixedVectors ρ K)
  have hw0 : w.val ≠ 0 := fun h => hw (Subtype.ext h)
  have hBw : B w.val ∈ fixedVectors ρ K := by
    refine (RestrictedTensor.mem_fixedVectors_iff (ρ := ρ)).mpr fun g hg => ?_
    rw [hB, hKη g hg, Circle.coe_one, one_smul]
    exact congrArg B ((RestrictedTensor.mem_fixedVectors_iff (ρ := ρ)).mp w.property g hg)
  obtain ⟨c, hc⟩ := RestrictedTensor.exists_smul_of_fixedLine hK w.property hw0 hBw
  have hc0 : c ≠ 0 := by
    intro h
    apply hw0
    apply B.injective
    rw [hc, h, zero_smul, map_zero]
  let A := B.trans (LinearEquiv.smulOfNeZero ℂ V c⁻¹ (inv_ne_zero hc0))
  have hA (x : V) : A x = c⁻¹ • B x := rfl
  refine ⟨A, fun g x => ?_, fun x hx => ?_⟩
  · rw [hA, map_smul, hB, hA]
    exact smul_comm c⁻¹ (weight g : ℂ) _
  · obtain ⟨d, rfl⟩ := RestrictedTensor.exists_smul_of_fixedLine hK w.property hw0 hx
    rw [hA, map_smul, hc, smul_comm c⁻¹ d, smul_smul c⁻¹ c w.val,
      inv_mul_cancel₀ hc0, one_smul]

end Normalization

section Cuspidal

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive G)
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I) (hc : IsCentral i)
  [(Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant]

set_option hygiene false in
local notation "Places" => Langlands.Global.FinitePlace F
set_option hygiene false in
local notation "Gv" p => PlaceGroupPoints F G (Sum.inr p)
set_option hygiene false in
local notation "S" => fullAEL2CuspidalSubmodule F G hPD hG T i hi I e hc
set_option hygiene false in
local notation "π" => fullAEL2CuspidalBoundedRightAction F G hPD hG T i hi I e hc

variable [∀ p : Places, MeasurableSpace (Gv p)] [∀ p : Places, BorelSpace (Gv p)]
  [∀ p : Places, LocallyCompactSpace (Gv p)] [∀ p : Places, TotallyDisconnectedSpace (Gv p)]
  (U : ∀ p : Places, OpenSubgroup (Gv p))
  (m : ∀ p : Places, Measure (Gv p)) [∀ p, (m p).IsHaarMeasure]
  (mInf : Measure (InfiniteAdelicGroupPoints F G))
  (ν : Measure (AdelicGroupPoints F G))
  (P : Submodule ℂ S) [CompleteSpace P]
  (C : RestrictedCuspidalTraceFactors F G hPD hG T i hi I e hc U m mInf ν P)
  (weight : ∀ p : Places, (Gv p) →* Circle)
  (J : S ≃ₗᵢ[ℂ] S) (hJP : ∀ x ∈ P, J x ∈ P)
  (hCov : ∀ p (g : Gv p) (x : S),
    (π) (ofPlace F G (.inr p) g) (J x) = (weight p g : ℂ) • J ((π) (ofPlace F G (.inr p) g) x))

set_option hygiene false in
local notation "χ" p => Circle.toUnits.comp (weight p)

include hJP hCov in
private theorem existsLocalCharacterIntertwiner (p : Places)
    (hopen : IsOpen ((χ p).ker : Set (Gv p))) :
    ∃ A : C.V p ≃ₗ[ℂ] C.V p, ∀ g x, C.ρ p g (A x) = (weight p g : ℂ) • A (C.ρ p g x) := by
  obtain ⟨j, hj0, hjP, hj⟩ := C.localOccurrence p
  let j' := J.toLinearEquiv.toLinearMap ∘ₗ j
  have hj'0 : j' ≠ 0 := by
    intro h
    apply hj0
    apply LinearMap.ext
    intro x
    rw [LinearMap.zero_apply]
    apply J.injective
    rw [map_zero]
    change j' x = 0
    simpa only [LinearMap.zero_apply] using DFunLike.congr_fun h x
  have hj'P : LinearMap.range j' ≤ P := by
    rintro _ ⟨x, rfl⟩
    exact hJP _ (hjP ⟨x, rfl⟩)
  have hj' (g : Gv p) (x : C.V p) :
      j' (twist (χ p) (C.ρ p) g x) = (π) (ofPlace F G (.inr p) g) (j' x) := by
    change J (j ((weight p g : ℂ) • C.ρ p g x)) =
      (π) (ofPlace F G (.inr p) g) (J (j x))
    rw [map_smul, map_smul, hj]
    exact (hCov p g (j x)).symm
  obtain ⟨A⟩ := C.localUniqueness p (C.V p) (twist (χ p) (C.ρ p))
    ((isSmooth_twist_iff (χ p) (C.ρ p) hopen).mpr (C.admissible p).1)
    ((isIrreducible_twist_iff (χ p) (C.ρ p)).mpr (C.irreducible p)) j' hj'0 hj'P hj'
  refine ⟨A.toLinearEquiv, fun g x => ?_⟩
  have hA := Representation.IntertwiningMap.isIntertwining
    (twist (χ p) (C.ρ p)) (C.ρ p) A.toIntertwiningMap g x
  change A.toLinearEquiv ((weight p g : ℂ) • C.ρ p g x) = C.ρ p g (A.toLinearEquiv x) at hA
  rw [map_smul] at hA
  exact hA.symm

/-- Local self-intertwiners of the smooth factors, normalized on integral fixed lines. -/
def RestrictedCuspidalCharacterIntertwinersStatement : Prop :=
  ∀ J : S ≃ₗᵢ[ℂ] S,
  (∀ x ∈ P, J x ∈ P) →
  (∀ p (g : Gv p) (x : S), (π) (ofPlace F G (.inr p) g) (J x) =
    (weight p g : ℂ) • J ((π) (ofPlace F G (.inr p) g) x)) →
  (∀ p, IsOpen ((χ p).ker : Set (Gv p))) →
  ∀ bad : Finset Places, C.exceptional ⊆ bad → (∀ p ∉ bad, ∀ g ∈ U p, weight p g = 1) →
    ∃ A : ∀ p, C.V p ≃ₗ[ℂ] C.V p,
      (∀ p g x, C.ρ p g (A p x) = (weight p g : ℂ) • A p (C.ρ p g x)) ∧
      ∀ p ∉ bad, ∀ x ∈ fixedVectors (C.ρ p) (U p).toSubgroup, A p x = x

theorem restrictedCuspidalCharacterIntertwiners :
    RestrictedCuspidalCharacterIntertwinersStatement F G hPD hG T i hi I e hc U m mInf ν P C weight := by
  classical
  intro J hJP hCov hopen bad hbad hη
  have h (p : Places) : ∃ A : C.V p ≃ₗ[ℂ] C.V p,
      (∀ g x, C.ρ p g (A x) = (weight p g : ℂ) • A (C.ρ p g x)) ∧
      (p ∉ bad → ∀ x ∈ fixedVectors (C.ρ p) (U p).toSubgroup, A x = x) := by
    obtain ⟨B, hB⟩ := existsLocalCharacterIntertwiner F G hPD hG T i hi I e hc U m mInf ν P C weight
      J hJP hCov p (hopen p)
    by_cases hp : p ∈ bad
    · exact ⟨B, hB, fun h => (h hp).elim⟩
    · obtain ⟨A, hA, hfix⟩ := exists_normalizedCharacterIntertwiner (C.ρ p) (weight p) B hB
        (U p).toSubgroup (hη p hp) (C.unitFixedLine p (fun h => hp (hbad h))).2
      exact ⟨A, hA, fun _ => hfix⟩
  choose A hA hfix using h
  exact ⟨A, hA, hfix⟩

end Cuspidal

end Langlands.TraceFormula
