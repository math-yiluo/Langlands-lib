import Langlands.Automorphic.LocalDeterminantCharacter
import Langlands.Automorphic.HeckeTwist.Admissibility
import Langlands.Global.Factors.RelativeWeilAssemblyCharacters
import Langlands.Global.HeckeCharacterFiniteOrder
import Langlands.Global.AdelicFunctoriality.CompletedTensorComparisonProof
import Langlands.BaseChange.TwistedCharacter.TwistRegularity

/-! # Local cancellation of a norm-trivial determinant twist -/

noncomputable section

universe uF uE uV uW

open MeasureTheory
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.HarmonicAnalysis
open Langlands.BaseChange
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Global.HeckeCharacter

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048
set_option maxHeartbeats 2200000

variable {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (χ : HeckeCharacter F) (hχ : χ.IsTrivialOnNorm E) (v : FinitePlace F)

local notation "Fᵥ" => v.adicCompletion F
local notation "Aᵥ" => v.adicCompletion F ⊗[F] E

include hχ in
/-- Triviality on the idelic norm implies triviality on the unit norm of the
completed tensor algebra at a finite base place. -/
theorem finiteComponent_tensorUnitNorm_eq_one (a : Aᵥˣ) :
    χ.finiteComponent v (Units.map (Algebra.norm Fᵥ : Aᵥ →* Fᵥ) a) = 1 := by
  classical
  let e : Aᵥ ≃ₐ[Fᵥ] (q : FinitePlacesAbove E v) → q.1.adicCompletion E :=
    AlgEquiv.ofBijective (finiteTensorMap (L := E) v) ((completedTensorComparison F E).1 v)
  let a₀ := Units.map e.toMonoidHom a
  let a₁ (q : FinitePlacesAbove E v) : (q.1.adicCompletion E)ˣ :=
    Units.map (Pi.evalRingHom (fun z : FinitePlacesAbove E v => z.1.adicCompletion E) q).toMonoidHom a₀
  have hn : Units.map (Algebra.norm Fᵥ : Aᵥ →* Fᵥ) a =
      ∏ q : FinitePlacesAbove E v, FiniteExtension.localUnitNorm v q.1 (a₁ q) := by
    apply Units.ext
    simp only [Units.coe_prod, FiniteExtension.localUnitNorm_val]
    change Algebra.norm Fᵥ (a : Aᵥ) =
      ∏ q : FinitePlacesAbove E v, Algebra.norm Fᵥ (e (a : Aᵥ) q)
    rw [← Algebra.norm_eq_of_algEquiv e (a : Aᵥ), norm_pi]
  rw [hn, map_prod]
  apply Finset.prod_eq_one
  intro q _
  have hlocal := hχ (NumberField.IdeleClassGroup.ofAdicCompletion
    (NumberField.RingOfIntegers E) E q.1 (a₁ q))
  rw [ideleClassNorm_ofAdicCompletion v q] at hlocal
  exact hlocal

include hχ in
/-- A norm-trivial Hecke character is trivial on the determinant of every local
matrix with determinant in the completed tensor norm image. -/
theorem finiteLocalDeterminant_eq_one_of_tensorNorm (n : ℕ) (g : FiniteLocalGL F n v)
    (hg : GeneralLinear.determinant g ∈ (Units.map (Algebra.norm Fᵥ : Aᵥ →* Fᵥ)).range) :
    χ.finiteLocalDeterminant n v g = 1 := by
  obtain ⟨a, ha⟩ := hg
  rw [χ.finiteLocalDeterminant_eq_finiteComponent_det, ← ha]
  exact χ.finiteComponent_tensorUnitNorm_eq_one hχ v a

end Langlands.Global.HeckeCharacter

namespace Langlands.TraceFormula

set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

variable {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (χ : HeckeCharacter F) (hχ : χ.IsTrivialOnNorm E) (n : ℕ) (v : FinitePlace F)

set_option hygiene false in
local notation "Gᵥ" => FiniteLocalGL F n v
set_option hygiene false in
local notation "χᵥ" => (χ.finiteLocalDeterminant n v).toMonoidHom

variable [MeasurableSpace Gᵥ] [BorelSpace Gᵥ] [T2Space Gᵥ] [LocallyCompactSpace Gᵥ]
  [TotallyDisconnectedSpace Gᵥ] (μ : Measure Gᵥ) [μ.IsHaarMeasure]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- On test functions supported on matrices whose determinants are tensor norms,
local admissible representations that differ by a norm-trivial determinant twist
have the same trace distribution. -/
def NormTrivialDeterminantTraceStatement (π : Representation ℂ Gᵥ V) (hπ : IsAdmissible π)
    (τ : Representation ℂ Gᵥ W) (hτ : IsAdmissible τ) : Prop :=
  χ.IsTrivialOnNorm E →
  Nonempty (τ.Equiv (twist χᵥ π)) →
    ∀ f : SchwartzBruhat Gᵥ,
      (∀ g : Gᵥ, f g ≠ 0 → GeneralLinear.determinant g ∈
        (Units.map (Algebra.norm (v.adicCompletion F) :
          v.adicCompletion F ⊗[F] E →* v.adicCompletion F)).range) →
      Character.distribution μ τ hτ f = Character.distribution μ π hπ f

theorem normTrivialDeterminantTrace (π : Representation ℂ Gᵥ V) (hπ : IsAdmissible π)
    (τ : Representation ℂ Gᵥ W) (hτ : IsAdmissible τ) :
    NormTrivialDeterminantTraceStatement (E := E) χ n v μ π hπ τ hτ := by
  rintro hχ ⟨a⟩ f hf
  let hχᵥ := χ.finiteLocalHeckeDeterminant_isOpen_ker n v
  have htw := (isAdmissible_twist_iff χᵥ π hχᵥ).mpr hπ
  have heq := Character.distribution_eq_of_equivariant μ τ hτ (twist χᵥ π) htw
    a.toLinearEquiv (Representation.IntertwiningMap.isIntertwining _ _ a.toIntertwiningMap)
  have hTest : characterMultiplyTest χᵥ hχᵥ f = f := by
    ext g
    by_cases hg : f g = 0
    · rw [characterMultiplyTest_apply, hg, mul_zero]
    · have hdet : χᵥ g = 1 := χ.finiteLocalDeterminant_eq_one_of_tensorNorm hχ v n g (hf g hg)
      rw [characterMultiplyTest_apply, hdet, Units.val_one, one_mul]
  rw [heq, ← twistedDistribution_one μ (twist χᵥ π) htw,
    twistedDistribution_twist_eq_comp μ π hπ 1 χᵥ hχᵥ htw, LinearMap.comp_apply, hTest,
    twistedDistribution_one]

end Langlands.TraceFormula
