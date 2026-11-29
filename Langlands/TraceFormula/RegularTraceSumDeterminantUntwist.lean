import Langlands.BaseChange.CyclicAlgebraDeterminant
import Langlands.BaseChange.SigmaLiftNormTwist
import Langlands.BaseChange.TwistedCharacter.TwistRegularity

/-! # Removing determinant norm twists from a regular trace sum -/

noncomputable section

namespace Langlands.TraceFormula

open MeasureTheory
open Langlands.BaseChange Langlands.HarmonicAnalysis GeneralLinear

universe uF uE uV uW uJ

private theorem multiplyInverseTest_cancel {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →* ℂˣ)
    (hχ : IsOpen (χ.ker : Set G)) (f : SchwartzBruhat G) :
    characterMultiplyTest χ hχ (characterMultiplyTest χ⁻¹ (isOpen_ker_inv hχ) f) = f := by
  ext g
  simp only [characterMultiplyTest_apply, MonoidHom.inv_apply, ← mul_assoc, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, one_mul]

/-- Compatible determinant twists can be removed from a finite local trace
sum on regular norm-determinant pairs, retaining the measures and coefficients. -/
def RegularTraceSumDeterminantUntwistStatement : Prop :=
  ∀ (F : Type uF) [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    (E : Type uE) [CommRing E] [Algebra F E] [Module.Finite F E]
    [TopologicalSpace E] [IsTopologicalRing E]
    (n l : ℕ) (σ : E ≃ₐ[F] E), IsCyclicAlgebra σ l →
    ∀ [T2Space (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
      [TotallyDisconnectedSpace (GeneralLinear n F)]
      [T2Space (GeneralLinear n E)] [LocallyCompactSpace (GeneralLinear n E)]
      [TotallyDisconnectedSpace (GeneralLinear n E)]
      [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
      [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]
      (J : Type uJ) [Fintype J] (V : J → Type uV) [∀ j, AddCommGroup (V j)]
      [∀ j, Module ℂ (V j)] (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (π : ∀ j, Representation ℂ (GeneralLinear n F) (V j))
      (τ : Representation ℂ (GeneralLinear n E) W)
      (hπ : ∀ j, IsAdmissible (π j)) (hτ : IsAdmissible τ)
      (ω : Fˣ →* ℂˣ),
      let χF := ω.comp (determinant (n := n))
      let χE := (ω.comp (Units.map (Algebra.norm F : E →* F))).comp (determinant (n := n))
      IsOpen (χF.ker : Set (GeneralLinear n F)) →
      IsOpen (χE.ker : Set (GeneralLinear n E)) →
      ∀ (hπχ : ∀ j, IsAdmissible (twist χF (π j))) (hτχ : IsAdmissible (twist χE τ))
        (Aχ : SigmaIntertwiner σ n (twist χE τ)) (a : J → ℂ)
        (μF : Measure (GeneralLinear n F)) [μF.IsHaarMeasure]
        (μE : Measure (GeneralLinear n E)) [μE.IsHaarMeasure],
        let X := {x : SchwartzBruhat (GeneralLinear n E) × SchwartzBruhat (GeneralLinear n F) //
          AreConcordant σ l μF μE x.1 x.2 ∧
          IsSigmaRegularSupported σ l (x.1 : GeneralLinear n E → ℂ) ∧
          IsRegularSupported (x.2 : GeneralLinear n F → ℂ) ∧
          ∀ g : GeneralLinear n F, x.2 g ≠ 0 →
            GeneralLinear.determinant g ∈ (Units.map (Algebra.norm F : E →* F)).range}
        (∀ x : X, twistedDistribution μE (twist χE τ) hτχ Aχ.toLinearMap x.val.1 =
          ∑ j, a j * Character.distribution μF (twist χF (π j)) (hπχ j) x.val.2) →
        ∃ A : SigmaIntertwiner σ n τ,
          ∀ x : X, twistedDistribution μE τ hτ A.toLinearMap x.val.1 =
            ∑ j, a j * Character.distribution μF (π j) (hπ j) x.val.2

set_option maxHeartbeats 800000 in
/-- Multiply a matched pair by inverse character weights and apply trace
transport to the twisted term and each ordinary term. -/
theorem regularTraceSumDeterminantUntwist :
    RegularTraceSumDeterminantUntwistStatement.{uF, uE, uV, uW, uJ} := by
  intro F _ _ _ E _ _ _ _ _ n l σ hcyc _ _ _ _ _ _ _ _ _ _
    J _ V _ _ W _ _ π τ hπ hτ ω χF χE hF hE hπχ hτχ Aχ a μF _ μE _ X hid
  have hstable (g : GeneralLinear n E) : χE (entrywiseAut σ n g) = χE g := by
    apply congrArg ω
    change Units.map (Algebra.norm F : E →* F)
      (determinant (Matrix.GeneralLinearGroup.map σ.toRingHom g)) = _
    rw [Matrix.GeneralLinearGroup.map_det]
    exact Units.ext (Algebra.norm_eq_of_algEquiv σ (determinant g : E))
  have hassociated {δ : GeneralLinear n E} {γ : GeneralLinear n F}
      (h : IsNormAssociated σ l δ γ) : χE δ = χF γ :=
    congrArg ω (h.norm_determinant_units_eq hcyc)
  let A : SigmaIntertwiner σ n τ := Representation.Equiv.mk Aχ.toLinearEquiv fun g => by
    apply LinearMap.ext
    intro x
    have h := LinearMap.congr_fun (Aχ.comp_apply_eq g) x
    change Aχ.toLinearEquiv ((χE g : ℂ) • τ g x) =
      (χE (entrywiseAut σ n g) : ℂ) • τ (entrywiseAut σ n g) (Aχ.toLinearEquiv x) at h
    rw [map_smul, hstable] at h
    have hcancel := congrArg (fun y : W => (↑((χE g)⁻¹) : ℂ) • y) h
    change Aχ.toLinearEquiv (τ g x) = τ (entrywiseAut σ n g) (Aχ.toLinearEquiv x)
    simpa only [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] using hcancel
  refine ⟨A, fun x => ?_⟩
  let φ' := characterMultiplyTest χE⁻¹ (isOpen_ker_inv hE) x.val.1
  let f' := characterMultiplyTest χF⁻¹ (isOpen_ker_inv hF) x.val.2
  have hcon : AreConcordant σ l μF μE φ' f' :=
    x.property.1.mul_characters χF⁻¹ χE⁻¹ (fun g => congrArg Inv.inv (hstable g))
      (fun _ _ h => congrArg Inv.inv (hassociated h))
  let y : X := ⟨⟨φ', f'⟩, hcon,
    fun g hg => x.property.2.1 g (right_ne_zero_of_mul hg),
    fun g hg => x.property.2.2.1 g (right_ne_zero_of_mul hg),
    fun g hg => x.property.2.2.2 g (right_ne_zero_of_mul hg)⟩
  have htwisted : twistedDistribution μE (twist χE τ) hτχ Aχ.toLinearMap φ' =
      twistedDistribution μE τ hτ A.toLinearMap x.val.1 := by
    rw [twistedDistribution_twist_eq_comp μE τ hτ Aχ.toLinearMap χE hE hτχ,
      LinearMap.comp_apply, multiplyInverseTest_cancel]
    rfl
  have hordinary (j : J) :
      Character.distribution μF (twist χF (π j)) (hπχ j) f' =
        Character.distribution μF (π j) (hπ j) x.val.2 := by
    rw [← twistedDistribution_one μF (twist χF (π j)) (hπχ j),
      twistedDistribution_twist_eq_comp μF (π j) (hπ j) 1 χF hF (hπχ j),
      LinearMap.comp_apply, multiplyInverseTest_cancel, twistedDistribution_one]
  have h := hid y
  change twistedDistribution μE (twist χE τ) hτχ Aχ.toLinearMap φ' =
    ∑ j, a j * Character.distribution μF (twist χF (π j)) (hπχ j) f' at h
  simpa only [htwisted, hordinary] using h

end Langlands.TraceFormula
