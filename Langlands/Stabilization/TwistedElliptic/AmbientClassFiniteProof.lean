import Langlands.Stabilization.TwistedElliptic.EllipticIndexInputs
import Langlands.Stabilization.TwistedElliptic.ClassCochainBounds
import Langlands.Stabilization.TwistedElliptic.ResolutionQuasiSection

/-! # Finiteness of the ambient abelianized adelic class group -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Filter
open scoped TensorProduct MonoidalCategory

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Adelic.ClassBounds

open Global ClassFieldTheory.Global GroupScheme.TorusPointsTensorGalois
  Endoscopy Endoscopy.LocalDuality

attribute [local instance] relativeIdeleClassAction

variable {F : Type u} [Field F] [NumberField F] (U : CommGroupScheme (Spec (CommRingCat.of F)))

/-- Above a splitting level the relative class representation tensored with the
cocharacter lattice realizes the finite-level classes. Both bounds can be expressed
using the fixed geometric lattice. -/
theorem models (hU : IsTorus U.toGrp) :
    ∀ᶠ L : Level F in atTop, ∃ M : Model U L,
      (Finite (groupCohomology.H1 M.V) ∧ Nat.card (groupCohomology.H1 M.V) ≤
        Nat.card (TorsionCoinvariants (latticeAction U))) ∧
      ∀ n : ℕ, 0 < n → Finite {x : groupCohomology.H2 M.V // n • x = 0} ∧
        Nat.card {x : groupCohomology.H2 M.V // n • x = 0} ≤ n ^ Module.finrank ℤ (X U) := by
  obtain ⟨L₀, h₀⟩ := exists_finiteGalois_isSplitTorus U hU
  filter_upwards [eventually_ge_atTop L₀] with L hL
  have hs := h₀ L hL
  have : IsAffine U.toGrp.X.left := GroupScheme.SplittingAssembly.isAffine_of_isTorus _ hU
  have : NumberField L := NumberField.of_module_finite F L
  let : Fintype (L ≃ₐ[F] L) := Fintype.ofFinite _
  have : Module.Free (ULift.{u} ℤ) (latticeRepresentation F L U) :=
    latticeRepresentation_free F L U hs
  have : Module.Finite (ULift.{u} ℤ) (latticeRepresentation F L U) :=
    NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite F L U hs
  let M : Model U L := {
    V := relativeIdeleClassRepresentation F L ⊗ latticeRepresentation F L U
    Φ := tensorValue U L hs
    inj := tensorValue_injective U L.toIntermediateField hs
    act := fun σ v => tensorValue_rho U L hs _ σ
      (fun a => (AlgEquiv.restrictNormal_commutes σ L a).symm) v
    cover := fun p => levelClass_mem_range_tensorValue U L.toIntermediateField hs p }
  let e : latticeRepresentation F L U ≃+ X U := AddEquiv.ofBijective
    (cocharacterLattice.towerExtension F L (AlgebraicClosure F) U)
    (cocharacterLattice.towerExtension_bijective F L (AlgebraicClosure F) U hs)
  have he : ∀ σ x, e (integralAction (latticeRepresentation F L U) (res L σ) x) =
      latticeAction U σ (e x) := fun σ x =>
    cocharacterLattice.towerExtension_galois F L (AlgebraicClosure F) U hs _ σ
      (fun a => (AlgEquiv.restrictNormal_commutes σ L a).symm) x
  refine ⟨M, ?_, fun n hn => ?_⟩
  · let t := AmbientBounds.torsionTransport (integralAction (latticeRepresentation F L U))
      (latticeAction U) (res L)
      (res_surjective L) e he
    obtain ⟨hf, hc⟩ := AmbientBounds.h1_card (relativeIdeleClassRepresentation F L)
      (latticeRepresentation F L U) _ (fundamentalTate F L)
    exact ⟨hf, le_of_eq (hc.trans (Nat.card_congr t.toEquiv))⟩
  · rw [← e.toIntLinearEquiv.finrank_eq]
    exact AmbientBounds.h2_card (relativeIdeleClassRepresentation F L)
      (latticeRepresentation F L U) _ (fundamentalTate F L) n hn

end Adelic.ClassBounds

open Adelic Adelic.ClassBounds

/-- Continuous first cohomology of the adelic classes of a torus is finite. -/
theorem torusClassH1Finite : TorusClassH1FiniteStatement.{u} := by
  intro F _ _ U hU
  have := GroupScheme.SplittingAssembly.isAffine_of_isTorus U.toGrp hU
  have := locallyOfFiniteType_of_isTorus hU
  exact finite_one U _ ((models U hU).mono fun _ ⟨M, h, _⟩ => ⟨M, h⟩)

/-- Each positive-order torsion subgroup of the continuous second cohomology of the
adelic classes of a torus is finite. -/
theorem torusClassH2TorsionFinite : TorusClassH2TorsionFiniteStatement.{u} := by
  intro F _ _ U hU n hn
  have := GroupScheme.SplittingAssembly.isAffine_of_isTorus U.toGrp hU
  have := locallyOfFiniteType_of_isTorus hU
  exact finite_two U _ n ((models U hU).mono fun _ ⟨M, _, h⟩ => ⟨M, h n hn⟩)

/-- Finiteness in every torus resolution. The cover and maximal torus hypotheses
used in the proof are already included in the resolution. -/
theorem ambientClassFinite : AmbientClassFiniteStatement.{u} := by
  intro F _ _ I G _ _ _ i R
  exact finite_ambientClassH1_of_inputs
    ⟨torusClassH1Finite, torusClassH2TorsionFinite, resolutionQuasiSection⟩ i R

end Langlands.Stabilization.TwistedElliptic
