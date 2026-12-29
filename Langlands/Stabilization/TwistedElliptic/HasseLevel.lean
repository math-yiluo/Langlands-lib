import Langlands.Stabilization.TwistedElliptic.HasseOrder
import Langlands.GroupScheme.Rational.NumberFieldHasseKernelGaloisLevel
import Langlands.GroupScheme.Rational.NumberFieldHasseInflation
import Langlands.GroupScheme.CocycleFpqcBaseCover

/-! Locally trivial classes on field covers inside the number-field Hasse kernel. -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisCocycle Singular

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F

/-- The locally trivial cohomology classes represented on the cover by `E`. -/
def HasseLevel (G : GroupScheme (Spec (CommRingCat.of F))) (E : IntermediateField F K) :=
  Quotient ((Cocycle.cohomologySetoid G (cover F E)).comap
    (Subtype.val : {ξ : Cocycle G (cover F E) // ξ.LocallyTrivial} → _))

namespace HasseLevel

def mk {E : IntermediateField F K}
    (ξ : Cocycle G (cover F E)) (hξ : ξ.LocallyTrivial) : HasseLevel G E :=
  Quotient.mk _ ⟨ξ, hξ⟩

/-- Refinement to the algebraic closure retains all distinctions between classes. -/
def inclusion (G : GroupScheme (Spec (CommRingCat.of F))) (E : IntermediateField F K) :
    HasseLevel G E ↪ NumberFieldHasseKernel F G where
  toFun := Quotient.lift (fun p => NumberFieldHasseKernel.mk
    (p.val.refine (coverMap F E K)) (p.property.refine _))
    (fun _ _ h => Quotient.sound (Cocycle.Cohomologous.refine h _))
  inj' := by
    intro a b
    induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
    intro h
    obtain ⟨hs, hf, hq⟩ := fieldExtension_fpqc F K
    let : Surjective (cover F K).hom := hs
    let : Flat (cover F K).hom := hf
    let : QuasiCompact (cover F K).hom := hq
    apply Quotient.sound
    exact Cocycle.Cohomologous.of_refine_fpqcCover (coverMap F E K) (Quotient.exact h)

theorem inclusion_mk_eq_trivial {E : IntermediateField F K}
    (ξ : Cocycle G (cover F E)) (hξ : ξ.LocallyTrivial) :
    inclusion G E (mk ξ hξ) = NumberFieldHasseKernel.trivial ↔ ξ.IsTrivial := by
  obtain ⟨hs, hf, hq⟩ := fieldExtension_fpqc F K
  let : Surjective (cover F K).hom := hs
  let : Flat (cover F K).hom := hf
  let : QuasiCompact (cover F K).hom := hq
  change NumberFieldHasseKernel.mk (ξ.refine (coverMap F E K)) (hξ.refine _) = _ ↔ _
  rw [NumberFieldHasseKernel.mk_eq_trivial_iff]
  exact ⟨Cocycle.IsTrivial.of_refine_fpqcCover _, fun h => h.refine _⟩

variable [IsAffineHom G.X.hom] [Smooth G.X.hom]

theorem exists_level (a : NumberFieldHasseKernel F G) :
    ∃ (E : IntermediateField F K) (_ : FiniteDimensional F E) (_ : IsGalois F E),
      a ∈ Set.range (inclusion G E) := by
  induction a using Quotient.inductionOn with
  | _ a =>
    obtain ⟨E, hE, hGal, ν, hν, hc⟩ :=
      NumberFieldHasseKernelGaloisLevel.exists_level a.val a.property
    refine ⟨E, hE, hGal, mk (E := E) ν hν, ?_⟩
    apply Quotient.sound
    exact hc.symm

theorem hasse_iff :
    Subsingleton (NumberFieldHasseKernel F G) ↔
      ∀ (E : IntermediateField F K) [FiniteDimensional F E] [IsGalois F E]
        (ξ : Cocycle G (cover F E)), ξ.LocallyTrivial → ξ.IsTrivial := by
  constructor
  · intro h E _ _ ξ hξ
    exact (inclusion_mk_eq_trivial ξ hξ).mp (h.elim _ _)
  · intro h
    suffices H : ∀ a : NumberFieldHasseKernel F G, a = NumberFieldHasseKernel.trivial from
      ⟨fun a b => (H a).trans (H b).symm⟩
    intro a
    obtain ⟨E, hE, hGal, b, rfl⟩ := exists_level a
    induction b using Quotient.inductionOn with
    | _ b => exact (inclusion_mk_eq_trivial b.val b.property).mpr (h E _ b.property)

end HasseLevel

end Langlands.Stabilization.TwistedElliptic
