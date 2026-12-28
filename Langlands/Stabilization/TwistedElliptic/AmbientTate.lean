import Langlands.Stabilization.TwistedElliptic.PairTateAligned
import Langlands.Stabilization.TwistedElliptic.InnerCentreDuality
import Langlands.Stabilization.TwistedElliptic.InnerCharacter
import Langlands.Stabilization.Singular.InnerFundamentalProof
import Langlands.GroupScheme.SubgroupIntersectionKernelComparison

/-! # Ambient degree-one comparison for inner forms -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme AlgebraicFundamentalGroup Elliptic TorusClass Endoscopy.LocalDuality
  CoefficientConversion Coefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

variable {F : Type} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F

namespace TorusResolution

variable {I : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
  {i : I ⟶ G} (R : TorusResolution i)

/-- The maximal torus and derived cover carried by the ambient row. -/
def ambientChoice : Choice F G :=
  ⟨R.T, R.t, R.maxT, R.DG, R.CG, R.dG, R.πG, R.coverG⟩

private theorem sc_rep :
    ((SubgroupFunctor.range R.t).comap (R.πG ≫ R.dG)).IsRepresentedBy
      R.ambientChoice.scInclusion :=
  ⟨(isClosedSubgroup_subgroupIntersectionFst _ R.maxT.2.1).mono_overHom,
    range_subgroupIntersectionFst_eq_comap _ _⟩

/-- The simply connected torus represents the actual preimage. -/
def ambientPreimageIso : R.Tsc.toGrp ≅ R.ambientChoice.scTorus.toGrp :=
  SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy
    ⟨R.maxTsc.2.1.mono_overHom,R.preimage⟩ R.sc_rep

theorem ambientPreimageIso_comp :
    R.ambientPreimageIso.hom ≫ CommGroupScheme.groupHom R.ambientChoice.scToTorus = R.r := by
  have : Mono R.t.hom.hom := R.maxT.2.1.mono_overHom
  have he : R.ambientPreimageIso.hom ≫ R.ambientChoice.scInclusion = R.tsc :=
    SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp _ _
  apply EndoscopicTorus.grp_cancel_mono R.t
  rw [Category.assoc, R.r_spec]
  change R.ambientPreimageIso.hom ≫ CommGroupScheme.groupHom R.ambientChoice.scToTorus ≫
    R.ambientChoice.inclusion = _
  rw [← R.ambientChoice.scInclusion_comp, ← Category.assoc, he]
  rfl

variable [NumberField F]

/-- The presentation by the actual ambient tori, with target the fundamental
group in the coordinates of an inner form. -/
def innerPresentation (a : Choice F H) (φ : overClosure G ≅ overClosure H)
    (hφ : Singular.IsInnerGeometric (AlgebraicClosure F) φ) :
    LatticePresentation R.r (centreAction a) := by
  have h := (Singular.innerFundamental F K G H R.ambientChoice a φ hφ).2.exists
  let e := h.choose
  have he := h.choose_spec.2
  let q := R.ambientChoice.projection K
  let P : LatticePresentation (CommGroupScheme.groupHom R.ambientChoice.scToTorus)
      (centreAction a) := {
    proj := {
      toLinearMap := e.toLinearMap.comp q
      isIntertwining' := fun σ => LinearMap.ext (fun x => he σ (q x)) }
    onto := e.surjective.comp (R.ambientChoice.corootImage K).mkQ_surjective
    exact_iff := fun x => by
      change e (R.ambientChoice.projection K x) = 0 ↔ _
      have hz (y : R.ambientChoice.atChoice K) : e y = 0 ↔ y = 0 :=
        ⟨fun hy => e.injective (hy.trans e.map_zero.symm), fun hy => hy ▸ e.map_zero⟩
      rw [hz, Choice.projection, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      rfl }
  exact P.transport R.ambientPreimageIso.symm (Iso.refl _) (by
    rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, ← R.ambientPreimageIso_comp,
      Iso.inv_hom_id_assoc])

/-- Degree one of the ambient row in the coordinates of any inner form. -/
def ambientTate (a : Choice F H) (φ : overClosure G ≅ overClosure H)
    (hφ : Singular.IsInnerGeometric (AlgebraicClosure F) φ) :
    R.AmbientClassH1 ≃* Multiplicative (TorsionCoinvariants (centreAction a)) :=
  (R.innerPresentation a φ hφ).torsionEquiv R.maxTsc.1 R.maxT.1 R.cocharacterMap_r_injective

end TorusResolution

theorem TwistedInnerForm.isInnerGeometric {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) (hG : IsConnectedReductive G) :
    Singular.IsInnerGeometric K D.groupIso := by
  intro σ
  exact ⟨((geomEquiv L.group).symm (D.u σ))⁻¹, (MarkedCharacters.conjugate_groupIso D hG σ).symm⟩

theorem isInnerGeometric_refl (G : GroupScheme (Spec (CommRingCat.of F))) :
    Singular.IsInnerGeometric K (Iso.refl (overClosure G)) := by
  intro σ
  refine ⟨1, ?_⟩
  rw [Iso.refl_hom, innerIso_one_hom, Category.id_comp, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.inv_hom_id]

variable [NumberField F]

theorem centreDuality_of_sha (ht : ConnectedTamagawaStatement.{0})
    (hG : IsConnectedReductive G) (a : Choice F H) (φ : overClosure G ≅ overClosure H)
    (hφ : Singular.IsInnerGeometric K φ)
    (hs : Nonempty (ShaOne G ≃ (Multiplicative (kerOne (centreAction a)
      (centreAction_open a)) →* ℂˣ))) :
    CentreDuality hG (centreAction a) (centreAction_open a) := by
  let := hG.smooth
  let := hG.isAffineHom
  obtain ⟨R⟩ := (ht hG).2.1
  exact ⟨⟨R,⟨R.ambientTate a φ hφ⟩⟩, hs⟩

end Langlands.Stabilization.TwistedElliptic
