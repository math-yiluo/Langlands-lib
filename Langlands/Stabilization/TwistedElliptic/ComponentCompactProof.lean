import Langlands.Stabilization.TwistedElliptic.ComponentCompact
import Langlands.GroupScheme.SmoothNormalQuotient
import Langlands.GroupScheme.OpenSubgroupQuotientEtale
import Langlands.GroupScheme.Rational.FppfQuotientSmooth
import Langlands.GroupScheme.ConnectedKernelGeometry
import Langlands.Global.AdelicSpreadAffineTopologyProof
import Langlands.Global.AdelicSpreadExistenceProof
import Langlands.Global.AdelicSpreadSmoothOpenProof
import Langlands.Global.AdelicSpreadCompactnessProof
import Langlands.GroupScheme.AffinePointRingPointComparison
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.RingTheory.Unramified.LocalStructure

/-! # Compactness of the adelic component quotient

For a smooth affine group `H` over a number field, the quotient `H⁰(𝔸) \ H(𝔸)` of the adelic
points by the image of the adelic points of the identity component is compact. The quotient
`H / H⁰` is a finite étale group, its adelic points are compact, and the induced map from
`H⁰(𝔸) \ H(𝔸)` is an open embedding onto an open, hence closed, subgroup.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

universe u

namespace ComponentCompactProof

open Langlands.GroupScheme Langlands.Global Langlands.AlgebraicGeometry.PointTopology

section Quotient

variable {k : Type u} [Field k] (H : GroupScheme (Spec (CommRingCat.of k)))
  [Smooth H.X.hom] [IsAffineHom H.X.hom]

/-- The chosen smooth quotient of `H` by its identity component. -/
def componentQuotient : SmoothNormalQuotient (identityComponentι H) :=
  SmoothNormalQuotient.ofClosedNormal (identityComponentι H)
    (IdentityComponent.isClosedSubgroup_identityComponentι H) inferInstance
    (IdentityComponent.isNormal_range_identityComponentι H)

theorem isRepresentedBy :
    (SubgroupFunctor.range (identityComponentι H)).IsRepresentedBy (identityComponentι H) :=
  ⟨inferInstance, rfl⟩

theorem fibers (U : Over (Spec (CommRingCat.of k))) (g h : U ⟶ H.X) :
    g ≫ (componentQuotient H).projection.hom.hom = h ≫ (componentQuotient H).projection.hom.hom ↔
      g⁻¹ * h ∈ (SubgroupFunctor.range (identityComponentι H)).carrier U :=
  (componentQuotient H).isFppfQuotient.fibers_iff (isRepresentedBy H) U g h

theorem etale_quotient : Etale (componentQuotient H).quotient.X.hom := by
  have : Smooth (componentQuotient H).projection.hom.hom.left :=
    (componentQuotient H).smooth_projection
  have : Surjective (componentQuotient H).projection.hom.hom.left :=
    (componentQuotient H).surjective_projection
  exact etale_of_open_subgroup_quotient (identityComponentι H) inferInstance
    (componentQuotient H).projection.hom.hom (fibers H)

theorem isFinite_quotient : IsFinite (componentQuotient H).quotient.X.hom := by
  have : Etale (componentQuotient H).quotient.X.hom := etale_quotient H
  have : QuasiCompact (componentQuotient H).quotient.X.hom := (componentQuotient H).quasiCompact
  have : LocallyQuasiFinite (componentQuotient H).quotient.X.hom :=
    Langlands.AlgebraicGeometry.GenericFiniteness.locallyQuasiFinite_of_formallyUnramified _
  exact IsFinite.of_locallyQuasiFinite _

theorem geometricallyConnected_projection :
    GeometricallyConnected (componentQuotient H).projection.hom.hom.left := by
  let D := componentQuotient H
  let e := D.isFppfQuotient.kernelIso (isRepresentedBy H)
  have hiso : IsIso e.inv.hom.hom.left := by
    have : IsIso e.inv.hom.hom :=
      ⟨⟨e.hom.hom.hom, by rw [← Grp.comp_hom_hom, e.inv_hom_id]; rfl,
        by rw [← Grp.comp_hom_hom, e.hom_inv_id]; rfl⟩⟩
    exact (inferInstance : IsIso ((Over.forget _).map e.inv.hom.hom))
  have hker : GeometricallyConnected (GroupScheme.kernel D.projection).X.hom := by
    have : MorphismProperty.RespectsIso @GeometricallyConnected.{u} :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    rw [← Over.w e.inv.hom.hom]
    exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyConnected _ _).mpr
      inferInstance
  exact connectedKernelHomGeometry _ _ _ D.projection D.surjective_projection hker

end Quotient

section Adelic

variable {F : Type u} [Field F] [NumberField F]

/-- Conrad's openness theorem in the affine point topology. -/
theorem adelic_open {X Y : Over (Spec (CommRingCat.of F))} [IsAffine X.left] [IsAffine Y.left]
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] (p : X ⟶ Y)
    [Smooth p.left] [Surjective p.left] [GeometricallyConnected p.left] :
    IsOpenMap (X := RingPoint F X (Adeles F)) (Y := RingPoint F Y (Adeles F))
      (fun x => x ≫ p) := by
  obtain ⟨S, X', hX, hXc, ⟨e⟩⟩ := numberFieldSpreadExistence F ∅ X
  obtain ⟨T, Y', hY, hYc, ⟨e'⟩⟩ := numberFieldSpreadExistence F ∅ Y
  let := hX
  let := hXc
  let := hY
  let := hYc
  have hopen := adelicSpreadSmoothOpen.2 F S.val T.val X' Y' X Y e e' p
  rw [numberFieldSpreadAffineTopology F S.val X' X e,
    numberFieldSpreadAffineTopology F T.val Y' Y e'] at hopen
  exact hopen

/-- Adelic points of an affine proper scheme are compact in the affine point topology. -/
theorem compactSpace_ringPoint {Y : Over (Spec (CommRingCat.of F))} [IsAffine Y.left]
    [IsProper Y.hom] :
    CompactSpace (RingPoint F Y (Adeles F)) := by
  obtain ⟨S, Y', hY, hYc, ⟨e⟩⟩ := numberFieldSpreadExistence F ∅ Y
  let := hY
  let := hYc
  have h := numberFieldSpreadCompactness F S.val Y' Y e
  rw [numberFieldSpreadAffineTopology F S.val Y' Y e] at h
  exact h

variable (H : GroupScheme (Spec (CommRingCat.of F))) [Smooth H.X.hom] [IsAffineHom H.X.hom]

theorem isOpenMap_map :
    IsOpenMap (AdelicGroupPoints.map F H (componentQuotient H).quotient
      (componentQuotient H).projection) := by
  let Q := (componentQuotient H).quotient
  let q := (componentQuotient H).projection
  have : IsFinite Q.X.hom := isFinite_quotient H
  have : IsAffine Q.X.left := isAffine_of_isAffineHom Q.X.hom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have : Smooth q.hom.hom.left := (componentQuotient H).smooth_projection
  have : Surjective q.hom.hom.left := (componentQuotient H).surjective_projection
  have : GeometricallyConnected q.hom.hom.left := geometricallyConnected_projection H
  have hopen := adelic_open (F := F) q.hom.hom
  let eH := H.affinePointsRingPointHomeomorph (CommAlgCat.of F (Adeles F))
  let eQ := Q.affinePointsRingPointHomeomorph (CommAlgCat.of F (Adeles F))
  have hpt : ∀ x, AdelicGroupPoints.map F H Q q x =
      (Q.affinePointsRingPointHomeomorph (CommAlgCat.of F (Adeles F))).symm
        ((H.affinePointsRingPointHomeomorph (CommAlgCat.of F (Adeles F)) x) ≫ q.hom.hom) := by
    intro x
    rw [affinePointsRingPointHomeomorph_apply]
    exact (Q.affinePointsRingPointHomeomorph_symm_apply _ _).symm
  have hfun : ⇑(AdelicGroupPoints.map F H Q q) =
      eQ.symm ∘ (fun x : RingPoint F H.X (Adeles F) => x ≫ q.hom.hom) ∘ eH :=
    funext hpt
  rw [hfun]
  exact eQ.symm.isOpenMap.comp (hopen.comp eH.isOpenMap)

theorem compactSpace_quotient :
    CompactSpace (AdelicGroupPoints F (componentQuotient H).quotient) := by
  let Q := (componentQuotient H).quotient
  have : IsFinite Q.X.hom := isFinite_quotient H
  have : IsAffine Q.X.left := isAffine_of_isAffineHom Q.X.hom
  have : CompactSpace (RingPoint F Q.X (Adeles F)) := compactSpace_ringPoint
  exact (Q.affinePointsRingPointHomeomorph (CommAlgCat.of F (Adeles F))).symm.compactSpace

theorem map_eq_one_iff (x : AdelicGroupPoints F H) :
    AdelicGroupPoints.map F H (componentQuotient H).quotient (componentQuotient H).projection x
      = 1 ↔ x ∈ adelicImage (identityComponentι H) := by
  rw [AdelicGroupPoints.map_apply, affinePointsTarget_apply, ← mem_range_kernelι_iff,
    (componentQuotient H).isFppfQuotient.2.2.2, SubgroupFunctor.mem_range]
  rfl

theorem hasCompactOrbit : HasCompactOrbit (identityComponentι H) := by
  let φ := AdelicGroupPoints.map F H (componentQuotient H).quotient
    (componentQuotient H).projection
  have hrel : ∀ a b : AdelicGroupPoints F H,
      QuotientGroup.rightRel (adelicImage (identityComponentι H)) a b ↔ φ a = φ b := by
    intro a b
    rw [QuotientGroup.rightRel_apply, ← map_eq_one_iff, map_mul, map_inv, mul_inv_eq_one,
      eq_comm]
  let ψ : Orbit (identityComponentι H) → AdelicGroupPoints F (componentQuotient H).quotient :=
    Quotient.lift φ (fun a b hab => (hrel a b).mp hab)
  have hψc : Continuous ψ := φ.continuous.quotient_lift _
  have hψi : Function.Injective ψ := by
    intro x y hxy
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    exact Quotient.sound ((hrel _ _).mpr hxy)
  have hψo : IsOpenMap ψ := by
    intro U hU
    have himage : ψ '' U = φ '' (Quotient.mk _ ⁻¹' U) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        induction x using Quotient.inductionOn with
        | h a => exact ⟨a, hx, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨Quotient.mk _ a, ha, rfl⟩
    rw [himage]
    exact isOpenMap_map H _ (hU.preimage continuous_quotient_mk')
  have hemb : IsOpenEmbedding ψ :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap hψc hψi hψo
  have : CompactSpace (AdelicGroupPoints F (componentQuotient H).quotient) :=
    compactSpace_quotient H
  have hrange : Set.range ψ = Set.range φ := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      induction x using Quotient.inductionOn with
      | h a => exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨Quotient.mk _ a, rfl⟩
  have : IsFinite (componentQuotient H).quotient.X.hom := isFinite_quotient H
  have : IsAffine (componentQuotient H).quotient.X.left :=
    isAffine_of_isAffineHom (componentQuotient H).quotient.X.hom
  have hclosed : IsClosed (Set.range φ) := by
    have hopen : IsOpen (φ.toMonoidHom.range :
        Set (AdelicGroupPoints F (componentQuotient H).quotient)) := by
      rw [MonoidHom.coe_range]
      exact (isOpenMap_map H).isOpen_range
    have h := Subgroup.isClosed_of_isOpen _ hopen
    rwa [MonoidHom.coe_range] at h
  have hcpt : IsCompact (ψ '' Set.univ) := by
    rw [Set.image_univ, hrange]
    exact hclosed.isCompact
  exact ⟨hemb.isInducing.isCompact_iff.mpr hcpt⟩

end Adelic

end ComponentCompactProof

/-- Compactness of `H⁰(𝔸) \ H(𝔸)` for every smooth affine group over a number field. -/
theorem adelicComponentCompact : AdelicComponentCompactStatement.{u} := by
  intro F _ _ H _ _
  exact ComponentCompactProof.hasCompactOrbit H

end Langlands.Stabilization.TwistedElliptic
