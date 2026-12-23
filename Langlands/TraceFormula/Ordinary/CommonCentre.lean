import Langlands.TraceFormula.Ordinary.CentralHeight
import Langlands.TraceFormula.Ordinary.CentralInduction
import Langlands.TraceFormula.Ordinary.InducingWeights
import Langlands.Global.AdelicIntertwiningStabilizer
import Langlands.Global.AdelicPositiveImageClosed
import Langlands.Global.EisensteinConstantTerm.Points
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.RelativeLevi.OppositeBorelLocalConstruction

/-! # The common norm-one centre of the Levi subgroups -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme

namespace Langlands.TraceFormula.Ordinary

open CentralFibre CentralHeight

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  GlobalInput.measurable GlobalInput.borel GlobalInput.prob DiscreteComponent.measurable
  DiscreteComponent.borel DiscreteComponent.prob

universe w

variable {F : Type} [Field F] [NumberField F]

namespace CentralRestriction

variable {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (Y : GlobalInput F) (D : DiscreteComponent.{w} F G)

/-- Restrict a common central identification to norm-one points. Both quotient
measures enter, the second one giving a right inverse. -/
def ofCentre (A : CentralDatum F G) (hA : D.A = A)
    (e : Y.A.Z ≃* A.Z) (he : Continuous e) (hi : Continuous e.symm)
    (hp : ∀ z, (e z).val ∈ rationalSubgroup F G ↔ z.val ∈ rationalSubgroup F Y.G)
    (hζ : ∀ z, A.ζ (e z) = Y.A.ζ z) (hΓ : Y.Γ ≤ Y.A.principal) :
    CentralRestriction Y D := by
  subst A
  let f := e.toMonoidHom.comp (inclusion Y.A.Z)
  let g := e.symm.toMonoidHom.comp (inclusion D.A.Z)
  have cf : Continuous f := he.comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  have cg : Continuous g := hi.comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  have pf (b : Y.Γ) : (f b.val).val ∈ rationalSubgroup F G := by
    apply (hp _).mpr
    obtain ⟨x, hx⟩ := hΓ b.property
    exact ⟨x, congrArg (fun u : normOneSubgroup F Y.G => u.val) hx⟩
  have pg (b : D.A.principal) : (g b.val).val ∈ rationalSubgroup F Y.G := by
    apply (hp (g b.val)).mp
    change (e (e.symm (inclusion D.A.Z b.val))).val ∈ rationalSubgroup F G
    rw [e.apply_symm_apply]
    obtain ⟨x, hx⟩ := b.property
    exact ⟨x, congrArg (fun u : normOneSubgroup F G => u.val) hx⟩
  refine ⟨toKernel Y.Γ Y.dq Y.right D.A f cf pf,
    continuous_toKernel _ _ _ _ _ _ _, ?_, principal_toKernel _ _ _ _ _ _ _, fun z => hζ _⟩
  intro z
  refine ⟨toKernel D.A.principal D.dq D.right Y.A g cg pg z, ?_⟩
  exact Subtype.ext (Subtype.ext (congrArg (fun u : D.A.Z => u.val)
    (e.apply_symm_apply (inclusion D.A.Z z))))

theorem ofCentre_val (A : CentralDatum F G) (hA : D.A = A)
    (e : Y.A.Z ≃* A.Z) (he : Continuous e) (hi : Continuous e.symm)
    (hp : ∀ z, (e z).val ∈ rationalSubgroup F G ↔ z.val ∈ rationalSubgroup F Y.G)
    (hζ : ∀ z, A.ζ (e z) = Y.A.ζ z) (hΓ : Y.Γ ≤ Y.A.principal) (z : kernel Y.A.Z) :
    ((ofCentre Y D A hA e he hi hp hζ hΓ).pull z).val.val = (e (inclusion Y.A.Z z)).val := by
  subst A
  rfl

end CentralRestriction

namespace LeviInputs

variable {S : LeviSystem F} (B : LeviInputs S) (N M : S.Levi)

theorem closed_inclusion : IsClosedSubgroup (B.inclusion M) := by
  obtain ⟨p, hp⟩ := M.property
  obtain ⟨_, K, _, j, l, _, _, hj, hl, _, he, _⟩ := p.isParabolicWithLeviAndRadical
  have hc := hl.comp hj.isClosedSubgroup
  exact (B.represents M).isClosedSubgroup_of_isClosedRepresentable
    ⟨K, l ≫ j, ⟨hc.mono_overHom, he.trans hp⟩, hc⟩

/-- Rationality of an adelic Levi point can be tested in the original group. -/
theorem rational_inclusion (x : AdelicGroupPoints F (B.group M).G) :
    AdelicGroupPoints.map F _ _ (B.inclusion M) x ∈ rationalSubgroup F S.G ↔
      x ∈ rationalSubgroup F (B.group M).G := by
  let : IsAffineHom S.G.X.hom := S.reductive.isAffineHom
  let : IsAffine S.G.X.left := isAffine_of_isAffineHom S.G.X.hom
  let : IsClosedImmersion (B.inclusion M).hom.hom.left := B.closed_inclusion M
  constructor
  · rintro ⟨d, hd⟩
    have hmem : rational F S.G d ∈ AdelicSubgroupPoints.adelicPoints F S.G
        (SubgroupFunctor.range (B.inclusion M)) := by
      rw [hd]
      exact ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := (rational_mem_adelicPoints_range_iff (B.closed_inclusion M) d).mp hmem
    refine ⟨y, (isClosedEmbedding_map F _ _ (B.inclusion M)).injective ?_⟩
    exact (map_rational (B.inclusion M) (show RationalGroupPoints F (B.group M).G from y)).trans
      ((congrArg (rational F S.G) hy).trans hd)
  · rintro ⟨y, rfl⟩
    exact ⟨_, (map_rational (B.inclusion M) y).symm⟩

/-- The identification of adelic central elements through the common subgroup. -/
def centreEquiv : (B.group N).A.Z ≃* (B.group M).A.Z :=
  (B.centre N).trans (B.centre M).symm

theorem map_centreEquiv (z : (B.group N).A.Z) :
    AdelicGroupPoints.map F _ _ (B.inclusion M) (B.centreEquiv N M z).val =
      AdelicGroupPoints.map F _ _ (B.inclusion N) z.val := by
  rw [← B.centre_map, ← B.centre_map]
  exact congrArg (fun u : B.Z => u.val) ((B.centre M).apply_symm_apply (B.centre N z))

theorem continuous_centreEquiv : Continuous (B.centreEquiv N M) := by
  let : IsAffineHom S.G.X.hom := S.reductive.isAffineHom
  let : IsAffine S.G.X.left := isAffine_of_isAffineHom S.G.X.hom
  let : IsClosedImmersion (B.inclusion M).hom.hom.left := B.closed_inclusion M
  apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
  apply (isClosedEmbedding_map F _ _ (B.inclusion M)).isEmbedding.continuous_iff.mpr
  simp only [Function.comp_def, B.map_centreEquiv]
  exact (AdelicGroupPoints.map F _ _ (B.inclusion N)).continuous.comp continuous_subtype_val

theorem rational_centreEquiv (z : (B.group N).A.Z) :
    (B.centreEquiv N M z).val ∈ rationalSubgroup F (B.group M).G ↔
      z.val ∈ rationalSubgroup F (B.group N).G := by
  rw [← B.rational_inclusion M, B.map_centreEquiv, B.rational_inclusion N]

theorem character_centreEquiv (z : (B.group N).A.Z) :
    (B.group M).A.ζ (B.centreEquiv N M z) = (B.group N).A.ζ z := by
  rw [← B.character M, ← B.character N]
  exact congrArg B.ζ ((B.centre M).apply_symm_apply (B.centre N z))

/-- Restriction for an inducing component carrying the fixed central datum. -/
def restriction (D : DiscreteComponent.{w} F (B.group M).G) (hD : D.A = (B.group M).A)
    (hΓ : (B.group N).Γ ≤ (B.group N).A.principal) : CentralRestriction (B.group N) D :=
  CentralRestriction.ofCentre (B.group N) D _ hD (B.centreEquiv N M) (B.continuous_centreEquiv N M)
    (B.continuous_centreEquiv M N) (B.rational_centreEquiv N M) (B.character_centreEquiv N M) hΓ

namespace Level.GlobalLabels

variable {B} {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)]
  {P : L.InducingFamilies.{0}} {t : ℝ} (C : GlobalLabels.{w} P t)

/-- The common central maps for every inducing system at `N`. -/
def centralRestriction (hΓ : (B.group N).Γ ≤ (B.group N).A.principal) :
    CentralRestriction (B.group N) (C.component M) :=
  B.restriction N M (C.component M) (C.central M) hΓ

/-- For nested Levis the point in the inducing group maps to the original
central point under the actual Levi inclusion. -/
theorem map_centralRestriction (hΓ : (B.group N).Γ ≤ (B.group N).A.principal)
    (h : M ≤ N) (z : kernel (B.group N).A.Z) :
    AdelicGroupPoints.map F _ _ (B.between h) ((C.centralRestriction N M hΓ).pull z).val.val =
      z.val.val := by
  have hv := CentralRestriction.ofCentre_val (B.group N) (C.component M) _ (C.central M)
    (B.centreEquiv N M) (B.continuous_centreEquiv N M) (B.continuous_centreEquiv M N)
    (B.rational_centreEquiv N M) (B.character_centreEquiv N M) hΓ z
  refine (congrArg (AdelicGroupPoints.map F _ _ (B.between h)) hv).trans ?_
  refine (B.between_centre h _).trans ?_
  change ((B.centre N).symm (B.centre M ((B.centre M).symm
    (B.centre N (CentralFibre.inclusion (B.group N).A.Z z))))).val = _
  rw [MulEquiv.apply_symm_apply, MulEquiv.symm_apply_apply]
  rfl

end Level.GlobalLabels

end LeviInputs

end Langlands.TraceFormula.Ordinary
