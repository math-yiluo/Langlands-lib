import Langlands.Stabilization.TwistedElliptic.RatioLift
import Langlands.Stabilization.TwistedElliptic.MarkedFixedRestriction
import Langlands.Stabilization.TwistedElliptic.MarkedFrameReduction
import Langlands.GroupScheme.Torus.MultiplicativeTypeSubgroups
import Langlands.GroupScheme.Torus.RelativeDiagonalizableSplit
import Langlands.GroupScheme.Torus.RelativeFieldComparison

/-! # Geometric test for the twist of a ratio lift -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Multiplicative
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GeometricRoot Elliptic Elliptic.DualRealization
open Elliptic.GlobalTateNakayama Elliptic.AdelicLocalization
open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter ClassFieldTheory.Global
open TorusDual EndoscopicTorus TorusClass TorusClass.AtLevel
open _root_.Langlands.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

variable {F : Type} [Field F] {L : QuasiSplitChart F}

/-- A splitting level for the covering torus already splits its fixed subtorus. -/
theorem EndoscopicTorus.splitsAt_fixed (T : EndoscopicTorus L) (E : Level F)
    (h : SplitsAt T.R.Tsc E) : SplitsAt T.Usc E := by
  let f := algebraBaseMap F E
  obtain ⟨Λ,hΛ,hfg,⟨e⟩⟩ := exists_diagonalizableIso_of_isClosedSubgroup_splitTorus
    h ((GroupScheme.baseChange f).map T.j) (T.closed.baseChange f)
  let : AddCommGroup Λ := hΛ
  exact (T.torusUsc.baseChange (K := E)).isRelativeTorus.isSplitTorus_of_isDiagonalizable
    ⟨Λ,hΛ,hfg,⟨e ≪≫ (Diagonalizable.baseChangeIso (Gm.toSpecZ _) Λ).symm⟩⟩

namespace MatrixPairing

open MarkedIndex (coverMap fullMap coverMap_full fullMap_twist)
open private commIso from Langlands.Stabilization.TwistedElliptic.MarkedLift

variable {I J : PreIndex L} {w : I.TorusMap J} (l : I.Lift J w)

private theorem cover_twist (hJ : J.T.Geometric) (x : Adelic.X I.T.R.Tsc) :
    (x ≫ geomTorusMap I.T.twistSc.hom) ≫ coverMap l =
    (x ≫ coverMap l) ≫ geomTorusMap J.T.twistSc.hom := by
  apply J.T.r_injective
  change ((x ≫ _) ≫ _) ≫ geomTorusMap J.T.R.r = ((x ≫ _) ≫ _) ≫ geomTorusMap J.T.R.r
  rw [Category.assoc _ (coverMap l),coverMap_full,← Category.assoc _ (geomTorusMap I.T.R.r),
    Category.assoc x, I.T.r_twist_geom, Category.assoc _ (geomTorusMap J.T.twistSc.hom),
    J.T.r_twist_geom,← Category.assoc _ (geomTorusMap J.T.R.r), Category.assoc x (coverMap l),
    coverMap_full]
  simp only [Category.assoc,fullMap_twist l hJ]

theorem exists_matching_source (hJ : J.T.Geometric) (ν' : Adelic.X J.T.Usc) :
    ∃ ν, l.MatchesFixed ν ν' := by
  let i := commIso l.b
  let y := ν' ≫ geomTorusMap J.T.j
  let x := y ≫ i.inv
  have he : x ≫ coverMap l = y := by
    change (y ≫ i.inv) ≫ i.hom = y
    simp
  have hx : x ≫ geomTorusMap I.T.twistSc.hom = x := by
    apply (cancel_mono i.hom).mp
    change (_ ≫ _) ≫ coverMap l = x ≫ coverMap l
    rw [cover_twist l hJ,he]
    dsimp [y]
    rw [Category.assoc,← geomTorusMap_comp,J.T.j_twist]
  obtain ⟨ν,hν⟩ := I.T.exists_j_factor _ hx
  refine ⟨ν,?_⟩
  have hf : (ν ≫ geomTorusMap I.T.j) ≫ coverMap l = y := by rw [hν,he]
  exact congrArg CommGroupScheme.groupHom hf

/-- The geometric character quotient evaluated on the target fixed lattice. -/
def geometricRatio (hJ : J.T.Geometric) (ν' : Adelic.X J.T.Usc) : ℂˣ :=
  I.κ.val (ofAdd (exists_matching_source l hJ ν').choose) / J.κ.val (ofAdd ν')

attribute [local instance] relativeIdeleClassAction FiniteGaloisLayer.galoisTopology levelFintype
  WeilTower.absolute_baire

variable [NumberField F] {h₀ : FundamentalClass.Restriction arithmeticClasses}
  (S : WeilMapSystem arithmeticClasses F (AlgebraicClosure F) h₀)
  {A A' : EllipticEndoscopy L} {B : TwistedMatrixLGroup S.WeilGroup}
  {b : S.WeilGroup → ComplexGL B.n} {U V : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U) (Q : MatrixPairing A'.E.torus A'.M.group V)
  (hp : Q.projection = S.toGalois.toMonoidHom) (K : Level F)
  {e : A.Mark ≅ A'.Mark} {C : A.I.Space ≃ₜ* A'.I.Space}

local notation "T₀" => A'.E.torus
local notation "res₀" => fixedRestriction Q.projection T₀

theorem ratioClass_fixed (hc : A.I.Transports A'.I (markPoints e) C)
    (b₀ : A.I.Lift A'.I (markPoints e)) (ν' : Adelic.X (T₀).Usc) :
    res₀ (ratioClass S Q hp K (A := A) C) (ofAdd ν') = geometricRatio b₀ A'.geometric ν' := by
  obtain ⟨R⟩ := exists_ratioLift S Q hp K (A := A) C
  let D := Q.absoluteLevel S hp K
  have hν := (exists_matching_source b₀ A'.geometric ν').choose_spec
  have h := R.fixed ((T₀).splitsAt_fixed D.E D.hr) hc b₀ hν
  rw [R.M.vertex,map_inv (pull (T₀).j) R.z.val.2] at h
  rw [← R.represents,fixedRestriction_classOf]
  change (pull (T₀).j R.z.val.2 (ofAdd ν'))⁻¹ = _ at h
  exact (inv_eq_iff_eq_inv.mp h).trans (inv_div _ _)

theorem fixed_ratio_iff_twist (hP : P.AmbientMarking) (hQ : Q.AmbientMarking)
    (agree : P.ambient.model.embed (T₀).choice = Q.fullMark)
    (hp' : P.projection = Q.projection) (hc : A.I.Transports A'.I (markPoints e) C)
    (b₀ : A.I.Lift A'.I (markPoints e)) (R : RatioLift S Q hp K (A := A) C) :
    (∀ ν', res₀ (P.markedClass Q hP hQ agree hp' hc) (ofAdd ν') = geometricRatio b₀ A'.geometric ν') ↔
      ∃ x ∈ B.dual, P.Aligns Q e x ∧ ∃ c ∈ center B.toMatrixLGroup,
        x * U.s * x⁻¹ = c * Q.translatedS R.M := by
  rw [← P.fixedRestriction_eq_iff_twist Q R.M hP hQ agree hp' hc,← fixedRestriction_classOf,
    R.represents]
  constructor
  · intro h
    refine MonoidHom.ext fun y => ?_
    exact (h y.toAdd).trans (ratioClass_fixed S Q hp K hc b₀ y.toAdd).symm
  · intro he ν'
    rw [he,ratioClass_fixed S Q hp K hc b₀]

end MatrixPairing
end Langlands.Stabilization.TwistedElliptic
