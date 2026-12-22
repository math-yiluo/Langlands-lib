import Langlands.Stabilization.Vanishing.GlobalTests
import Langlands.Endoscopy.Global.KernelCharacter
import Langlands.Stabilization.Coefficient.Global
import Langlands.Endoscopy.Weighted.EndoscopicLifts

/-! # A fixed global Levi datum and the marked induced family -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical
open Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Geometric Langlands.Stabilization.Elliptic
open Langlands.Endoscopy.Global Langlands.Endoscopy.Data Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Weighted

namespace Langlands.Stabilization.Vanishing

variable {F : Type} [Field F] [NumberField F] {S : Setting F}
  {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {V : Finset (Place F)}
  {R : GroupScheme (Spec (CommRingCat.of F))} {r : R ⟶ S.twist.star.G}

/-- Realize a rational Levi as an ordinary quasi-split group with the same
Weil and local Weil groups as the ambient setting. -/
structure LeviBase (S : Setting F) (R : GroupScheme (Spec (CommRingCat.of F))) where
  G : GlobalKGroup F
  ordinary : Subsingleton G.Index
  iso : ∀ i, (G.component i).G ≅ R
  twist : GlobalQuasiSplitTwist G
  star : twist.star.G ≅ R
  commutes : ∀ v x, S.projection (S.localization v x) =
    (G.localization v).closure.res (S.localProjection v x)
  galoisL : MatrixLGroup (Field.absoluteGaloisGroup F)
  dualModel : DualModel F twist.star.G galoisL
  localDualModel : ∀ v, DualModel (AtPlace F v) (twist.localTwist v).star.G
    (galoisL.weilPullback (G.localization v).closure.res.toMonoidHom)

abbrev LeviBase.setting (B : LeviBase S R) : Setting F where
  G := B.G
  twist := B.twist
  W := S.W
  projection := S.projection
  dense := S.dense
  Wv := S.Wv
  localProjection := S.localProjection
  localDense := S.localDense
  localization := S.localization
  commutes := B.commutes
  galoisL := B.galoisL
  dualModel := B.dualModel
  localDualModel := B.localDualModel

/-- The fixed datum of the Levi in §9, including its L-embedding, the
central character pulled from the ambient group and a single choice of
auxiliary data for the stable indices. -/
structure LeviDatum (ζ : Z.Character) (V : Finset (Place F)) (r : R ⟶ S.twist.star.G) where
  levi : IsLeviIn r
  base : LeviBase S R
  incl : base.setting.L.group →* ComplexGL S.L.n × S.W
  injective : Function.Injective incl
  continuous : Continuous incl
  lies_over : ∀ x, (incl x).2 = x.val.2
  lands : ∀ x, incl x ∈ S.L.group
  dual : ∃ (a : Choice F base.twist.star.G) (b : Choice F S.twist.star.G)
      (e : a.torus ≅ b.torus),
    CommGroupScheme.groupHom e.hom ≫ b.inclusion = a.inclusion ≫ base.star.hom ≫ r ∧
    ∀ z : TorusDualPoints b, ∃ x : base.setting.L.group,
      x.val = (base.dualModel.embed a (dualPullback a b ((CommGroupScheme.baseChange
        (algebraBaseMap F (AlgebraicClosure F))).map e.hom) z), 1) ∧
      incl x = (S.dualModel.embed b z, 1)
  center : GlobalCentralTorus base.G
  identify : center.Z ≅ Z.Z
  character : center.Character
  pull : ∀ z, character.character z = ζ.character
    (affinePointsTarget center.Z.toGrp (CommGroupScheme.groupHom identify.hom)
      (CommAlgCat.of F (Adeles F)) z)
  compat : ∃ e eR, S.IsStarEmbedding Z e ∧ base.setting.IsStarEmbedding center eR ∧
    eR ≫ base.star.hom ≫ r = CommGroupScheme.groupHom identify.hom ≫ e
  datum : base.setting.Datum
  elliptic : base.setting.IsEllipticOutside V datum
  group : Realization datum
  relevant : group.IsRelevant
  setup : TransferSetup group character
  unramified : setup.aux.IsUnramifiedOutside V
  indices : StableIndices setup.targetCharacter V

namespace LeviDatum
variable (D : LeviDatum ζ V r)

/-- The image of the group of the Levi datum inside the ambient L-group. -/
def image : Subgroup (ComplexGL S.L.n × S.W) :=
  (D.datum.datum.group.comap D.base.setting.L.group.subtype).map D.incl

/-- Identification of the inverse image of the induced Levi with the
chosen extension of the fixed endoscopic group of the Levi. -/
structure AuxiliaryLevi {J : SourceTests S ζ V} {C : ZCover S} (A : InducedDatum J C) where
  sub : D.group.group.G ⟶ A.group.group.G
  levi : IsLeviIn sub
  lift : D.setup.aux.group.G ⟶ A.setup.aux.group.G
  lifted : IsLeviIn lift
  preimage : IsPullback lift (D.setup.aux.projection D.setup.aux.index)
    (A.setup.aux.projection A.setup.aux.index) sub
  center : D.setup.central.embed ≫ sub =
    CommGroupScheme.groupHom D.identify.hom ≫ A.setup.central.embed

end LeviDatum

/-- Realization of the full marked coset in a common dual torus. The
elliptic support is finite, with no quotient by equivalences of ambient data. -/
structure Marking (D : LeviDatum ζ V r) (J : SourceTests S ζ V) (C : ZCover S) where
  H : Type
  [comm : CommGroup H]
  torus : H →* ComplexGL S.L.n
  injective : Function.Injective torus
  params : LiftCoset H
  ambientCenter : params.fixedG.map torus = Coefficient.fixedG S.L.untwisted
  leviCenter : ∀ z, z ∈ params.fixedM.map torus ↔ ∃ y ∈
    Coefficient.fixedG D.base.setting.L.untwisted,
    ∃ x : D.base.setting.L.group, x.val = (y, 1) ∧ D.incl x = (z, 1)
  parameter : ∃ x : D.base.setting.L.group,
    x.val = (D.datum.datum.s, 1) ∧ D.incl x = (torus params.s, 1)
  family : params.Lift → InducedDatum J C
  representative : ∀ x, ∃ t, QuotientGroup.mk t = x.val ∧ (family x).datum.datum.s = torus t
  generated : ∀ x, (family x).datum.datum.group =
    D.image ⊔ (family x).datum.datum.dual.map (MonoidHom.inl _ S.W)
  aux : ∀ x, D.AuxiliaryLevi (family x)
  finite : {x | (family x).datum.datum.IsElliptic}.Finite

attribute [instance] Marking.comm

namespace Marking
variable {D : LeviDatum ζ V r} {J : SourceTests S ζ V} {C : ZCover S} (P : Marking D J C)

abbrev pos (x : P.params.Lift) : P.H ⧸ P.params.fixedG := x.val

/-- Marked elliptic parameters in the sum defining the form. -/
def support : Finset P.params.Lift := P.finite.toFinset

/-- Relative endoscopic coefficient, in ambient then Levi order. -/
def weight (x : P.params.Lift) : ℚ :=
  Coefficient.iLevi (P.family x).datum.datum D.datum.datum

end Marking
end Langlands.Stabilization.Vanishing
