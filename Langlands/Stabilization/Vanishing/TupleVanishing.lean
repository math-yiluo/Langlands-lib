import Langlands.Stabilization.Vanishing.OrbitCancellation

/-! # The splitting coefficient and the sum for one Levi tuple -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical
open Langlands.Stabilization.Geometric Langlands.Endoscopy.Global
open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.LocalDuality

namespace Langlands.Stabilization.Vanishing

variable {F : Type} [Field F] [NumberField F] {S : Setting F}
  {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {V : Finset (Place F)}
  {R : GroupScheme (Spec (CommRingCat.of F))} {r : R ⟶ S.twist.star.G}
  {Λ T : Type*} [CommGroup T] {pos : Λ → T}

/-- A rational Levi of the quasi-split group above the fixed rational Levi. -/
structure IntermediateLevi (r : R ⟶ S.twist.star.G) where
  L : Component F
  incl : L.G ⟶ S.twist.star.G
  levi : IsLeviIn incl
  sub : R ⟶ L.G
  subLevi : IsLeviIn sub
  factor : sub ≫ incl = r

/-- Localization in the quasi-split component of the enlarged multiple group. -/
def IntermediateLevi.Localizes (M : IntermediateLevi r) {v : Place F} (m : LocalLevi S v) : Prop :=
  ∃ e : (GroupScheme.baseChange (algebraBaseMap F (AtPlace F v))).obj M.L.G ≅ m.L.G,
    e.hom ≫ m.incl = (GroupScheme.baseChange (algebraBaseMap F (AtPlace F v))).map M.incl ≫
      ((S.twist.enlargedMap v).component none).iso.hom ≫
        eqToHom (congrArg (fun j => ((S.twist.localTwist v).enlarged.component j).G)
          (S.twist.star_index v))

/-- Real coordinates for the duals of the Levi spaces in one model of the dual group. -/
structure LeviDirections {I E : Type*} [AddCommGroup E] [Module ℝ E]
    (U : Submodule ℝ E) (W : I → Submodule ℝ E) {D : BasedDatum.{0,0,0}}
    {Γ : Type} [Group Γ] (A : LeviCentres D Γ I) where
  c : E →ₗ[ℝ] DualDirections D
  small : LinearMap.range c = torusDirections D A.small.fixed
  common : (torusDirections D A.common).comap c = U
  middle : ∀ i, (torusDirections D (A.central i)).comap c = W i

variable [Nonempty ↥V]

/-- The rational tuple, real spaces, ordinary and simply connected dual
coordinates, arithmetic and marking of the full global parameter coset. -/
structure PlacedTuple (r : R ⟶ S.twist.star.G) (V : Finset (Place F)) [Nonempty ↥V]
    (pos : Λ → T) where
  levi : V → IntermediateLevi r
  E : Type
  [add : AddCommGroup E]
  [mod : Module ℝ E]
  U : Submodule ℝ E
  W : V → Submodule ℝ E
  inc : ∀ i, U ≤ W i
  Γ : Type
  [grp : Group Γ]
  q : SplittingAction F Γ
  Dsc : BasedDatum.{0,0,0}
  D : BasedDatum.{0,0,0}
  A : LeviCentres Dsc Γ V
  B : LeviCentres D Γ V
  cover : LeviCover A B
  sc : LeviDirections U W A
  ordinary : LeviDirections U W B
  arith : LeviArithmetic A q S.twist r
  s : DualTorus D
  mark : Λ ≃ (B.params s).Lift
  coord : (DualTorus D ⧸ (B.params s).fixedG) ≃* T
  position : ∀ x, pos x = coord (mark x).val

attribute [instance] PlacedTuple.add PlacedTuple.mod PlacedTuple.grp

namespace PlacedTuple

variable (M : PlacedTuple r V pos)

/-- The dual form of the isomorphism on p. 116. -/
def Active : Prop := Function.Bijective (splittingDiagonal M.U M.W M.inc)

def decomposition (i : V) := (atPlace S.G M.q i.val).range

/-- Projection to the tuple of cosets modulo the locally fixed Levi centres. -/
def project (x : Λ) := fun i => (M.B.projection M.s i (M.decomposition i)).project (M.mark x)

abbrev Image := Set.range M.project

def label (x : Λ) : M.Image := ⟨M.project x, x, rfl⟩

abbrev Fibre (l : M.Image) := {x // M.label x = l}

/-- The image on representatives of the action of (9.3). -/
def OnRepresentatives (shift : M.A.quotient →* T) : Prop :=
  ∀ z : M.A.joint, shift (M.A.classOf z) = M.coord (QuotientGroup.mk (dualProjection M.cover.p z.val))

/-- Fixed auxiliary data and the external transfer laws on each projected tuple. -/
structure Transfers (J : SourceTests S ζ V) (ambient : Λ → Ambient S ζ) (C : ZCover S) where
  fibre : ∀ l : M.Image, LeviFibre J (fun x : M.Fibre l => ambient x.val)
  localization : ∀ l i, (M.levi i).Localizes ((fibre l).L.atPlace i)
  comparison : ∀ shift, M.OnRepresentatives shift → ∀ l,
    (fibre l).Compatible C (fun x => pos x.val) M.A M.q M.arith shift

namespace Transfers

variable {M} {J : SourceTests S ζ V} {ambient : Λ → Ambient S ζ} {C : ZCover S}
  (Y : M.Transfers J ambient C)

abbrev Forms := ∀ l, (Y.fibre l).W →ₗ[ℂ] ℂ

def term (d : Y.Forms) (x : Λ) : J.Test →ₗ[ℂ] ℂ :=
  (Y.fibre (M.label x)).evaluate (d (M.label x)) ⟨x, rfl⟩

end Transfers
end PlacedTuple

/-- Every active tuple gives zero on any finite union of complete orbits. -/
def TupleVanishingStatement {F : Type} [Field F] [NumberField F] {S : Setting F}
    {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {V : Finset (Place F)} [Nonempty ↥V]
    {R : GroupScheme (Spec (CommRingCat.of F))} (r : R ⟶ S.twist.star.G)
    (_hr : IsLeviIn r) (_missing : ¬ ComesFrom S.twist r)
    {Λ T : Type*} [CommGroup T] (pos : Λ → T) (M : PlacedTuple r V pos) (_hs : M.Active)
    {J : SourceTests S ζ V} {ambient : Λ → Ambient S ζ} {C : ZCover S}
    (Y : M.Transfers J ambient C) : Prop :=
  Finite M.A.quotient ∧ ∃ shift : M.A.quotient →* T, M.OnRepresentatives shift ∧
    ∀ U : Finset Λ, (∀ x ∈ U, ∀ a, ∀ y, pos y = pos x * shift a → y ∈ U) →
    ∀ (d : Y.Forms) (f : J.Test), ∑ x ∈ U, Y.term d x f = 0

end Langlands.Stabilization.Vanishing
