import Langlands.Stabilization.StandardModel.SiteParity
import Langlands.Stabilization.StandardModel.ComponentForms
import Langlands.Stabilization.Global.HeckeParameter
import Langlands.Stabilization.Global.HeckeMultiplicity
import Langlands.GroupScheme.GeneralLinear

/-! # Descent at the opposite site of several double blocks -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Tempered.WeakGlobalization

namespace Langlands.Stabilization.StandardModel
open Global Global.HeckeData Endoscopy.Generic ParameterImage
universe i w u j v t z

namespace SiteLevi
variable {I : Type i} [Fintype I] {W : Type w} [Group W] [TopologicalSpace W]
  {D : LocalData I W} {C : CuspidalData.{u}} (A : D.Simple C)

/-- Each general linear factor carries the single corresponding simple entry. -/
def single (a : I) : LinearParameters C (D.rank a) :=
  ⟨⟨{A.entry a}, by simp [degree, Block.degree, LocalData.Simple.entry]⟩, by
    change dual C {A.entry a} = {A.entry a}
    simp [dual, dualBlock, LocalData.Simple.entry, A.fixed]⟩

/-- Ordinary discrete data at a simple lower general linear label. The
isotypic part and its multiplicity refer to the canonical regular action. -/
structure Factor (E : Type) [Field E] [NumberField E] (a : I) where
  X : HeckeStage E
  generalLinear : Nonempty (X.G ≅ GeneralLinear.groupScheme (Fin (D.rank a)) (CommRingCat.of E))
  [affine : IsAffineHom X.G.X.hom]
  [finiteType : LocallyOfFiniteType X.G.X.hom]
  Φ : HeckeParameter X E C (D.rank a)
  δ : HeckeDiscrete X
  part : δ.parts id (Φ.t (single A a)) (Φ.c (single A a))
  onlyPart : ∀ b : δ.parts id (Φ.t (single A a)) (Φ.c (single A a)), b = part
  multiplicity : δ.mult part.val = 1
  R : X.D.space →ₗ[ℂ] ℂ
  trace : δ.IsTrace id (Φ.t (single A a)) (Φ.c (single A a)) R
  stable : X.Stable R

attribute [instance] Factor.affine Factor.finiteType

variable {E : Type} [Field E] [NumberField E] {A}
  (B : ∀ a, Factor A E a)

/-- Finite sums of pure Levi tests. Equality of the sums of orbital products
is required, allowing the two decompositions to be different. -/
def Matching {k l : ℕ} (f : Fin k → ∀ a, (B a).X.D.space)
    (g : Fin l → ∀ a, (B a).X.D.space) : Prop :=
  ∀ x : ∀ a, (B a).X.Regular,
    ∑ r, ∏ a, (B a).X.stable (f r a) (x a) = ∑ r, ∏ a, (B a).X.stable (g r a) (x a)

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {H : HeckeData F G} {σ : Symmetries F G} {p : FinitePlace F}
  {W₀ : Type t} [Group W₀] {L : MatrixLGroup W₀} {P : Type z} [Group P]
  {ψ : ParameterImage L P} (X : ComponentForms ψ H σ p)

/-- Descent of the two identity-component representatives to the proper Levi.
The operator side uses single-copy characters and the endoscopic side uses
the stable lower discrete distributions. -/
def Descends : Prop :=
  ∀ (f : H.localTests σ (.inr p)) (g : H.awayTests σ (.inr p)),
    ∃ (k l : ℕ) (s : Fin k → ∀ a, (B a).X.D.space) (r : Fin l → ∀ a, (B a).X.D.space),
      Matching B s r ∧
      X.opHere 1 f * X.opAway 1 g =
        ∑ b, ∏ a, (B a).δ.character (B a).part.val (s b a) ∧
      X.endoHere 1 f * X.endoAway 1 g = ∑ b, ∏ a, (B a).R (r b a)

/-- Change the sign test to that of the receiving group. -/
def signsAt (D : LocalData I W) (p : Bool) : Signs I :=
  { D.signs with good := fun a => D.sign a = p, special := match D.series with
      | .arthur => !p
      | .mok => false }

end SiteLevi

/-- Intertwining at the possible second site once there are several blocks. -/
def SiteLeviStatement : Prop :=
  HeckeMultiplicityStatement.{0} → ∀ (hs : FinitePlaceProductStatement)
    {I : Type i} [Fintype I] {W : Type w} [Group W] [TopologicalSpace W]
    {D : LocalData I W} {C : CuspidalData.{u}} {J : Type j} {Ω : Type v} [AddCommGroup Ω]
    {U : SiteParity.Data C J Ω} {A : D.Simple C} {e b : J} {regime : Regime},
    SiteParity.Second U A e b regime → 2 ≤ Fintype.card I →
    ∀ {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
      {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
      {H : HeckeData F G} {σ : Symmetries F G} {p : FinitePlace F}
      {W₀ : Type t} [Group W₀] {L : MatrixLGroup W₀} {P : Type z} [Group P]
      {ψ : ParameterImage L P} (X : ComponentForms ψ H σ p),
      Determinants (SiteLevi.signsAt D (U.target b)) ψ →
      ∀ B : ∀ a, SiteLevi.Factor A E a, SiteLevi.Descends B X →
        Subsingleton ψ.Components ∧ (∀ a f, (B a).δ.character (B a).part.val f = (B a).R f) ∧
        ∀ x, X.op hs x = X.endo hs (ψ.s * x)

end Langlands.Stabilization.StandardModel
