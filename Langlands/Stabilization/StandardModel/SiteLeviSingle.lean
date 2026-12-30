import Langlands.Stabilization.StandardModel.SiteLevi

/-! # Proper Levi descent when the component group is trivial -/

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
universe i w u t z

/-- The comparison for the identity component requires no lower bound on the number of factors. -/
def SiteLeviSingleStatement : Prop :=
  HeckeMultiplicityStatement.{0} → ∀ (hs : FinitePlaceProductStatement)
    {I : Type i} [Fintype I] {W : Type w} [Group W] [TopologicalSpace W]
    {D : LocalData I W} {C : CuspidalData.{u}} {A : D.Simple C}
    {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
      {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
      {H : HeckeData F G} {σ : Symmetries F G} {p : FinitePlace F}
      {W₀ : Type t} [Group W₀] {L : MatrixLGroup W₀} {P : Type z} [Group P]
      {ψ : ParameterImage L P} (X : ComponentForms ψ H σ p),
      Subsingleton ψ.Components →
      ∀ B : ∀ a, SiteLevi.Factor A E a, SiteLevi.Descends B X →
        (∀ a f, (B a).δ.character (B a).part.val f = (B a).R f) ∧
        ∀ x, X.op hs x = X.endo hs (ψ.s * x)

end Langlands.Stabilization.StandardModel
