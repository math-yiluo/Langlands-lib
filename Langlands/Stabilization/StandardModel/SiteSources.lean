import Langlands.Stabilization.StandardModel.SiteParity
import Langlands.Stabilization.Global.HeckeSimpleSystems

/-! # Site conditions from the lower spectral terms -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2200000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Tempered.WeakGlobalization
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.Stabilization.Global HeckeSpectrum

namespace Langlands.Stabilization.StandardModel
open SiteParity
universe i w u j v
namespace SiteSources
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
  [Algebra F E] {C : CuspidalData.{u}} {n : ℕ} {X : HeckeStage F}
  {I : Type i} [Fintype I] {W : Type w} [Group W] [TopologicalSpace W]
  {D : LocalData I W} {J : Type j} {Ω : Type v} [AddCommGroup Ω]
  (P : SiteParity.Data C J Ω) (A : D.Simple C) (b : J)
  (Φ : HeckeParameter X E C n) (R : HeckeRanks F E C) (φ : LinearParameters C n)

/-- Tensor expansion of one proper stable value. The parity and character
rules refer to the two transported lower sums of the very same term. -/
def Product (z : ℂ) : Prop :=
  ∃ (K : Type) (L M : K → HeckeLower R n)
    (p : ∀ k, TensorProduct ℂ (L k).SymmetricTests (M k).SymmetricTests),
    HasSum (fun k => (L k).pairing (M k) (p k)) z ∧
    ∀ k, (L k).n + (M k).n = n ∧ ((L k).Stable → (M k).Stable →
      ∀ s ∈ (L k).summands, ∀ r ∈ (M k).summands,
        Φ.Reads (Φ.t φ) (Φ.c φ) (fun a => Φ.arch s a + Φ.arch r a)
          (fun a => Φ.poly s a * Φ.poly r a) ∧
        P.det s + P.det r = P.character b ∧ Allows A (P.target b) s ∧ Allows A (P.target b) r)

/-- Induction on the actual selected spaces of the fibre. In the absence of
a residual group the required determinant character is trivial. -/
def Inducing {Y : HeckeStage F} [IsAffineHom Y.G.X.hom] [LocallyOfFiniteType Y.G.X.hom]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {κ : Type} (H : HeckeLevi Y V κ) {S : Finset (FinitePlace F)} (δ : HeckeJoint Y S)
    (q : ↥(Y.U.CA Y.D) → X.U.CA X.D) : Prop :=
  ∀ a ∈ δ.fibre (q ∘ classOf) (Φ.t φ) (Φ.c φ), ∀ k : H.family.Pair,
    ∀ y ∈ (selected (δ.label a) Y.U.K S H.B (H.terms S)).selected k.1,
    ∃ s : FormalSum C.Class, 0 < degree s ∧
      let reads := fun r => Φ.Reads (Φ.t φ) (Φ.c φ)
        (fun x => Φ.arch s x + Φ.arch (dual C s) x + Φ.arch r x)
        (fun x => Φ.poly s x * Φ.poly (dual C s) x * Φ.poly r x)
      (2 * degree s = n ∧ reads 0 ∧ P.character b = 0) ∨
      ∃ L : HeckeLower R n, 2 * degree s + L.n = n ∧ L.Selected ∧
        ∀ r ∈ L.summands, reads r ∧ P.Supports A b r

/-- Detection rules at the chosen parameter. The last rule allows the
prediction to be indexed by any parameter with the same finite label. -/
structure Recognition : Prop where
  product : ∀ z, Product P A b Φ R φ z → z ≠ 0 → P.Supports A b A.param
  inducing : ∀ {Y : HeckeStage F} [IsAffineHom Y.G.X.hom] [LocallyOfFiniteType Y.G.X.hom]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {κ : Type} (H : HeckeLevi Y V κ) {S : Finset (FinitePlace F)} (δ : HeckeJoint Y S)
    (q : ↥(Y.U.CA Y.D) → X.U.CA X.D), Inducing P A b Φ R φ H δ q →
    ∀ a ∈ δ.fibre (q ∘ classOf) (Φ.t φ) (Φ.c φ), ∀ k : H.family.Pair,
    ((selected (δ.label a) Y.U.K S H.B (H.terms S)).selected k.1).Nonempty →
      P.Supports A b A.param
  prediction : ∀ ψ : LinearParameters C n, Φ.c ψ = Φ.c φ →
    P.Supports A b ψ.val.val → P.Supports A b A.param

end SiteSources

/-- Apply lower degree support before forgetting the site of the source. -/
def SiteSourcesStatement : Prop :=
  SiteParityStatement.{i,w,u,j,v} → HeckeBlocksStatement.{u} → HeckeInductionStatement.{u,0,0} →
  ∀ {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] {C : CuspidalData.{u}} {n : ℕ} {X : HeckeStage F}
    {I : Type i} [Fintype I] {W : Type w} [Group W] [TopologicalSpace W]
    {D : LocalData I W} {J : Type j} {Ω : Type v} [AddCommGroup Ω]
    (P : SiteParity.Data C J Ω) (A : D.Simple C) (Φ : HeckeParameter X E C n)
    (R : HeckeRanks F E C) (φ : LinearParameters C n),
    φ.val.val = A.param → R.Below n → Φ.Separates → Function.Injective Φ.c →
    ∀ b, SiteSources.Recognition P A b Φ R φ

end Langlands.Stabilization.StandardModel
