import Langlands.TraceFormula.Ordinary.ProjectedTests
import Langlands.TraceFormula.Ordinary.CentralSpectrum

/-! # Ordinary geometric and radius distributions at a finite set of places -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.QuotientIntegration

namespace Langlands.TraceFormula.Ordinary

universe u

/-- Geometric data for one group, independent of the level. The subgroup
`Γ` in the central kernel models the rational central image. -/
structure GlobalInput (F : Type) [Field F] [NumberField F] where
  G : GroupScheme (Spec (CommRingCat.of F))
  [affineHom : IsAffineHom G.X.hom]
  [affine : IsAffine G.X.left]
  [finiteType : LocallyOfFiniteType G.X.hom]
  d : ℕ
  smooth : SmoothOfRelativeDimension d G.X.hom
  T : Truncation.Data F G
  A : CentralDatum F G
  Γ : Subgroup (CentralFibre.kernel A.Z)
  [measurable : MeasurableSpace (LeftQuotient Γ)]
  [borel : BorelSpace (LeftQuotient Γ)]
  dq : Measure (LeftQuotient Γ)
  [prob : IsProbabilityMeasure dq]
  right : ∀ z, MeasurePreserving (rightTranslate Γ z) dq dq
  trivial : ∀ b : Γ, A.ζ (CentralFibre.inclusion A.Z b.val) = 1

namespace GlobalInput

attribute [local instance] affineHom affine finiteType measurable borel prob CentralDatum.invariant

variable {F : Type} [Field F] [NumberField F] (B : GlobalInput F)

/-- The unrefined cuspidal terms with their infinitesimal characters. -/
structure Spectrum where
  X : Type u
  terms : CentralSeries B.A.D B.A.Z B.Γ B.A.dz X
  C : ArchCartanFrame F B.G B.smooth
  ν : X → TwistedDiscrete.CanonicalInfinitesimalCharacter F B.G B.smooth

variable (P : B.Spectrum) (L : B.A.Level)

/-- Central projection of the geometric value for `f × u^V`. -/
def J (f : L.space) : ℂ :=
  B.T.projectedJ B.A.Z B.Γ B.dq B.A.ζ (L.lift f).val

/-- Central projection at a single infinitesimal character radius. -/
def JAt (t : ℝ) (f : L.space) : ℂ :=
  B.A.D.projectedJAt B.smooth P.C P.ν P.terms.J B.A.Z B.A.central B.Γ B.dq B.A.ζ t (L.lift f)

theorem JAt_neg {t : ℝ} (ht : t < 0) (f : L.space) : B.JAt P L t f = 0 :=
  B.A.D.projectedJAt_neg B.smooth P.C P.ν P.terms.J B.A.Z B.A.central B.Γ B.dq B.A.ζ ht _

theorem J_compare (L' : B.A.Level) {f : L.space} {g : L'.space}
    (he : (L.adelic f).val = (L'.adelic g).val) : B.J L f = B.J L' g := by
  unfold J
  rw [L.lift_eq L' he]

theorem JAt_compare (L' : B.A.Level) {f : L.space} {g : L'.space}
    (he : (L.adelic f).val = (L'.adelic g).val) (t : ℝ) :
    B.JAt P L t f = B.JAt P L' t g := by
  unfold JAt
  rw [L.lift_eq L' he]

variable (hJ : ∀ g : B.A.D.normOne, HasSum (fun i => P.terms.J i g) (B.T.normOneJ g.val))

include hJ in
theorem J_eq (f : L.space) (g : B.A.D.normOne) (hg : B.A.project g = (L.adelic f).val) :
    B.J L f = B.T.projectedJ B.A.Z B.Γ B.dq B.A.ζ g.val :=
  P.terms.projectedJ_congr B.A.ζ B.smooth B.A.central B.dq B.right B.A.continuous B.trivial
    B.T hJ ((L.project_lift f).trans hg.symm)

include hJ in
theorem JAt_eq (t : ℝ) (f : L.space) (g : B.A.D.normOne)
    (hg : B.A.project g = (L.adelic f).val) :
    B.JAt P L t f =
      B.A.D.projectedJAt B.smooth P.C P.ν P.terms.J B.A.Z B.A.central B.Γ B.dq B.A.ζ t g :=
  P.terms.projectedJAt_congr B.A.ζ B.smooth B.A.central B.dq B.right B.A.continuous B.trivial
    P.C P.ν t ((hJ (L.lift f)).summable.subtype _) ((hJ g).summable.subtype _)
    ((L.project_lift f).trans hg.symm)

include hJ in
theorem hasSum_JAt (f : L.space) : HasSum (fun t => B.JAt P L t f) (B.J L f) :=
  P.terms.hasSum_projectedJAt B.A.ζ B.smooth B.A.central B.dq B.right B.A.continuous B.trivial
    P.C P.ν B.T hJ (L.lift f)

include hJ in
theorem summable_norm_JAt (f : L.space) : Summable fun t => ‖B.JAt P L t f‖ :=
  (B.hasSum_JAt P L hJ f).summable.norm

/-- The projected radius distribution as a linear form. -/
def JAtLinear (h : ∀ g : B.A.D.normOne, HasSum (fun i => P.terms.J i g) (B.T.normOneJ g.val))
    (t : ℝ) : L.space →ₗ[ℂ] ℂ :=
  (B.A.D.radiusJLinear B.smooth P.C P.ν (P.terms.selected B.A.ζ) t
    (fun g => (P.terms.summable_selected B.A.ζ g (h g).summable).subtype _)).comp L.lift

theorem JAtLinear_apply (f : L.space) (t : ℝ) : B.JAtLinear P L hJ t f = B.JAt P L t f :=
  (P.terms.projectedJAt_eq B.A.ζ B.smooth B.A.central B.dq B.right B.A.continuous B.trivial
    P.C P.ν t (L.lift f) ((hJ _).summable.subtype _)).symm

include hJ in
theorem hasSum_JAtLinear (f : L.space) : HasSum (fun t => B.JAtLinear P L hJ t f) (B.J L f) := by
  simp only [JAtLinear_apply]
  exact B.hasSum_JAt P L hJ f

/-- Linearity of the geometric average by summing the linear radius terms. -/
def JLinear (h : ∀ g : B.A.D.normOne, HasSum (fun i => P.terms.J i g) (B.T.normOneJ g.val)) :
    L.space →ₗ[ℂ] ℂ where
  toFun := B.J L
  map_add' f g := by
    have he := B.hasSum_JAtLinear P L h (f + g)
    simp only [map_add] at he
    exact he.unique ((B.hasSum_JAtLinear P L h f).add (B.hasSum_JAtLinear P L h g))
  map_smul' c f := by
    have he := B.hasSum_JAtLinear P L h (c • f)
    simp only [map_smul] at he
    exact he.unique ((B.hasSum_JAtLinear P L h f).const_smul c)

theorem JLinear_apply (f : L.space) : B.JLinear P L hJ f = B.J L f := rfl

end GlobalInput
end Langlands.TraceFormula.Ordinary
