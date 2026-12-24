import Langlands.Stabilization.TwistedElliptic.OrbitalAverage

/-! # Stabilization of the twisted elliptic terms with simultaneous transfer -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer OrbitalAverage

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Labesse V.4.2 with transfer required on corresponding split-central translates
of each fixed pair of functions. The conclusion includes convergence and the passage
to averaged matching. -/
def EllipticStabilizationStatement : Prop :=
  ∃ ha : EndoscopicAutomorphismStatement.{u},
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L), IsQuasiSemisimple θ 1 → SplitRegular θ →
    ∀ (ω : Character G), TrivialOnRational ω →
      Nonempty (EllipticMeasures hG θ) ∧ Nonempty (StableMeasures hG θ) ∧
      (∃ Γ, IsGamma hG θ Γ) ∧ (∃ Q, IsEndoscopicSystem D ω Q) ∧
      ∀ Q : Set (EllipticEndoscopy L), IsEndoscopicSystem D ω Q →
      Nonempty ((B : Q) → B.val.Measures D ha) ∧
      ∀ (M : EllipticMeasures hG θ) (N : StableMeasures hG θ) (m : (B : Q) → B.val.Measures D ha)
        (Γ : Set (EllipticPoint hG θ)), IsGamma hG θ Γ →
        (∀ B : Q, 0 < (m B).coefficient M N) ∧
        ∀ (f : Test G) (g : (B : Q) → B.val.FunctionSpace D),
          IsTest hG f → (∀ B : Q, B.val.TestFunction D (g B)) →
          (∀ B : Q, MatchesTranslates (m B) f (g B)) →
          (∀ B : Q, (m B).AveragedMatching M (g B) f) ∧
          (Summable fun p : Γ => M.term ω f p.val) ∧
          EndoscopicExpansion.Identity M N m f g Γ ω

namespace EllipticStabilization

/-- Earlier results used to make all choices and derive the formula. -/
structure Inputs : Prop where
  automorphisms : EndoscopicAutomorphismStatement.{u}
  averaging : OrbitalAverage.Inputs.{u}
  partition : EndoscopicPartition.Inputs.{u}
  index : EndoscopicIndexStatement.{u}
  weyl : EndoscopicWeylStatement.{u}
  pairs : PairExpansionStatement.{u}
  rational : RationalExpansionStatement.{u}
  prestabilization : PrestabilizationStatement.{u}
  conorm : EndoscopicMeasureStatement.{u}
  tamagawa : ConnectedTamagawaStatement.{u}
  split : SplitMeasureStatement.{u}
  orbital : EndoscopicOrbitalStatement.{u}
  ellipticIndex : EllipticIndexStatement.{u}

theorem of_inputs (H : Inputs.{u}) : EllipticStabilizationStatement.{u} := by
  refine ⟨H.automorphisms, ?_⟩
  intro F _ _ G hG θ L D hθ hr ω hw
  obtain ⟨hM,hΓ,htrace⟩ := H.rational hG θ hθ hr
  refine ⟨hM,(H.prestabilization hG θ hθ hr).1,hΓ,
    EndoscopicPartition.exists_system H.partition.transport D ω,?_⟩
  intro Q hQ
  refine ⟨⟨fun B => Classical.choice (B.val.measures_exist D H.automorphisms hG hr
    H.conorm H.tamagawa H.split H.orbital H.averaging.homogeneous)⟩,?_⟩
  intro M N m Γ hΓ
  refine ⟨fun B => (m B).coefficient_pos M N H.averaging.centre H.weyl hr H.ellipticIndex,?_⟩
  intro f g hf hg h
  have hm := fun B : Q => averaged H.averaging hθ hr M (m B) hf (hg B) (h B)
  exact ⟨hm,(htrace M Γ hΓ ω f hw hf).2.2.1,
    EndoscopicExpansion.of_averaged_matching M N m f g H.partition H.index H.weyl
      H.averaging.centre H.pairs hθ hr hw hΓ hQ hf hm⟩

end EllipticStabilization

end Langlands.Stabilization.TwistedElliptic
