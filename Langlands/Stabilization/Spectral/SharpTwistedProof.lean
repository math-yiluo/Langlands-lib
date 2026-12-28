import Langlands.Stabilization.Spectral.SharpTwisted
import Langlands.Stabilization.Spectral.SharpProjectionProof
import Langlands.Stabilization.Spectral.SharpOrdinaryProof
import Langlands.Stabilization.Spectral.SharpTorusProof

/-! # Vanishing of the spherical contribution in twisted elliptic transfer -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral

open GroupScheme Endoscopy.SimultaneousTransfer

universe u w

namespace Sharp

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {D : Diagram.{u,u,w}} {A : LocalAction θ D} {P : LocalTransfer A 1}
  {e : D.E} {K : Subgroup (rationalPoints G)}

theorem SplitCharacter.trivial (C : SplitCharacter P e)
    (h : P.omegaSharp e = trivialExtension θ) : ∀ w, C.lift.parameter w = 1 := by
  have hp : (⟨C.lift.parameter, C.belongs⟩ : C.parameters) = 1 := by
    apply C.faithful
    rw [C.transfer, h, map_one]
    rfl
  exact congrFun (congrArg (fun p : C.parameters => p.val) hp)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem OrdinaryTarget.stable_average (B : OrdinaryTarget P e) (s : B.action.Representatives)
    (g : B.diagram.source.Q) :
    B.stable (B.action.project s (trivialExtension (Iso.refl B.H)) g) = B.stable g := by
  have hn : (Fintype.card B.action.Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [LocalAction.project, trivialExtension, MonoidHom.one_apply, Units.val_one,
    one_smul, map_smul, map_sum, B.invariant, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hn, one_smul]

variable [CharZero F]

theorem OrdinaryTarget.zero_on_spherical (B : OrdinaryTarget P e)
    (hH : ¬ IsTorus B.H) {l : (D.stable (D.top e)).Q →ₗ[ℂ] ℂ} (hl : B.IsElliptic l)
    {g : B.diagram.source.Q} (hg : B.action.Spherical B.compact g) : l (B.stable g) = 0 := by
  let s : B.action.Representatives :=
    ⟨Function.surjInv B.action.onto, Function.rightInverse_surjInv B.action.onto⟩
  obtain ⟨φ, hφ⟩ := hl
  rw [← B.stable_average s, hφ, (sharpOrdinary B.spectrum s g).2.1 hH hg, map_zero]

namespace TwistedSpectrum

variable [IsAffine G.X.left] (B : TwistedSpectrum P K)

theorem projected (s : A.Representatives) (f : D.source.Q) (ξ : Extension θ 1) (i : B.Triplet) :
    B.elliptic (A.project s ξ f) i =
      ∑ᶠ e, if P.omegaSharp e = ξ then B.component i e (P.T f e) else 0 := by
  unfold elliptic
  rw [B.expansion]
  apply finsum_congr
  intro e
  rw [((sharpProjection A P s f).2.2 ξ).1 e]
  split <;> simp

omit [IsAffine G.X.left] [CharZero F] in
theorem target_nontoral (hG : ¬ IsTorus G) (e : D.E) (he : P.omegaSharp e = trivialExtension θ) :
    ¬ IsTorus (B.target e).H := by
  intro ht
  let C := B.character e
  apply hG
  apply C.identifies
  exact (sharpTorus C.lift (C.trivial he)).2 (P.elliptic e) ((B.target e).commutes ht)

theorem spherical_zero (s : A.Representatives) (f : D.source.Q) (hG : ¬ IsTorus G)
    (hf : A.Spherical K f) : B.elliptic (A.project s (trivialExtension θ) f) = 0 := by
  let _ := Fintype.ofFinite D.E
  funext i
  rw [B.projected, finsum_eq_sum_of_fintype]
  apply Finset.sum_eq_zero
  intro e _
  split
  · next he =>
      rcases B.spherical f hf e with hz | ⟨g, hg, hg'⟩
      · rw [hz, map_zero]
      · rw [← hg']
        exact (B.target e).zero_on_spherical (B.target_nontoral hG e he)
          (B.elliptic_component i e) hg
  · rfl

end TwistedSpectrum

end Sharp

theorem sharpTwisted : SharpTwistedStatement.{u,w} := by
  intro F _ _ _ _ _ G _ θ D A P K B s f
  exact ⟨B.projected s f, B.target_nontoral, B.spherical_zero s f,
    fun hG hu => B.spherical_zero s f hG hu.spherical⟩

end Langlands.Stabilization.Spectral
