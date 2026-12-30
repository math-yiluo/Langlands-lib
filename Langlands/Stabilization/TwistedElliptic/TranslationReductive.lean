import Langlands.Stabilization.TwistedElliptic.SemisimpleFixed
import Langlands.Stabilization.TwistedElliptic.GlobalTranslation
import Langlands.Stabilization.TwistedElliptic.TranslationCentre

/-! # Reductivity and elliptic global data for translations with a section -/

noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GeometricRoot Elliptic Elliptic.DualRealization Elliptic.AdelicLocalization
  Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter ClassFieldTheory.Global
  TorusDual TorusClass Coefficient StandardModel
open Elliptic.GlobalTateNakayama TorusClass.AtLevel
open _root_.Langlands.Global
open private refl from Langlands.Stabilization.TwistedElliptic.MatrixClasses

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {A : EllipticEndoscopy L} {Idx : Type*} {V : Idx → Type*}
  [∀ j, Group (V j)] [∀ j, TopologicalSpace (V j)]

section General

variable {W : Type*} [Group W] [TopologicalSpace W]

omit [NumberField F] [TopologicalSpace W] in
/-- A dual model rules out all normal unipotent subgroups of the kernel,
including the connected algebraic ones in the matrix reductivity test. -/
theorem MatrixRealization.reductive {n : ℕ} {R : Subgroup (ComplexGL n × W)}
    {p : W →* Gal(AlgebraicClosure F/F)} {G : GroupScheme (Spec (CommRingCat.of F))}
    (J : MatrixRealization p G R) : Reductive (MatrixRealization.kernel R) := by
  unfold kernel
  rw [← J.dual_eq]
  let C : MatrixLGroup Gal(AlgebraicClosure F/F) := ⟨n, J.extension, J.connected⟩
  refine ⟨J.model.algebraic, ?_⟩
  intro H hH _ _ hn hu
  have h : H.comap C.dual.subtype = ⊥ := by
    apply J.model.reductive
    · exact ⟨fun u h g => hn g.val g.property u.val h⟩
    · exact fun u h => hu u.val h
  apply eq_bot_iff.mpr
  intro g hg
  have hm : (⟨g, hH hg⟩ : C.dual) ∈ H.comap C.dual.subtype := hg
  rw [h, Subgroup.mem_bot] at hm
  exact Subgroup.mem_bot.mpr (congrArg Subtype.val hm)

namespace MatrixPairing

variable {B : TwistedMatrixLGroup W} {b : W → ComplexGL B.n} {U : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U) (i : ∀ j, V j →ₜ* W)
  {z z' : cycles P.projection (A.E.torus.R.r ≫ A.E.torus.R.v)}
  (M : FullLift P.projection A.E.torus z) (N : FullLift P.projection A.E.torus z')

omit [TopologicalSpace W] in
private theorem coset_normalizes_dual {s : ComplexGL B.n} (hs : s * B.twist⁻¹ ∈ B.dual)
    (g : ComplexGL B.n) (hg : g ∈ B.dual) : s * g * s⁻¹ ∈ B.dual := by
  have h := B.twist_conj (g, 1) hg
  change (B.twist * g * B.twist⁻¹, (1 : W) * 1 * 1⁻¹) ∈ B.group at h
  rw [one_mul, inv_one, mul_one] at h
  have ht : B.twist * g * B.twist⁻¹ ∈ B.dual := h
  have e := B.dual.mul_mem (B.dual.mul_mem hs ht) (B.dual.inv_mem hs)
  convert e using 1
  group

/-- Reductivity holds before any choice of a compatible section. -/
theorem translatedH_reductive (hP : P.AmbientMarking) : Reductive (P.translatedH M) := by
  have hc : neutral B.dual = B.dual := by
    apply SetLike.coe_injective
    rw [Delta.neutral_eq]
    exact B.connected.isPreconnected.connectedComponentIn B.dual.one_mem
  have hr : Reductive B.dual := P.ambient.reductive
  have h := SemisimpleFixed.reductive hr hc (coset_normalizes_dual (P.translatedS_mem M))
    (P.translatedS_semisimple M hP)
  rw [cent, hc] at h
  exact h

local notation "f₀" => A.E.torus.R.r ≫ A.E.torus.R.v

/-- The global datum attached to a locally admissible translation and section. -/
def ellipticGlobal (hP : P.AmbientMarking) (h : classOf P.projection f₀ z ∈ P.localKernel i)
    (D : P.TranslationSection M) : {Y : GlobalEndoscopicDatum B b i // Y.datum.IsElliptic} :=
  ⟨P.translatedGlobal i M hP P.cocycle h D, P.translatedDatum_isElliptic M hP (refl _) D⟩

theorem ellipticGlobal_equivalence_iff (hP : P.AmbientMarking)
    (h : classOf P.projection f₀ z ∈ P.localKernel i)
    (h' : classOf P.projection f₀ z' ∈ P.localKernel i)
    (D : P.TranslationSection M) (E : P.TranslationSection N) :
    (∃ x ∈ Subgroup.centralizer (P.mark.range : Set _),
      (P.ellipticGlobal i M hP h D).val.IsEquivalence (P.ellipticGlobal i N hP h' E).val x) ↔
      classOf P.projection f₀ z = classOf P.projection f₀ z' :=
  P.translatedGlobal_equivalence_iff i M N hP P.cocycle (P.translatedH_reductive N hP) h h' D E

end MatrixPairing
end General

namespace MatrixPairing.CharacterLift

attribute [local instance] relativeIdeleClassAction FiniteGaloisLayer.galoisTopology levelFintype
  WeilTower.absolute_baire

variable {h₀ : FundamentalClass.Restriction arithmeticClasses}
  {S : WeilMapSystem arithmeticClasses F (AlgebraicClosure F) h₀}
  {B : TwistedMatrixLGroup S.WeilGroup} {b : S.WeilGroup → ComplexGL B.n} {U : EndoscopicDatum B b}
  {P : MatrixPairing A.E.torus A.M.group U} {hp : P.projection = S.toGalois.toMonoidHom} {K : Level F}
  (i : ∀ j, V j →ₜ* S.WeilGroup) {χ ψ : A.E.torus.R.K} (R : CharacterLift S P hp K χ)
  (R' : CharacterLift S P hp K ψ) (hP : P.AmbientMarking)
  (h : χ ∈ P.localCharacters S hp K i) (h' : ψ ∈ P.localCharacters S hp K i)
  (D : P.TranslationSection R.M) (E : P.TranslationSection R'.M)

theorem isElliptic : (R.globalDatum i hP P.cocycle h D).datum.IsElliptic :=
  P.translatedDatum_isElliptic R.M hP (refl _) D

theorem marked_iff :
    (∃ x ∈ Subgroup.centralizer (P.mark.range : Set _),
      (R.globalDatum i hP P.cocycle h D).IsEquivalence (R'.globalDatum i hP P.cocycle h' E) x) ↔
      χ = ψ :=
  R.global_equivalence_iff i R' hP P.cocycle h h' D E (P.translatedH_reductive R'.M hP)

end MatrixPairing.CharacterLift
end Langlands.Stabilization.TwistedElliptic
