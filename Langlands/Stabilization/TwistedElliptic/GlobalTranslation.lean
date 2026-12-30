import Langlands.Stabilization.TwistedElliptic.CharacterLift
import Langlands.Stabilization.TwistedElliptic.LocalTranslation
import Langlands.Stabilization.TwistedElliptic.TranslationElliptic

/-! # Global translation with prescribed local central classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.Stabilization.TwistedElliptic.MatrixPairing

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

local notation "T₀" => A.E.torus
local notation "f₀" => A.E.torus.R.r ≫ A.E.torus.R.v

section General

variable {W : Type*} [Group W] [TopologicalSpace W]
  {B : TwistedMatrixLGroup W} {b : W → ComplexGL B.n} {U : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U) (i : ∀ j, V j →ₜ* W)
  {z z' : cycles P.projection (A.E.torus.R.r ≫ A.E.torus.R.v)}
  (M : FullLift P.projection A.E.torus z) (N : FullLift P.projection A.E.torus z')

/-- Classes whose ambient images are trivial on every specified local Weil group. -/
def localKernel : Subgroup (H1 P.projection f₀) :=
  ⨅ j, ((localClass P.projection (T₀).R.r (i j)).comp (ambientClass P.projection T₀)).ker

theorem mem_localKernel (c : H1 P.projection f₀) : c ∈ P.localKernel i ↔
    ∀ j, localClass P.projection (T₀).R.r (i j) (ambientClass P.projection T₀ c) = 1 :=
  Subgroup.mem_iInf

theorem translated_localClass_iff :
    MatrixClasses.LocalClass B b i (P.translatedCocycle M) ↔
    classOf P.projection f₀ z ∈ P.localKernel i := by
  rw [P.mem_localKernel]
  exact ⟨fun h j => (P.local_central_iff M (i j)).mp (h.2 j),
    fun h => ⟨P.translatedCocycle_crossed M,fun j => (P.local_central_iff M (i j)).mpr (h j)⟩⟩

/-- A single global matrix datum with the given class after every localization. -/
def translatedGlobal (hP : P.AmbientMarking) (hb : IsCocycle B.toMatrixLGroup b)
    (h : classOf P.projection f₀ z ∈ P.localKernel i) (D : P.TranslationSection M) :
    GlobalEndoscopicDatum B b i where
  isCocycle := hb
  cocycle := P.translatedCocycle M
  datum := P.translatedDatum M hP (refl _) D
  cocycle_eq := rfl
  locallyCohomologous := ((P.translated_localClass_iff i M).mpr h).2

set_option maxHeartbeats 2500000 in
/-- A global equivalence yields a common global cocycle class, permitting the
fixed-class comparison even though the hypotheses only prescribe local classes. -/
theorem translatedGlobal_equivalence_iff (hP : P.AmbientMarking)
    (hb : IsCocycle B.toMatrixLGroup b) (hr : Reductive (P.translatedH N))
    (h : classOf P.projection f₀ z ∈ P.localKernel i)
    (h' : classOf P.projection f₀ z' ∈ P.localKernel i)
    (D : P.TranslationSection M) (E : P.TranslationSection N) :
    (∃ x ∈ Subgroup.centralizer (P.mark.range : Set _),
      (P.translatedGlobal i M hP hb h D).IsEquivalence (P.translatedGlobal i N hP hb h' E) x) ↔
      classOf P.projection f₀ z = classOf P.projection f₀ z' := by
  constructor
  · rintro ⟨x,hx,he⟩
    have hc : Cohomologous B.toMatrixLGroup (P.translatedCocycle N) (P.translatedCocycle M) :=
      MatrixClasses.cohomologous (U := P.translatedGlobal i M hP hb h D)
        (R := P.translatedGlobal i N hP hb h' E) ⟨x,he⟩
    exact (P.translatedDatum_equivalence_iff M N hP hr hc (refl _) D E).mp ⟨x,hx,he⟩
  · intro he
    have hc := (P.translatedCocycle_compare M N).mpr (congrArg (ambientClass P.projection T₀) he)
    exact (P.translatedDatum_equivalence_iff M N hP hr (refl _) hc D E).mpr he

end General

attribute [local instance] relativeIdeleClassAction FiniteGaloisLayer.galoisTopology levelFintype
  WeilTower.absolute_baire

variable {h₀ : FundamentalClass.Restriction arithmeticClasses}
  (S : WeilMapSystem arithmeticClasses F (AlgebraicClosure F) h₀)
  {B : TwistedMatrixLGroup S.WeilGroup} {b : S.WeilGroup → ComplexGL B.n} {U : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U) (hp : P.projection = S.toGalois.toMonoidHom) (K : Level F)
  (i : ∀ j, V j →ₜ* S.WeilGroup)

/-- The subgroup of endoscopic characters preserving the prescribed local central classes. -/
def localCharacters : Subgroup (T₀).R.K :=
  (P.localKernel i).comap (P.absoluteCharacter S hp K)

namespace CharacterLift

variable {S P hp K} {χ ψ : A.E.torus.R.K} (R : CharacterLift S P hp K χ)
  (R' : CharacterLift S P hp K ψ)

theorem localClass_iff : MatrixClasses.LocalClass B b i (P.translatedCocycle R.M) ↔
    χ ∈ P.localCharacters S hp K i := by
  rw [P.translated_localClass_iff i R.M, R.represents]
  rfl

variable (hP : P.AmbientMarking) (hb : IsCocycle B.toMatrixLGroup b)
  (h : χ ∈ P.localCharacters S hp K i) (h' : ψ ∈ P.localCharacters S hp K i)
  (D : P.TranslationSection R.M) (E : P.TranslationSection R'.M)

/-- Translate by a character in the local kernel, using a continuous section. -/
def globalDatum : GlobalEndoscopicDatum B b i :=
  P.translatedGlobal i R.M hP hb (R.represents.symm ▸
    (show P.absoluteCharacter S hp K χ ∈ P.localKernel i from h)) D

theorem globalDatum_elliptic (ht : U.dual = P.mark.range) :
    (R.globalDatum i hP hb h D).datum.IsElliptic :=
  P.translatedDatum_elliptic_of_toral R.M hP (refl _) D ht

theorem global_equivalence_iff (hr : Reductive (P.translatedH R'.M)) :
    (∃ x ∈ Subgroup.centralizer (P.mark.range : Set _),
      (R.globalDatum i hP hb h D).IsEquivalence (R'.globalDatum i hP hb h' E) x) ↔ χ = ψ := by
  unfold globalDatum
  rw [P.translatedGlobal_equivalence_iff i R.M R'.M hP hb hr, R.represents, R'.represents,
    (P.absoluteCharacter_injective S hp K).eq_iff]

end CharacterLift

/-- At a toral reference with an equivariant retraction every character in the
local kernel gives an elliptic global matrix datum. -/
def ellipticTranslation (hP : P.AmbientMarking) (ht : U.dual = P.mark.range)
    (r : Lattice (T₀).R.T →* Lattice (T₀).R.V)
    (hr : ∀ y, r (push (T₀).image y) = y)
    (hσ : ∀ w x, r (rightAction P.projection (T₀).R.T w x) =
      rightAction P.projection (T₀).R.V w (r x)) (χ : P.localCharacters S hp K i) :
    {D : GlobalEndoscopicDatum B b i // D.datum.IsElliptic} := by
  let R := P.liftCharacter S hp K χ.val
  let D := R.toralSection hP ht r hr hσ
  exact ⟨R.globalDatum i hP P.cocycle χ.property D,
    R.globalDatum_elliptic i hP P.cocycle χ.property D ht⟩

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
