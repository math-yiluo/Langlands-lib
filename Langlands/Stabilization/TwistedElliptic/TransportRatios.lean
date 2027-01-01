import Langlands.Stabilization.TwistedElliptic.ReferenceFibre
import Langlands.Stabilization.TwistedElliptic.MarkedActions

/-! # Which characters in the reference fibre come from geometric transports? -/

noncomputable section


open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj NumberField Pointwise

namespace Langlands.Stabilization.TwistedElliptic.MatrixPairing

open GroupScheme AlgebraicFundamentalGroup GeometricRoot Elliptic Elliptic.DualRealization
  Elliptic.AdelicLocalization Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter
  ClassFieldTheory.Global TorusDual TorusClass Coefficient StandardModel
open Elliptic.GlobalTateNakayama TorusClass.AtLevel
open _root_.Langlands.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {A : EllipticEndoscopy L} {Idx : Type*} {V : Idx → Type*}
  [∀ j, Group (V j)] [∀ j, TopologicalSpace (V j)]
attribute [local instance] relativeIdeleClassAction FiniteGaloisLayer.galoisTopology levelFintype
  WeilTower.absolute_baire

open NormalizerEnumeration

variable {h₀ : FundamentalClass.Restriction arithmeticClasses}
  (S : WeilMapSystem arithmeticClasses F (AlgebraicClosure F) h₀)
  {B : TwistedMatrixLGroup S.WeilGroup} {b : S.WeilGroup → ComplexGL B.n} {U : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U) (hp : P.projection = S.toGalois.toMonoidHom)
  {K : Level F} (i : ∀ j, V j →ₜ* S.WeilGroup)
  (ht : SplitsAt A.E.torus.R.T K) (hP : P.AmbientMarking) (C : P.NormalSection)

local notation "D₀" => P.characterDatum S hp i ht hP C
local notation "D" => GlobalEndoscopicDatum.ofDatum P.cocycle U i
local notation "Fib" => P.referenceFibre S hp i ht hP C

/-- A matrix from the original datum to the character translate, with the given
geometric action on torus points. -/
def RealizesCharacter (χ : P.localCharacters S hp K i) (w : MulAut A.I.T.Target) : Prop :=
  ∃ x, (D).IsEquivalence ((D₀) χ).val x ∧ P.Paired w x

/-- The ratios defined using all geometric self-transports of the pre-index. -/
def transportRatios (A : EllipticEndoscopy L) : Set A.E.torus.R.K :=
  {χ | ∃ (w : MulAut A.I.T.Target) (d : A.I.Space ≃ₜ* A.I.Space),
    A.I.Transports A.I w d ∧ χ = ratio (A := A) (A' := A) d}

local notation "R" => P.RealizesCharacter S hp i ht hP C
local notation "Tests" => P.ArithmeticTests P (P.absoluteLevel S hp K)

variable {χ ψ : P.localCharacters S hp K i} {w v : MulAut A.I.T.Target}

theorem mem_referenceFibre_iff_realizes (χ : P.localCharacters S hp K i) :
    χ ∈ Fib ↔ ∃ w, R χ w := by
  constructor
  · intro hx
    obtain ⟨e,x,hx,ha⟩ := (P.mem_referenceFibre_iff S hp i ht hP C χ).mp hx
    exact ⟨_,x,hx,e.symm,rfl,(P.aligns_iff P e x).mp ha⟩
  · rintro ⟨_,x,hx,_⟩
    exact ⟨x,hx⟩

/-- Equal actions distinguish the translating characters even without a geometric
transport on class groups. -/
theorem realizesCharacter_unique (hx : R χ w) (hy : R ψ w) : χ = ψ := by
  obtain ⟨x,hx,hp₁⟩ := hx
  obtain ⟨y,hy,hp₂⟩ := hy
  have hc := (hp₂.mul hp₁.inv).one_iff.mp (mul_inv_cancel w)
  exact (P.characterDatum_marked_iff S hp i ht hP C C χ ψ).mp ⟨_,hc,hx.symm.trans hy⟩

include hP in
theorem transports_of_arithmeticTests (h : Tests) : P.Transports := by
  have hf := (endoscopicTransport A.I A.good).2 A.I A.good
  exact P.transports (P.characterComparison_of_tests P (P.absoluteLevel S hp K)
    hP hP rfl rfl hf preCharacter h)

/-- For a fixed character the realizing actions form a right torsor under
geometric automorphisms of the original datum. -/
theorem realizesCharacter_iff_mem_aut (h : P.Transports) (hw : R χ w) :
    R χ v ↔ w⁻¹ * v ∈ A.Aut := by
  obtain ⟨x,hx,hx'⟩ := hw
  rw [A.mem_aut endoscopicTransport]
  constructor
  · rintro ⟨y,hy,hy'⟩
    have ha : x⁻¹ * y ∈ U.aut := hy.trans hx.symm
    have hp' := hx'.inv.mul hy'
    obtain ⟨u,hu,hu'⟩ := h.backward _ ha hp'.normalizes
    have eq : w⁻¹ * v = u := (hp'.eq_iff_coset hP hu' ha.1 ha.1).mpr rfl
    exact eq.symm ▸ hu
  · intro hv
    obtain ⟨z,hz,hz'⟩ := h.forward _ hv
    have ha : (D).IsEquivalence (D) z := hz
    exact ⟨_,ha.trans hx,by simpa only [mul_inv_cancel_left] using hx'.mul hz'⟩

/-- Every transport realizes its prescribed ratio, which passes all the local tests. -/
theorem realizes_ratio (h : Tests) {d : A.I.Space ≃ₜ* A.I.Space}
    (hd : A.I.Transports A.I w d) :
    ∃ χ : P.localCharacters S hp K i, χ.val = ratio (A := A) (A' := A) d ∧ R χ w := by
  obtain ⟨e,he,_⟩ := hd.1.2.1
  have he' : markPoints e = w := MulEquiv.ext he
  subst w
  obtain ⟨χ,hχ,x,hx,ha⟩ := (P.arithmeticTests_iff_recoversAt S P hp i ht hP hP C rfl rfl).mp h e d hd
  exact ⟨χ,hχ,x,hx,e.symm,rfl,(P.aligns_iff P e x).mp ha⟩

theorem realizesCharacter_iff_ratio (h : Tests) {d : A.I.Space ≃ₜ* A.I.Space}
    (hd : A.I.Transports A.I w d) :
    R χ w ↔ χ.val = ratio (A := A) (A' := A) d := by
  obtain ⟨ψ,he,hψ⟩ := P.realizes_ratio S hp i ht hP C h hd
  constructor
  · intro hx
    exact (congrArg Subtype.val (P.realizesCharacter_unique S hp i ht hP C hx hψ)).trans he
  · intro hχ
    exact (show ψ = χ from Subtype.ext (he.trans hχ.symm)) ▸ hψ

theorem transportRatios_subset (h : Tests) : transportRatios A ⊆ Subtype.val '' Fib := by
  rintro _ ⟨w,d,hd,rfl⟩
  obtain ⟨χ,hχ,hw⟩ := P.realizes_ratio S hp i ht hP C h hd
  exact ⟨χ,(P.mem_referenceFibre_iff_realizes S hp i ht hP C χ).mpr ⟨w,hw⟩,hχ⟩

/-- On any realizing action the geometric conditions are equivalent to membership
of the character in the ratio set. This holds for every choice of realizing matrix. -/
theorem related_iff_mem_transportRatios (h : Tests) (hw : R χ w) :
    A.I.Related A.I w ↔ χ.val ∈ transportRatios A := by
  have hf := (endoscopicTransport A.I A.good).2 A.I A.good
  constructor
  · intro hr
    obtain ⟨d,hd⟩ := hf.1 w hr
    exact ⟨w,d,⟨hr,hd⟩,(P.realizesCharacter_iff_ratio S hp i ht hP C h ⟨hr,hd⟩).mp hw⟩
  · rintro ⟨v,d,hd,hχ⟩
    have hv : R χ v := (P.realizesCharacter_iff_ratio S hp i ht hP C h hd).mpr hχ
    have ha := (P.realizesCharacter_iff_mem_aut S hp i ht hP C
      (P.transports_of_arithmeticTests S hp hP h) hv).mp hw
    obtain ⟨e,he,_⟩ := (A.mem_aut endoscopicTransport _).mp ha
    have hr : A.I.Related A.I (v * (v⁻¹ * w)) := (hf.2.2 A.I A.good _ _ _ _ he hd).1
    rwa [mul_inv_cancel_left] at hr

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
