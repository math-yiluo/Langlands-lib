import Langlands.Stabilization.TwistedElliptic.TransportOrbit
import Langlands.Stabilization.TwistedElliptic.CharacterRoots

/-! # Geometric actions inside the reference fibre -/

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
local notation "Tr" => P.referenceCosets S hp i ht hP C
local notation "R" => P.RealizesCharacter S hp i ht hP C
local notation "Tests" => P.ArithmeticTests P (P.absoluteLevel S hp K)

/-- Actions induced by equivalences from the original datum to its local character translates. -/
def referenceActions : Set (MulAut A.I.T.Target) := {w | ∃ χ, R χ w}

local notation "Act" => P.referenceActions S hp i ht hP C

/-- Invert the realizing matrix since the cosets have target the original datum. -/
def referenceActionsEquiv : Act ≃ Tr := by
  classical
  choose χ x hx hw using fun w : Act => (show ∃ χ, R χ w.val from w.property)
  refine Equiv.ofBijective (fun w => ⟨coset P.fullMark.range (x w)⁻¹,
    χ w, _, (hw w).inv.normalizes, (hx w).symm, rfl⟩) ⟨?_,?_⟩
  · intro u v he
    apply Subtype.ext
    apply inv_injective
    exact ((hw u).inv.eq_iff_coset hP (hw v).inv (hx u).symm.1 (hx v).symm.1).mpr
      (congrArg Subtype.val he)
  · rintro ⟨_,ψ,y,hn,hy,rfl⟩
    obtain ⟨v,hv⟩ := exists_paired_iff (P := P) |>.mpr hn
    let u : Act := ⟨v⁻¹,ψ,_,hy.symm,hv.inv⟩
    exact ⟨u,Subtype.ext (((hw u).inv.eq_iff_coset hP hv (hx u).symm.1 hy.1).mp (inv_inv v))⟩

theorem referenceActions_finite : (Act).Finite := by
  have h : (Tr).Finite := by
    rw [P.referenceCosets_eq S hp i ht hP C]
    exact P.transporterCosets_finite S hp i ht hP C 1
  let _ := h.to_subtype
  exact Finite.of_equiv _ (P.referenceActionsEquiv S hp i ht hP C).symm

variable {w : MulAut A.I.T.Target} {χ : P.localCharacters S hp K i}

theorem realizesCharacter_iff_recovers : R χ w ↔
    ∃ e : A.Mark ≅ A.Mark, markPoints e = w ∧ P.RecoversAt S P hp i ht hP C e χ := by
  constructor
  · rintro ⟨x,hx,e,rfl,he⟩
    exact ⟨e.symm,rfl,x,hx,(P.aligns_iff P e.symm x).mpr he⟩
  · rintro ⟨e,rfl,x,hx,he⟩
    exact ⟨x,hx,e.symm,rfl,(P.aligns_iff P e x).mp he⟩

theorem mem_preAut_iff_matchesRoots (hw : w ∈ Act) :
    w ∈ A.preAut ↔ A.I.MatchesRoots A.I w := by
  obtain ⟨χ,hχ⟩ := hw
  obtain ⟨e,rfl,hr⟩ := (P.realizesCharacter_iff_recovers S hp i ht hP C).mp hχ
  exact P.related_iff_matchesRoots S P hp i ht hP hP C rfl rfl hr

theorem preAut_subset_referenceActions (h : Tests) : ↑A.preAut ⊆ Act := by
  intro w hw
  obtain ⟨χ,_,hr⟩ := P.realizes_ratio S hp i ht hP C h (A.preAction_spec ⟨w,hw⟩)
  exact ⟨χ,hr⟩

theorem matchesRoots_iff_mem_transportRatios (h : Tests) (hr : R χ w) :
    A.I.MatchesRoots A.I w ↔ χ.val ∈ transportRatios A :=
  (P.mem_preAut_iff_matchesRoots S hp i ht hP C ⟨χ,hr⟩).symm.trans
    (P.related_iff_mem_transportRatios S hp i ht hP C h hr)

/-- The geometric self-transports give exactly the actions preserving the root pairs. -/
theorem preAut_eq (h : Tests) :
    (A.preAut : Set _) = {w ∈ Act | A.I.MatchesRoots A.I w} := by
  ext w
  constructor
  · intro hw
    exact ⟨P.preAut_subset_referenceActions S hp i ht hP C h hw,
      (show A.I.Related A.I w from hw).2.1⟩
  · rintro ⟨hw,hm⟩
    exact (P.mem_preAut_iff_matchesRoots S hp i ht hP C hw).mpr hm

/-- Geometric ratios exhaust the fibre precisely when every realized action preserves roots. -/
theorem transportRatios_eq_iff (h : Tests) :
    transportRatios A = Subtype.val '' Fib ↔ ∀ w ∈ Act, A.I.MatchesRoots A.I w := by
  constructor
  · rintro he w ⟨χ,hr⟩
    apply (P.matchesRoots_iff_mem_transportRatios S hp i ht hP C h hr).mpr
    rw [he]
    exact ⟨χ,(P.mem_referenceFibre_iff_realizes S hp i ht hP C χ).mpr ⟨w,hr⟩,rfl⟩
  · intro hm
    refine Set.Subset.antisymm (P.transportRatios_subset S hp i ht hP C h) ?_
    rintro _ ⟨χ,hχ,rfl⟩
    obtain ⟨w,hr⟩ := (P.mem_referenceFibre_iff_realizes S hp i ht hP C χ).mp hχ
    exact (P.matchesRoots_iff_mem_transportRatios S hp i ht hP C h hr).mp (hm w ⟨χ,hr⟩)

theorem transportRatios_eq_of_toral (h : Tests) (hu : U.dual = P.mark.range) :
    transportRatios A = Subtype.val '' Fib := by
  refine Set.Subset.antisymm (P.transportRatios_subset S hp i ht hP C h) ?_
  rintro _ ⟨χ,hχ,rfl⟩
  obtain ⟨e,hr⟩ := (P.mem_referenceFibre_iff S hp i ht hP C χ).mp hχ
  obtain ⟨d,hd,he⟩ := (P.mem_ratioAlignments_iff_toral S P hp i ht hP hP C rfl rfl h hu hu).mpr hr
  exact ⟨_,d,hd,he⟩

theorem preAut_eq_of_toral (h : Tests) (hu : U.dual = P.mark.range) :
    (A.preAut : Set _) = Act := by
  have hm := (P.transportRatios_eq_iff S hp i ht hP C h).mp
    (P.transportRatios_eq_of_toral S hp i ht hP C h hu)
  rw [P.preAut_eq S hp i ht hP C h]
  exact Set.ext fun w => and_iff_left_of_imp (hm w)

def preAutCosetsEquiv (h : Tests) (hu : U.dual = P.mark.range) : A.preAut ≃ Tr := by
  refine Equiv.trans ?_ (P.referenceActionsEquiv S hp i ht hP C)
  exact Equiv.subtypeEquivRight (Set.ext_iff.mp (P.preAut_eq_of_toral S hp i ht hP C h hu))

/-- The extra characters are the values in the reference fibre outside the geometric orbit. -/
def extraCharacters : Set A.E.torus.R.K := Subtype.val '' Fib \ transportRatios A

local notation "Extra" => P.extraCharacters S hp i ht hP C

theorem mem_extraCharacters_iff (h : Tests) {k : A.E.torus.R.K} :
    k ∈ Extra ↔ ∃ (χ : P.localCharacters S hp K i) (w : MulAut A.I.T.Target),
      χ.val = k ∧ R χ w ∧ ¬ A.I.MatchesRoots A.I w := by
  constructor
  · rintro ⟨⟨χ,hχ,rfl⟩,hn⟩
    obtain ⟨w,hr⟩ := (P.mem_referenceFibre_iff_realizes S hp i ht hP C χ).mp hχ
    exact ⟨χ,w,rfl,hr,mt (P.matchesRoots_iff_mem_transportRatios S hp i ht hP C h hr).mp hn⟩
  · rintro ⟨χ,w,rfl,hr,hn⟩
    exact ⟨⟨χ,(P.mem_referenceFibre_iff_realizes S hp i ht hP C χ).mpr ⟨w,hr⟩,rfl⟩,
      mt (P.matchesRoots_iff_mem_transportRatios S hp i ht hP C h hr).mpr hn⟩

theorem card_referenceFibre (h : Tests) :
    Nat.card Fib = Nat.card (transportRatios A) + Nat.card Extra := by
  have hf : (Fib).Finite := by
    rw [P.referenceFibre_eq S hp i ht hP C]
    exact (P.characterFibre_bound S hp i ht hP C 1).1
  have he := Set.ncard_sdiff_add_ncard_of_subset
    (P.transportRatios_subset S hp i ht hP C h) (hf.image _)
  rw [Set.ncard_image_of_injective _ Subtype.val_injective, add_comm] at he
  exact he.symm

theorem card_referenceCosets_eq_mul_aut (h : Tests) :
    Nat.card Tr = Nat.card Fib * Nat.card A.Aut := by
  rw [P.card_referenceCosets_of_tests S hp i ht hP C h, A.card_aut_outer,
    Nat.card_congr P.weylClassesEquiv]

theorem card_referenceCosets_eq_add (h : Tests) :
    Nat.card Tr = Nat.card A.preAut + Nat.card Extra * Nat.card A.Aut := by
  rw [P.card_referenceCosets_eq_mul_aut S hp i ht hP C h,
    P.card_referenceFibre S hp i ht hP C h, add_mul, A.card_transportRatios]

theorem card_preAut_le_referenceCosets (h : Tests) :
    Nat.card A.preAut ≤ Nat.card Tr := by
  rw [P.card_referenceCosets_eq_add S hp i ht hP C h]
  exact Nat.le_add_right _ _

theorem card_referenceCosets_eq_iff (h : Tests) :
    Nat.card Tr = Nat.card A.preAut ↔ ∀ w ∈ Act, A.I.MatchesRoots A.I w := by
  rw [← Nat.card_congr (P.referenceActionsEquiv S hp i ht hP C)]
  constructor
  · intro he
    have hs := Set.eq_of_subset_of_ncard_le (P.preAut_subset_referenceActions S hp i ht hP C h)
      he.le (P.referenceActions_finite S hp i ht hP C)
    intro w hw
    exact (P.mem_preAut_iff_matchesRoots S hp i ht hP C hw).mp (hs.ge hw)
  · intro hm
    have hs : (A.preAut : Set _) = Act := by
      rw [P.preAut_eq S hp i ht hP C h]
      exact Set.ext fun w => and_iff_left_of_imp (hm w)
    exact Nat.card_congr (Equiv.subtypeEquivRight (Set.ext_iff.mp hs.symm))

theorem card_referenceCosets_of_toral (h : Tests) (hu : U.dual = P.mark.range) :
    Nat.card Tr = Nat.card A.preAut :=
  Nat.card_congr (P.preAutCosetsEquiv S hp i ht hP C h hu).symm

theorem card_referenceFibre_mul_aut_of_toral (h : Tests) (hu : U.dual = P.mark.range) :
    Nat.card Fib * Nat.card A.Aut = Nat.card A.preAut := by
  rw [← P.card_referenceCosets_eq_mul_aut S hp i ht hP C h,
    P.card_referenceCosets_of_toral S hp i ht hP C h hu]

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
