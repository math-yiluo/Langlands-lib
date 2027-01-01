import Langlands.Stabilization.TwistedElliptic.CharacterTransport
import Langlands.Stabilization.TwistedElliptic.CharacterOuter
import Langlands.Stabilization.TwistedElliptic.PreCharacterProof

/-! # The fibre over the original matrix datum -/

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
local notation "T" => P.fullMark.range
local notation "N" => Subgroup.normalizer (P.mark.range : Set (ComplexGL B.n))

/-- The unmarked fibre over the original datum, before any translation. -/
def referenceFibre : Set (P.localCharacters S hp K i) :=
  {χ | (D).Equivalent ((D₀) χ).val}

/-- Realized Weyl cosets with target the original datum. -/
def referenceCosets : Set (Set (ComplexGL B.n)) :=
  {w | ∃ (χ : P.localCharacters S hp K i) (x : ComplexGL B.n),
    x ∈ N ∧ ((D₀) χ).val.IsEquivalence (D) x ∧ coset T x = w}

local notation "Fib" => P.referenceFibre S hp i ht hP C
local notation "Tr" => P.referenceCosets S hp i ht hP C

/-- The equivalence at the trivial character is represented in the full torus. -/
theorem reference_equivalence :
    ∃ t ∈ T, t ∈ N ∧ (D).IsEquivalence ((D₀) 1).val t := by
  obtain ⟨t,he,ha⟩ := (P.recoversAt_refl_iff S hp i ht hP C 1).mpr rfl
  have hc : t ∈ Subgroup.centralizer (P.mark.range : Set _) := by
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨z,rfl⟩
    have hz := ha z
    have hd := congrArg P.mark (dualPullback_id A.markedChoice z)
    change t * P.mark (dualPullback A.markedChoice A.markedChoice (𝟙 A.Mark) z) * t⁻¹ = _ at hz
    have heq : t * P.mark z * t⁻¹ = P.mark z :=
      (congrArg (fun y => t * y * t⁻¹) hd.symm).trans hz
    exact ((mul_inv_eq_iff_eq_mul).mp heq).symm
  exact ⟨t,hP.centralizer ▸ (show t ∈ B.dual ⊓ Subgroup.centralizer (P.mark.range : Set _) from
    ⟨he.1,hc⟩),Subgroup.centralizer_le_normalizer _ hc,he⟩

theorem referenceFibre_eq : Fib = P.characterFibre S hp i ht hP C 1 := by
  obtain ⟨t,_,_,he⟩ := P.reference_equivalence S hp i ht hP C
  ext χ
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,hx.symm.trans he⟩
  · rintro ⟨x,hx⟩
    exact ⟨_,he.trans hx.symm⟩

theorem mem_referenceFibre_iff (χ : P.localCharacters S hp K i) :
    χ ∈ Fib ↔ ∃ e, P.RecoversAt S P hp i ht hP C e χ := by
  constructor
  · intro hχ
    rw [P.referenceFibre_eq S hp i ht hP C] at hχ
    obtain ⟨t,_,hn,he⟩ := P.reference_equivalence S hp i ht hP C
    obtain ⟨x,hx,h⟩ := (P.characterDatum_equivalent_iff S hp i ht hP C χ 1).mp hχ
    obtain ⟨e,ha⟩ := (P.aligns_iff_range P (x⁻¹*t)).mpr
      (Subgroup.mem_normalizer_iff.mp ((N).mul_mem ((N).inv_mem hx) hn))
    exact ⟨e,_,he.trans h.symm,ha⟩
  · rintro ⟨e,x,hx,_⟩
    exact ⟨x,hx⟩

private theorem coset_left {n : ℕ} {H : Subgroup (ComplexGL n)} {x t : ComplexGL n}
    (hn : x ∈ Subgroup.normalizer (H : Set _)) (ht : t ∈ H) :
    coset H (t*x) = coset H x := by
  symm
  apply same.mpr
  have hx := (Subgroup.normalizer _).inv_mem hn
  simpa only [inv_inv,mul_assoc] using (Subgroup.mem_normalizer_iff.mp hx t).mp ht

private theorem coset_conjugate {n : ℕ} {H : Subgroup (ComplexGL n)} {x t : ComplexGL n}
    (hn : x ∈ Subgroup.normalizer (H : Set _)) (ht : t ∈ H) :
    coset H (t*(x*t⁻¹)) = coset H x := by
  rw [← mul_assoc]
  refine Eq.trans ?_ (coset_left hn ht)
  symm
  apply same.mpr
  rw [inv_mul_cancel_left]
  exact H.inv_mem ht

theorem referenceCosets_eq : Tr = P.transporterCosets S hp i ht hP C 1 := by
  obtain ⟨t,ht',hn,he⟩ := P.reference_equivalence S hp i ht hP C
  ext w
  constructor
  · rintro ⟨χ,x,hx,h,rfl⟩
    exact ⟨χ,_,(N).mul_mem hn hx,h.trans he,coset_left (P.normalizes_fullMark hP h.1 hx) ht'⟩
  · rintro ⟨χ,x,hx,h,rfl⟩
    exact ⟨χ,_,(N).mul_mem ((N).inv_mem hn) hx,h.trans he.symm,
      coset_left (P.normalizes_fullMark hP h.1 hx) ((T).inv_mem ht')⟩

theorem reference_stabilizer : P.autCosets U = P.stabilizerCosets S hp i ht hP C 1 := by
  obtain ⟨t,ht',hn,he⟩ := P.reference_equivalence S hp i ht hP C
  ext w
  constructor
  · rintro ⟨x,hx,h,rfl⟩
    have ha : (D).IsEquivalence (D) x := h
    exact ⟨_,(N).mul_mem hn ((N).mul_mem hx ((N).inv_mem hn)),(he.symm.trans ha).trans he,
      coset_conjugate (P.normalizes_fullMark hP ha.1 hx) ht'⟩
  · rintro ⟨x,hx,h,rfl⟩
    refine ⟨_,(N).mul_mem ((N).inv_mem hn) ((N).mul_mem hx hn),(he.trans h).trans he.symm,?_⟩
    simpa only [inv_inv] using coset_conjugate (P.normalizes_fullMark hP h.1 hx) ((T).inv_mem ht')

/-- Split the realized cosets using the original dual group and its outer automorphisms. -/
def referenceCosetsEquiv : (Fib × U.Out × classes U.dual P.mark.range) ≃ Tr := by
  have hc := (P.target.model.isDual A.markedChoice).2.2.2.1
  rw [P.target.dual_eq] at hc
  let E : (U.Out × classes U.dual P.mark.range) ≃ P.stabilizerCosets S hp i ht hP C 1 := by
    rw [← P.reference_stabilizer S hp i ht hP C]
    exact P.autCosetsEquiv U hP (P.cartanAt U P.target.reductive hc) hc
  rw [P.referenceFibre_eq S hp i ht hP C, P.referenceCosets_eq S hp i ht hP C]
  exact (Equiv.prodCongr (Equiv.refl _) E).trans (P.characterFibreEquiv S hp i ht hP C 1)

theorem card_referenceCosets : Nat.card Tr =
    Nat.card Fib * (Nat.card U.Out * Nat.card (classes U.dual P.mark.range)) := by
  rw [← Nat.card_prod,← Nat.card_prod]
  exact Nat.card_congr (P.referenceCosetsEquiv S hp i ht hP C).symm

theorem card_referenceCosets_of_tests (h : P.ArithmeticTests P (P.absoluteLevel S hp K)) :
    Nat.card Tr = Nat.card Fib * (A.outerIndex * Nat.card (classes U.dual P.mark.range)) := by
  have hf := (endoscopicTransport A.I A.good).2 A.I A.good
  rw [P.card_referenceCosets S hp i ht hP C,
    P.outerIndex_of_tests hP (P.absoluteLevel S hp K) hf preCharacter h]

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
