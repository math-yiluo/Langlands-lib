import Langlands.Stabilization.TwistedElliptic.CharacterCount
import Langlands.Stabilization.TwistedElliptic.DatumCartan

/-! # Outer automorphisms in the multiplicity of unmarked data -/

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
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {A : EllipticEndoscopy L} {Idx : Type*} {V : Idx → Type*}
  [∀ j, Group (V j)] [∀ j, TopologicalSpace (V j)]


open NormalizerEnumeration

section General

variable {W : Type*} [Group W] [TopologicalSpace W]
  {B : TwistedMatrixLGroup W} {b a : W → ComplexGL B.n} {U : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U) (D : EndoscopicDatum B a)

/-- Ambient Weyl classes of automorphisms of `D` preserving the marking setwise. -/
def autCosets : Set (Set (ComplexGL B.n)) :=
  {w | ∃ x ∈ Subgroup.normalizer (P.mark.range : Set _),
    x ∈ D.aut ∧ coset P.fullMark.range x = w}

/-- An outer automorphism can be represented by an automorphism preserving the marking. -/
theorem out_representative (c : P.CartanAt D) (q : D.Out) :
    ∃ x : D.aut, x.val ∈ Subgroup.normalizer (P.mark.range : Set _) ∧
      (QuotientGroup.mk x : D.Out) = q := by
  obtain ⟨y,hy,hn⟩ := c.adjust _ (normalizes q.out)
  let t : D.aut := ⟨y,D.dual_le_aut hy⟩
  have ht : (QuotientGroup.mk t : D.Out) = 1 :=
    (QuotientGroup.eq_one_iff t).mpr (D.dual_le_outKernel hy)
  refine ⟨t * q.out,hn,?_⟩
  rw [QuotientGroup.mk_mul,ht,one_mul,QuotientGroup.out_eq']

theorem out_eq_of_coset_eq (hP : P.AmbientMarking) (c : P.CartanAt D) (x y : D.aut)
    (he : coset P.fullMark.range x.val = coset P.fullMark.range y.val) :
    (QuotientGroup.mk x : D.Out) = QuotientGroup.mk y := by
  have ht := same.mp he
  rw [← hP.centralizer] at ht
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  exact ⟨(x⁻¹*y).property,c.inner _ (normalizes (x⁻¹*y)) ht.2⟩

/-- A marking-preserving element of the outer kernel has the same ambient
Weyl class as an element of the normalizer inside the endoscopic dual. -/
theorem coset_of_inner (hP : P.AmbientMarking) (c : P.CartanAt D) {x : ComplexGL B.n}
    (hn : x ∈ Subgroup.normalizer (P.mark.range : Set _)) (hk : x ∈ D.outKernel) :
    ∃ y ∈ D.dual, y ∈ Subgroup.normalizer (P.mark.range : Set _) ∧
      coset P.fullMark.range y = coset P.fullMark.range x := by
  obtain ⟨hx,y,hy,he⟩ := hk
  refine ⟨y,hy,Subgroup.mem_normalizer_iff.mpr ?_,same.mpr ?_⟩
  · intro g
    constructor
    · intro hg
      rw [← he g (c.le hg)]
      exact (Subgroup.mem_normalizer_iff.mp hn g).mp hg
    · intro hg
      have hgd : g ∈ D.dual := by
        have h := D.dual.mul_mem (D.dual.mul_mem (D.dual.inv_mem hy) (c.le hg)) hy
        simpa [mul_assoc] using h
      rw [← he g hgd] at hg
      exact (Subgroup.mem_normalizer_iff.mp hn g).mpr hg
  · rw [← hP.centralizer]
    refine ⟨B.dual.mul_mem (B.dual.inv_mem (D.dual_le hy)) hx.1,
      Subgroup.mem_centralizer_iff.mpr fun g hg => ?_⟩
    change g * (y⁻¹ * x) = y⁻¹ * x * g
    calc g * (y⁻¹ * x) = y⁻¹ * (y * g * y⁻¹) * x := by group
      _ = y⁻¹ * x * g := by rw [← he g (c.le hg)]; group

private theorem left_coset_iff {n : ℕ} {T : Subgroup (ComplexGL n)} {x a b : ComplexGL n} :
    coset T (x*a) = coset T (x*b) ↔ coset T a = coset T b := by
  rw [same,same,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

/-- Coordinates on automorphism cosets given by a representative of each
outer class followed by an endoscopic Weyl element. -/
def autCosetsEquiv (hP : P.AmbientMarking) (c : P.CartanAt D)
    (hs : D.dual ⊓ Subgroup.centralizer (P.mark.range : Set _) = P.mark.range) :
    (D.Out × classes D.dual P.mark.range) ≃ P.autCosets D := by
  classical
  let N := Subgroup.normalizer (P.mark.range : Set (ComplexGL B.n))
  choose x hn hx using P.out_representative D c
  choose y hy hm hw using fun w : classes D.dual P.mark.range => w.property
  let a (w : classes D.dual P.mark.range) : D.aut := ⟨y w,D.dual_le_aut (hy w)⟩
  have ha (w : classes D.dual P.mark.range) : (QuotientGroup.mk (a w) : D.Out) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (D.dual_le_outKernel (hy w))
  let f : (D.Out × classes D.dual P.mark.range) → P.autCosets D := fun z =>
    ⟨coset P.fullMark.range ((x z.1).val * y z.2),_, N.mul_mem (hn z.1) (hm z.2),
      (x z.1 * a z.2).property,rfl⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨q,u⟩ ⟨r,v⟩ h
    have he : coset P.fullMark.range ((x q).val * y u) =
        coset P.fullMark.range ((x r).val * y v) := congrArg Subtype.val h
    have eq := P.out_eq_of_coset_eq D hP c (x q * a u) (x r * a v) he
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, ha, ha, hx, hx, mul_one, mul_one] at eq
    subst r
    have hd := same.mp (left_coset_iff.mp he)
    rw [← hP.centralizer] at hd
    have heq : coset P.mark.range (y u) = coset P.mark.range (y v) := by
      apply same.mpr
      rw [← hs]
      exact ⟨D.dual.mul_mem (D.dual.inv_mem (hy u)) (hy v),hd.2⟩
    have huv : u = v := Subtype.ext ((hw u).symm.trans (heq.trans (hw v)))
    rw [huv]
  · rintro ⟨_,b,hb,hba,rfl⟩
    let q : D.Out := QuotientGroup.mk (⟨b,hba⟩ : D.aut)
    have hk : (QuotientGroup.mk (x q) : D.Out) = QuotientGroup.mk (⟨b,hba⟩ : D.aut) := hx q
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at hk
    change (x q).val⁻¹ * b ∈ D.outKernel at hk
    obtain ⟨t,ht,htn,hte⟩ := P.coset_of_inner D hP c (N.mul_mem (N.inv_mem (hn q)) hb) hk
    let w : classes D.dual P.mark.range := ⟨coset P.mark.range t,t,ht,htn,rfl⟩
    have he : coset P.fullMark.range (y w) = coset P.fullMark.range t := by
      have hmem := same.mp (show coset P.mark.range (y w) = coset P.mark.range t from hw w)
      apply same.mpr
      rw [← hP.centralizer]
      rw [← hs] at hmem
      exact ⟨D.dual_le hmem.1,hmem.2⟩
    refine ⟨(q,w),Subtype.ext ?_⟩
    change coset P.fullMark.range ((x q).val * y w) = coset P.fullMark.range b
    simpa only [mul_inv_cancel_left] using
      (left_coset_iff (x := (x q).val)).mpr (he.trans hte)

end General

variable {h₀ : FundamentalClass.Restriction arithmeticClasses}
  (S : WeilMapSystem arithmeticClasses F (AlgebraicClosure F) h₀)
  {B : TwistedMatrixLGroup S.WeilGroup} {b : S.WeilGroup → ComplexGL B.n} {U : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U) (hp : P.projection = S.toGalois.toMonoidHom)
  {K : Level F} (i : ∀ j, V j →ₜ* S.WeilGroup)
  (ht : SplitsAt A.E.torus.R.T K) (hP : P.AmbientMarking) (C : P.NormalSection)

local notation "D₀" => P.characterDatum S hp i ht hP C

variable (ψ : P.localCharacters S hp K i)

local notation "H" => GlobalEndoscopicDatum.datum (Subtype.val ((D₀) ψ))
local notation "St" => P.stabilizerCosets S hp i ht hP C ψ
local notation "W₀" => classes (EndoscopicDatum.dual (H)) P.mark.range

def stabilizerCosetsEquiv : ((H).Out × W₀) ≃ St := by
  obtain ⟨hr,hs⟩ := P.characterDatum_structure S hp i ht hP C ψ
  exact P.autCosetsEquiv (H) hP (P.cartanAt (H) hr hs) hs

theorem card_stabilizerCosets : Nat.card St = Nat.card (H).Out * Nat.card W₀ := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (P.stabilizerCosetsEquiv S hp i ht hP C ψ).symm

theorem card_transporterCosets_outer : Nat.card (P.transporterCosets S hp i ht hP C ψ) =
    Nat.card (P.characterFibre S hp i ht hP C ψ) * (Nat.card (H).Out * Nat.card W₀) := by
  rw [P.card_transporterCosets S hp i ht hP C ψ, P.card_stabilizerCosets S hp i ht hP C ψ]

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
