import Langlands.Stabilization.TwistedElliptic.CharacterOrbit

/-! # Exact size of a fibre of the unmarked character construction -/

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

variable {h₀ : FundamentalClass.Restriction arithmeticClasses}
  (S : WeilMapSystem arithmeticClasses F (AlgebraicClosure F) h₀)
  {B : TwistedMatrixLGroup S.WeilGroup} {b : S.WeilGroup → ComplexGL B.n} {U : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U) (hp : P.projection = S.toGalois.toMonoidHom)
  {K : Level F} (i : ∀ j, V j →ₜ* S.WeilGroup)
  (ht : SplitsAt A.E.torus.R.T K) (hP : P.AmbientMarking) (C : P.NormalSection)

local notation "D₀" => P.characterDatum S hp i ht hP C


open NormalizerEnumeration

local notation "Fib" => P.characterFibre S hp i ht hP C

/-- Ambient Weyl cosets realized by transporters from some local character to `ψ`.
The transporter has to preserve the marked torus setwise. -/
def transporterCosets (ψ : P.localCharacters S hp K i) : Set (Set (ComplexGL B.n)) :=
  {w | ∃ (χ : P.localCharacters S hp K i) (x : ComplexGL B.n),
    x ∈ Subgroup.normalizer (P.mark.range : Set _) ∧
    ((D₀) χ).val.IsEquivalence ((D₀) ψ).val x ∧ coset P.fullMark.range x = w}

/-- Ambient Weyl cosets realized by self-equivalences of the target datum
preserving the marked torus setwise. -/
def stabilizerCosets (ψ : P.localCharacters S hp K i) : Set (Set (ComplexGL B.n)) :=
  {w | ∃ x ∈ Subgroup.normalizer (P.mark.range : Set _),
    ((D₀) ψ).val.IsEquivalence ((D₀) ψ).val x ∧ coset P.fullMark.range x = w}

local notation "Tr" => P.transporterCosets S hp i ht hP C
local notation "St" => P.stabilizerCosets S hp i ht hP C

variable (ψ : P.localCharacters S hp K i)

theorem transporterCosets_subset : Tr ψ ⊆ classes B.dual P.fullMark.range := by
  rintro _ ⟨χ,x,hn,hx,rfl⟩
  exact ⟨x,hx.1,P.normalizes_fullMark hP hx.1 hn,rfl⟩

theorem transporterCosets_finite : (Tr ψ).Finite :=
  Set.Finite.subset P.finite_fullWeyl (P.transporterCosets_subset S hp i ht hP C ψ)

theorem stabilizerCosets_subset : St ψ ⊆ Tr ψ := by
  rintro _ ⟨x,hn,hx,rfl⟩
  exact ⟨ψ,x,hn,hx,rfl⟩

theorem stabilizerCosets_finite : (St ψ).Finite :=
  (P.transporterCosets_finite S hp i ht hP C ψ).subset
    (P.stabilizerCosets_subset S hp i ht hP C ψ)

theorem stabilizerCosets_nonempty : (St ψ).Nonempty :=
  ⟨_,1,(Subgroup.normalizer _).one_mem,GlobalEndoscopicDatum.IsEquivalence.refl _,rfl⟩

private theorem right_coset_iff {n : ℕ} {T : Subgroup (ComplexGL n)} {x a b : ComplexGL n}
    (hn : x ∈ Subgroup.normalizer (T : Set _)) :
    coset T (a*x) = coset T (b*x) ↔ coset T a = coset T b := by
  rw [same, same, mul_inv_rev]
  have hn' : x⁻¹ ∈ Subgroup.normalizer (T : Set (ComplexGL n)) :=
    (Subgroup.normalizer _).inv_mem hn
  have h := Subgroup.mem_normalizer_iff.mp hn' (a⁻¹*b)
  simpa only [inv_inv, mul_assoc] using h.symm

/-- A choice of one transporter per source character gives coordinates on the
realized cosets. The second coordinate records a self-equivalence at the target. -/
def characterFibreEquiv : (Fib ψ × St ψ) ≃ Tr ψ := by
  classical
  choose x hn hx using fun χ : Fib ψ =>
    (P.characterDatum_equivalent_iff S hp i ht hP C χ.val ψ).mp χ.property
  choose a ha he hw using fun w : St ψ => w.property
  let N := Subgroup.normalizer (P.mark.range : Set (ComplexGL B.n))
  have hr (χ : Fib ψ) := P.normalizes_fullMark hP (hx χ).1 (hn χ)
  let f : (Fib ψ × St ψ) → Tr ψ := fun z =>
    ⟨coset P.fullMark.range (a z.2 * x z.1), z.1.val, _, N.mul_mem (ha z.2) (hn z.1),
      (hx z.1).trans (he z.2), rfl⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨χ,u⟩ ⟨χ',v⟩ h
    have heq : coset P.fullMark.range (a u * x χ) = coset P.fullMark.range (a v * x χ') :=
      congrArg Subtype.val h
    have eq : χ = χ' := Subtype.ext (P.character_eq_of_coset_eq S hp i ht hP C
      ((hx χ).trans (he u)) ((hx χ').trans (he v)) heq)
    subst χ'
    have huv : u = v := Subtype.ext ((hw u).symm.trans
      (((right_coset_iff (hr χ)).mp heq).trans (hw v)))
    rw [huv]
  · rintro ⟨_,χ,b,hb,h,rfl⟩
    let c : Fib ψ := ⟨χ, b, h⟩
    let u : St ψ := ⟨coset P.fullMark.range (b * (x c)⁻¹), _, N.mul_mem hb (N.inv_mem (hn c)),
      (hx c).symm.trans h, rfl⟩
    refine ⟨(c,u), Subtype.ext ?_⟩
    change coset P.fullMark.range (a u * x c) = coset P.fullMark.range b
    have hu : coset P.fullMark.range (a u) = coset P.fullMark.range (b * (x c)⁻¹) := hw u
    simpa only [inv_mul_cancel_right] using (right_coset_iff (hr c)).mpr hu

/-- The realized count includes exactly the same stabilizer factor at each source. -/
theorem card_transporterCosets : Nat.card (Tr ψ) = Nat.card (Fib ψ) * Nat.card (St ψ) := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (P.characterFibreEquiv S hp i ht hP C ψ).symm

theorem card_characterFibre : Nat.card (Fib ψ) = Nat.card (Tr ψ) / Nat.card (St ψ) := by
  have : Finite (St ψ) := P.stabilizerCosets_finite S hp i ht hP C ψ
  have : Nonempty (St ψ) := (P.stabilizerCosets_nonempty S hp i ht hP C ψ).to_subtype
  rw [P.card_transporterCosets S hp i ht hP C ψ, Nat.mul_div_cancel _ Nat.card_pos]

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
