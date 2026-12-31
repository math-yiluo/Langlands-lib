import Langlands.Stabilization.TwistedElliptic.SpecialOrbitRefinement
import Langlands.Stabilization.TwistedElliptic.SpecialIndexReductionProof
import Langlands.Stabilization.TwistedElliptic.SpecialInnerComparison

/-! # Finite component values of the comparison between special pairs -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.TwistedElliptic.SpecialOrbit

open GroupScheme Global Endoscopy Endoscopy.SimultaneousTransfer Centralizer
open InnerFormTransport PrenormTransport SpecialIndexProof
open private mem_I from Langlands.Stabilization.TwistedElliptic.PrenormTransport

universe u

section Fibres

variable {Γ B : Type*} [Group Γ] (f : Γ → B)
  (h : ∀ a b c, f b = f c → f (a * b) = f (a * c))

/-- The fibre at the identity for a function whose fibres are permuted by
left multiplication. -/
def fibre : Subgroup Γ where
  carrier := {x | f x = f 1}
  one_mem' := rfl
  mul_mem' := by
    intro a b ha hb
    change f (a * b) = f 1
    exact (h a b 1 hb).trans (by rw [mul_one]; exact ha)
  inv_mem' := by
    intro a ha
    simpa using (h a⁻¹ a 1 ha).symm

theorem fibre_eq (a b : Γ) : (a : Γ ⧸ fibre f h) = b ↔ f a = f b := by
  rw [QuotientGroup.eq]
  change f (a⁻¹ * b) = f 1 ↔ f a = f b
  constructor
  · exact fun e => by simpa using (h a _ _ e).symm
  · exact fun e => by simpa using h a⁻¹ b a e.symm

theorem factors : ∃ g : (Γ ⧸ fibre f h) → B, Function.Injective g ∧ ∀ a : Γ, g a = f a := by
  let g : (Γ ⧸ fibre f h) → B := Quotient.lift f (fun a b e =>
    (fibre_eq f h a b).mp (Quotient.sound e))
  refine ⟨g, ?_, fun a => rfl⟩
  intro x y
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  exact (fibre_eq f h a b).mpr

theorem fibre_bound [Finite B] : (fibre f h).index ≤ Nat.card B := by
  obtain ⟨g, hg, _⟩ := factors f h
  exact Nat.card_le_card_of_injective g hg

/-- A finite list of identity fibres gives only finitely many functions. -/
theorem finite_functions {Idx : Type*} [Finite B] (p : Idx → Γ → B)
    (hp : ∀ i a b c, p i b = p i c → p i (a * b) = p i (a * c))
    (hf : (Set.range (fun i => fibre (p i) (hp i))).Finite) : (Set.range p).Finite := by
  let S (U : Subgroup Γ) := Set.range (fun g : (Γ ⧸ U) → B => fun a : Γ => g a)
  have hs : ∀ U ∈ Set.range (fun i => fibre (p i) (hp i)), (S U).Finite := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨g, hg, _⟩ := factors (p i) (hp i)
    let := Finite.of_injective g hg
    exact Set.finite_range _
  apply (hf.biUnion hs).subset
  rintro _ ⟨i, rfl⟩
  obtain ⟨g, _, e⟩ := factors (p i) (hp i)
  exact Set.mem_biUnion (Set.mem_range_self i) ⟨g, funext e⟩

end Fibres

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}
  {Ω : Set (AdelicGroupPoints F G)}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- A point of the orbit of `A` with its comparison and its adelic witness. -/
structure Entry (A : LPair D) (Ω : Set (AdelicGroupPoints F G)) where
  B : LPair D
  special : B.Special
  y : Geom L.group
  hy : (geomChart L.twist).conj y A.point = B.point
  M : StableModel L B.point
  R : TorusResolution M.i
  P : Enlargement M R
  δ : AdelicGroupPoints F G
  mem : δ ∈ Ω
  x : WidePoints P.H
  hx : P.IsTransporter D δ x

/-- Components of the full stabilizer modulo the stable subgroup. -/
abbrev Components (L : QuasiSplitChart F) (q : Geom L.group) :=
  Quotient (QuotientGroup.rightRel ((stablePoints L.reductiveClosure L.twistClosure
    ((geomEquiv L.group).symm q)).subgroupOf
      ((rationalTwist L.twistClosure).centralizer ((geomEquiv L.group).symm q))))

variable {A : LPair D}

namespace Entry

variable (X : Entry A Ω)

/-- Transport the second cochain and divide by the base cochain. -/
def diff (σ : Gal F) : Geom L.group := X.y * X.B.a σ * (σ • X.y)⁻¹ * (A.a σ)⁻¹

theorem fixes (σ : Gal F) : (geomChart L.twist).conj (X.diff σ) A.point = A.point := by
  have e := X.B.descent σ
  rw [← X.hy, conj_eq L X.y A.point, smul_mul', smul_mul', smul_inv', smul_geomAut, A.descent,
    ← mul_assoc, ← (commute_of_isCentralPoint (D.z_central σ) (σ • X.y)⁻¹).eq,
    mul_assoc (D.z σ), mul_assoc (D.z σ)] at e
  have he : (geomChart L.twist).conj (A.a σ * (σ • X.y)) A.point =
      (geomChart L.twist).conj (X.y * X.B.a σ) A.point := by
    rw [TwistedSpace.conj_mul, TwistedSpace.conj_mul, conj_eq L (σ • X.y)]
    exact mul_left_cancel e
  rw [diff, mul_assoc (X.y * _), ← mul_inv_rev, TwistedSpace.conj_mul, ← he,
    ← TwistedSpace.conj_mul, mul_inv_cancel, conj_one]

theorem cochain_one (B : LPair D) : B.a 1 = D.u 1 := by
  simpa [defect] using B.defect_eq 1 1

theorem diff_one : X.diff 1 = 1 := by
  have hc : IsCentralPoint (D.u 1) := by simpa [defect] using D.defect_central 1 1
  rw [diff, cochain_one, cochain_one, one_smul, ← (commute_of_isCentralPoint hc X.y).eq]
  group

theorem diff_mul (σ τ : Gal F) : X.diff (σ * τ) =
    X.diff σ * A.a σ * (σ • X.diff τ) * (A.a σ)⁻¹ := by
  have hd (B : LPair D) : B.a (σ * τ) = (defect D.u σ τ)⁻¹ * (B.a σ * (σ • B.a τ)) := by
    rw [← B.defect_eq, defect]
    group
  have hc := (commute_of_isCentralPoint (D.defect_central σ τ)
    (X.y * (X.B.a σ * (σ • X.B.a τ)) * ((σ * τ) • X.y)⁻¹ *
      (A.a σ * (σ • A.a τ))⁻¹)).inv_left
  calc
    _ = (defect D.u σ τ)⁻¹ * (X.y * (X.B.a σ * (σ • X.B.a τ)) * ((σ * τ) • X.y)⁻¹ *
          (A.a σ * (σ • A.a τ))⁻¹) * defect D.u σ τ := by
      rw [diff, hd, hd, ← mul_assoc X.y (defect D.u σ τ)⁻¹,
        ← (commute_of_isCentralPoint (D.defect_central σ τ) X.y).inv_left.eq]
      group
    _ = _ := by
      rw [hc.eq, diff, diff, mul_smul, smul_mul', smul_mul', smul_mul', smul_inv', smul_inv']
      group

/-- The component-valued function attached to the comparison. -/
def code (σ : Gal F) : Components L A.point :=
  Quotient.mk _ ⟨(geomEquiv L.group).symm (X.diff σ), (conj_eq_iff L _ _).mp (X.fixes σ)⟩

theorem code_eq (Y : Entry A Ω) (σ τ : Gal F) : X.code σ = Y.code τ ↔
    Y.diff τ * (X.diff σ)⁻¹ ∈ L.I A.point := by
  rw [code, code, Quotient.eq, QuotientGroup.rightRel_apply, Subgroup.mem_subgroupOf,
    mem_I, map_mul, map_inv]; rfl

theorem code_one (σ : Gal F) : X.code σ = X.code 1 ↔ X.diff σ ∈ L.I A.point := by
  rw [eq_comm, X.code_eq, X.diff_one, inv_one, mul_one]

theorem code_lc : IsLocallyConstant X.code := by
  have h : IsLocallyConstant X.diff :=
    (((IsLocallyConstant.const X.y).mul X.B.continuous).mul
      (L.lc_conjugator X.y).inv).mul A.continuous.inv
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  filter_upwards [h.eventually_eq σ] with τ ht
  rw [X.code_eq, ht, mul_inv_cancel]
  exact one_mem _

theorem code_mul (hA : A.Special) (M : StableModel L A.point) (a b c : Gal F)
    (e : X.code b = X.code c) : X.code (a * b) = X.code (a * c) := by
  rw [X.code_eq] at e ⊢
  have hs := M.smul_mem a e
  obtain ⟨t, ht, he⟩ := hA.2 a
  have hi : A.a a * (a • (X.diff c * (X.diff b)⁻¹)) * (A.a a)⁻¹ ∈ L.I A.point := by
    rw [he _ hs]
    exact mul_mem (mul_mem ht hs) (inv_mem ht)
  have h := (normalizes L (X.fixes a) _).mp hi
  rw [X.diff_mul, X.diff_mul]
  rw [smul_mul', smul_inv'] at h
  convert h using 1
  group

theorem stable (Y : Entry A Ω) (h : X.code = Y.code) :
    D.StablyConjugateSpecial X.B.point Y.B.point := by
  refine ⟨X.B, Y.B, rfl, rfl, X.special, Y.special, X.y⁻¹ * Y.y, ?_, fun σ => ?_⟩
  · rw [← X.hy, ← TwistedSpace.conj_mul, mul_inv_cancel_left, Y.hy]
  · have hi := (X.code_eq Y σ σ).mp (congrFun h σ)
    rw [← X.hy, I_conj, smul_mul', smul_inv']
    unfold diff at hi
    convert hi using 1
    group

end Entry
end Langlands.Stabilization.TwistedElliptic.SpecialOrbit
