import Langlands.TraceFormula.Ordinary.OutsideSpherical

/-! # Products of double coset sums at disjoint coordinates -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
open Langlands.TraceFormula.TwistedDiscrete Langlands.Stabilization.Global
open Langlands.Global Langlands.Global.AdelicGroupPoints

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.Satake

variable {B : Type*} [Group B] {K : Subgroup B} {g y : B} {s t : Finset B}

/-- Multiplication fills one double coset, and the first right coset can
be recovered from the product right coset. -/
def Separated (K : Subgroup B) (g y : B) (s t : Finset B) : Prop :=
  (∀ k ∈ K, ∃ l ∈ K, ∃ r ∈ K, g * k * y = l * (g * y) * r) ∧
  ∀ a ∈ s, ∀ b ∈ t, ∀ a' ∈ s, ∀ b' ∈ t,
    (a * b)⁻¹ * (a' * b') ∈ K → a⁻¹ * a' ∈ K

private theorem eq_of_coset (hs : IsDoubleCosetTransversal K g s) {a a' : B}
    (ha : a ∈ s) (ha' : a' ∈ s) (he : a⁻¹ * a' ∈ K) : a = a' := by
  obtain ⟨k, hk, l, hl, e⟩ := hs.1 a' ha'
  have h := hs.2 k hk l hl
  rw [← e] at h
  exact h.unique ⟨ha, he⟩ ⟨ha', by rw [inv_mul_cancel]; exact K.one_mem⟩

private theorem Separated.unique (h : Separated K g y s t)
    (hs : IsDoubleCosetTransversal K g s) (ht : IsDoubleCosetTransversal K y t)
    {a b a' b' : B} (ha : a ∈ s) (hb : b ∈ t) (ha' : a' ∈ s) (hb' : b' ∈ t)
    (he : (a * b)⁻¹ * (a' * b') ∈ K) : a = a' ∧ b = b' := by
  have e := eq_of_coset hs ha ha' (h.2 _ ha _ hb _ ha' _ hb' he)
  rw [e, mul_inv_rev, mul_assoc, inv_mul_cancel_left] at he
  exact ⟨e, eq_of_coset ht hb hb' he⟩

theorem Separated.transversal (h : Separated K g y s t)
    (hs : IsDoubleCosetTransversal K g s) (ht : IsDoubleCosetTransversal K y t) :
    IsDoubleCosetTransversal K (g * y) ((s ×ˢ t).image fun z => z.1 * z.2) := by
  constructor
  · intro z hz
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨u, hu, v, hv, rfl⟩ := hs.1 a ha
    obtain ⟨w, hw, x, hx, rfl⟩ := ht.1 b hb
    obtain ⟨l, hl, r, hr, e⟩ := h.1 (v * w) (K.mul_mem hv hw)
    refine ⟨u * l, K.mul_mem hu hl, r * x, K.mul_mem hr hx, ?_⟩
    calc
      _ = u * (g * (v * w) * y) * x := by simp only [mul_assoc]
      _ = _ := by rw [e]; simp only [mul_assoc]
  · intro u hu v hv
    obtain ⟨a, ⟨ha, hak⟩, -⟩ := hs.2 u hu 1 K.one_mem
    rw [mul_one] at hak
    obtain ⟨b, ⟨hb, hbk⟩, -⟩ := ht.2 _ hak v hv
    have hm : (a * b)⁻¹ * (u * (g * y) * v) ∈ K := by
      simpa only [mul_inv_rev, mul_assoc] using hbk
    refine ⟨a * b, ⟨Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, rfl⟩, hm⟩, ?_⟩
    rintro z ⟨hz,hzk⟩
    obtain ⟨⟨c,d⟩, hcd, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hc, hd⟩ := Finset.mem_product.mp hcd
    have he : (c * d)⁻¹ * (a * b) ∈ K := by
      simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using
        K.mul_mem hzk (K.inv_mem hm)
    obtain ⟨rfl, rfl⟩ := h.unique hs ht hc hd ha hb he
    rfl

theorem Separated.eigenvalue (h : Separated K g y s t)
    (hs : IsDoubleCosetTransversal K g s) (ht : IsDoubleCosetTransversal K y t)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ : _root_.Representation ℂ B H} {W : Submodule ℂ H} {c : B → ℂ} {A : Subgroup B}
    (hc : HasSphericalCharacter ρ K A c W) {x : H} (hx : x ∈ W) (hne : x ≠ 0)
    (hf : ∀ k ∈ K, ρ k x = x) (hg : g ∈ A) (hy : y ∈ A) : c (g * y) = c g * c y := by
  have hinj : Set.InjOn (fun z : B × B => z.1 * z.2) ↑(s ×ˢ t) := by
    intro a ha b hb e
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.mp ha
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_product.mp hb
    have hm : (a.1 * a.2)⁻¹ * (b.1 * b.2) ∈ K := by
      change a.1 * a.2 = b.1 * b.2 at e
      rw [e, inv_mul_cancel]
      exact K.one_mem
    exact Prod.ext (h.unique hs ht ha₁ ha₂ hb₁ hb₂ hm).1 (h.unique hs ht ha₁ ha₂ hb₁ hb₂ hm).2
  apply smul_left_injective ℂ hne
  change c (g * y) • x = (c g * c y) • x
  rw [← hc _ (A.mul_mem hg hy) _ (h.transversal hs ht) x hx hf,
    Finset.sum_image hinj, Finset.sum_product]
  simp only [map_mul, Module.End.mul_apply, ← map_sum, hc y hy t ht x hx hf, map_smul,
    ← Finset.smul_sum, hc g hg s hs x hx hf, smul_smul, mul_comm (c y)]

section Adelic
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {V : Finset (FinitePlace F)} {U : HeckeSpectrum F G}
  {v : FinitePlace F}

local notation "A" => AdelicGroupPoints F G
local notation "P" => PlaceGroupPoints F G (Sum.inr v)
local notation "K₀" => CanonicalSelectedTrace.outside (G := G) U.K V
local notation "ins" => ofPlace F G (Sum.inr v)
local notation "pr" => atPlace F G (Sum.inr v)

private theorem place_comm (a : P) {z : A} (hz : pr z = 1) : ins a * z = z * ins a := by
  apply ext_atPlace F G
  intro i
  rw [map_mul, map_mul]
  by_cases h : i = .inr v
  · subst i
    rw [hz, mul_one, one_mul]
  · rw [atPlace_ofPlace_of_ne _ _ _ _ h, one_mul, mul_one]

theorem separated_place (hv : v ∉ V) (a : P) (s : Finset P) {z : A} (hz : pr z = 1)
    {t : Finset A} (ht : IsDoubleCosetTransversal K₀ z t) :
    Separated K₀ (ins a) z (s.image ins) t := by
  constructor
  · intro k hk
    let u := ins (pr k)
    have hu : u ∈ K₀ := U.ofPlace_mem_outside hv (hk.2.2 v hv)
    have hd : pr (k * u⁻¹) = 1 := by
      rw [map_mul, map_inv, show pr u = pr k from atPlace_ofPlace_same _ _ _ _, mul_inv_cancel]
    refine ⟨k * u⁻¹, (K₀).mul_mem hk ((K₀).inv_mem hu), u, hu, ?_⟩
    calc
      ins a * k * z = ins a * ((k * u⁻¹) * u) * z := by rw [inv_mul_cancel_right]
      _ = _ := by
        rw [← mul_assoc (ins a), place_comm a hd, mul_assoc _ u z,
          show u * z = z * u from place_comm _ hz]
        simp only [mul_assoc]
  · have hb (b : A) (h : b ∈ t) : pr b ∈ (U.K v).toSubgroup := by
      obtain ⟨k, hk, l, hl, rfl⟩ := ht.1 b h
      rw [map_mul, map_mul, hz, mul_one]
      exact (U.K v).mul_mem (hk.2.2 v hv) (hl.2.2 v hv)
    intro x hx b h y hy d hd e
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    rw [← map_inv, ← map_mul]
    apply U.ofPlace_mem_outside hv
    have he : pr ((ins i * b)⁻¹ * (ins j * d)) ∈ (U.K v).toSubgroup := e.2.2 v hv
    rw [map_mul, map_inv, map_mul, map_mul, atPlace_ofPlace_same, atPlace_ofPlace_same,
      mul_inv_rev, mul_assoc, ← mul_assoc i⁻¹] at he
    exact ((U.K v).toSubgroup.mul_mem_cancel_right (hb _ hd)).mp
      (((U.K v).toSubgroup.mul_mem_cancel_left ((U.K v).inv_mem (hb _ h))).mp he)

end Adelic
end Langlands.TraceFormula.Ordinary.OutsideRatios.Satake
