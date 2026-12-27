import Langlands.Stabilization.Global.HeckeLocalCharacter

/-! # Bounds and involution on the spherical eigenvalues at outside places -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical InnerProductSpace ComplexConjugate
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete Langlands.Stabilization.Global

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.Satake

section Local
variable {B : Type*} [Group B] {K : Subgroup B} {f : B → ℂ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : _root_.Representation ℂ B H} {x : H}

/-- The bound and the involution formula with double coset degrees retained. -/
def SphericalBounds (K : Subgroup B) (f : B → ℂ) : Prop :=
  ∀ (g : B) (s : Finset B), IsDoubleCosetTransversal K g s →
    ‖f g‖ ≤ s.card ∧ ∀ t : Finset B, IsDoubleCosetTransversal K g⁻¹ t →
      t.card * f g = s.card * conj (f g⁻¹)

theorem degree_pos {g : B} {s : Finset B} (hs : IsDoubleCosetTransversal K g s) : 0 < s.card := by
  obtain ⟨z, hz, _⟩ := hs.2 1 K.one_mem 1 K.one_mem
  exact Finset.card_pos.mpr ⟨z, hz.1⟩

private theorem inner_invariant (hu : ∀ (g : B) (x : H), ‖ρ g x‖ = ‖x‖)
    (g : B) (x y : H) : ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ :=
  (show H →ₗᵢ[ℂ] H from ⟨ρ g, hu g⟩).inner_map_map x y

private theorem eigen_inner (hu : ∀ (g : B) (x : H), ‖ρ g x‖ = ‖x‖)
    (hf : ∀ k ∈ K, ρ k x = x) (g : B) (s : Finset B) (hs : IsDoubleCosetTransversal K g s)
    (he : ∑ a ∈ s, ρ a x = f g • x) :
    f g * ⟪x, x⟫_ℂ = s.card * ⟪x, ρ g x⟫_ℂ := by
  rw [← inner_smul_right, ← he, inner_sum]
  have ha (a : B) (h : a ∈ s) : ⟪x, ρ a x⟫_ℂ = ⟪x, ρ g x⟫_ℂ := by
    obtain ⟨k, hk, l, hl, rfl⟩ := hs.1 a h
    have h' := inner_invariant hu k x (ρ g x)
    rw [hf k hk] at h'
    simp only [map_mul, Module.End.mul_apply, hf l hl, h']
  rw [Finset.sum_congr rfl ha, Finset.sum_const, nsmul_eq_mul]

theorem sphericalBounds_of_eigenvector (hu : ∀ (g : B) (x : H), ‖ρ g x‖ = ‖x‖)
    (hne : x ≠ 0) (hf : ∀ k ∈ K, ρ k x = x)
    (he : ∀ (g : B) (s : Finset B), IsDoubleCosetTransversal K g s →
      ∑ a ∈ s, ρ a x = f g • x) : SphericalBounds K f := by
  intro g s hs
  constructor
  · apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hne)
    rw [← norm_smul, ← he g s hs]
    refine (norm_sum_le _ _).trans ?_
    simp only [hu, Finset.sum_const, nsmul_eq_mul, le_refl]
  · intro t ht
    have ht' := congrArg (starRingEnd ℂ) (eigen_inner hu hf g⁻¹ t ht (he g⁻¹ t ht))
    have hi := inner_invariant hu g (ρ g⁻¹ x) x
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at hi
    simp only [map_mul, map_natCast, inner_conj_symm, ← hi] at ht'
    apply mul_right_cancel₀ (inner_self_ne_zero.mpr hne)
    rw [mul_assoc, eigen_inner hu hf g s hs (he g s hs), mul_assoc (s.card : ℂ), ht',
      mul_left_comm]

end Local

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {V : Finset (FinitePlace F)} {U : HeckeSpectrum F G}

/-- The degree bound and normalized involution for the chosen Frobenius classes. -/
def Spherical (p : U.Family V) : Prop :=
  ∀ v (hv : v ∉ V), SphericalBounds (U.K v).toSubgroup (U.eval v (p.value v hv))

local notation "A" => AdelicGroupPoints F G
local notation "K₀" => CanonicalSelectedTrace.outside (G := G) U.K V
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : _root_.Representation ℂ (AdelicGroupPoints F G) H} {W : Submodule ℂ H}
  {c : AdelicGroupPoints F G → ℂ} {x : H}

theorem spherical_of_selected (hu : ∀ (g : A) (x : H), ‖ρ g x‖ = ‖x‖)
    (hc : HasSphericalCharacter ρ K₀ (awayPoints F G V) c W)
    (hx : x ∈ W) (hne : x ≠ 0) (hf : ∀ k ∈ K₀, ρ k x = x) {p : U.Family V}
    (he : ∀ v (hv : v ∉ V) g, c (atOnePlace F G v g) = U.eval v (p.value v hv) g) :
    Spherical p := by
  intro v hv
  let i := ofPlace F G (.inr v)
  have hi : Function.Injective i := by
    intro a b h
    simpa only [i, atPlace_ofPlace_same] using congrArg (atPlace F G (.inr v)) h
  refine sphericalBounds_of_eigenvector (ρ := ρ.comp i) (fun g => hu (i g)) hne
    (fun _ hk => hf _ (U.ofPlace_mem_outside hv hk)) ?_
  intro g s hs
  have h := hc _ (ofPlace_mem_away hv g) _ (U.transversal_ofPlace hv hs) x hx hf
  rw [Finset.sum_image hi.injOn, ← atOnePlace_eq_ofPlace, he v hv] at h
  exact h

theorem exists_spherical (hs : U.SatakeSurjective) (hg : U.bad ⊆ V)
    (hu : ∀ (g : A) (x : H), ‖ρ g x‖ = ‖x‖)
    (hc : HasSphericalCharacter ρ K₀ (awayPoints F G V) c W)
    (hx : x ∈ W) (hne : x ≠ 0) (hf : ∀ k ∈ K₀, ρ k x = x) :
    ∃ p : U.Family V, Spherical p ∧
      ∀ v (hv : v ∉ V) g, c (atOnePlace F G v g) = U.eval v (p.value v hv) g := by
  choose a ha using fun v (hv : v ∉ V) => hs v (fun h => hv (hg h)) _
    (U.local_spherical ρ hu hc hx hne hf hv)
  let p : U.Family V := ⟨hg, a⟩
  have he (v) (hv : v ∉ V) (g) : c (atOnePlace F G v g) = U.eval v (p.value v hv) g :=
    (congrFun (ha v hv) g).symm
  exact ⟨p, spherical_of_selected hu hc hx hne hf he, he⟩

end Langlands.TraceFormula.Ordinary.OutsideRatios.Satake
