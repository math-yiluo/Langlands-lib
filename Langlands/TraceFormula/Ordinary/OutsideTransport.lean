import Langlands.TraceFormula.Ordinary.OutsideIsometry
import Langlands.TraceFormula.Ordinary.OutsideTranslation

/-! Transport between Satake families with matching twisted factors. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Classical Langlands.GMFamily Langlands.GMFamily.RootRestriction
open scoped CategoryTheory.MonObj RealInnerProductSpace
open Langlands.Global Langlands.Stabilization.Global

namespace Langlands.TraceFormula.Ordinary.OutsideRatios
open OutsideSplitting

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {φ : E →ₗᵢ[ℝ] E'} {R P : Finset E} {a L : Submodule ℝ E}
  {R' P' : Finset E'} {a' L' : Submodule ℝ E'}

namespace Isometry

/-- Partial products transported between two origins of the imaginary parameters. -/
def shift (φ : E →ₗᵢ[ℝ] E') (a : Submodule ℝ E) (a' : Submodule ℝ E')
    (x : E) (y : E') (f : E → PartialL) (β' : E') : PartialL :=
  (f (res φ β')).translate (coord a x (res φ β') - coord a' y β')

theorem shift_order {f : E → PartialL} (hf : ∀ β ∈ P, (f β).FiniteOrder)
    (hPφ : P.image φ = P') (x : E) (y : E') :
    ∀ β' ∈ P', (shift φ a a' x y f β').FiniteOrder := by
  rintro β' hβ'
  rw [← hPφ] at hβ'
  obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hβ'
  rw [shift, res_apply_self]
  exact (hf β hβ).translate _

theorem shift_coefficient (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hR' : IsRootSet R') (ha' : IsLeviSpace R' a')
    (hL : L ∈ leviSpaces R a) (hL' : L' ∈ leviSpaces R' a')
    (hRφ : R.image φ = R') (haφ : mapSub (φ := φ) a = a')
    (hLφ : mapSub (φ := φ) L = L') (hPφ : P.image φ = P')
    {f : E → PartialL} (hf : ∀ β ∈ P, (f β).FiniteOrder)
    (x : ↥(a ⊓ Lᗮ)) (y : ↥(a' ⊓ (L')ᗮ)) :
    partialCoefficient R' a' P' (shift φ a a' x y f) L' y =
      partialCoefficient R a P f L x := by
  have hx := partialCoefficient_translate (R := R) hf
    ((mem_leviSpaces_iff hR ha L).mp hL).1 (x : E) 0
  have hy := partialCoefficient_translate (R := R')
    (shift_order (a := a) (a' := a') hf hPφ (x : E) (y : E'))
    ((mem_leviSpaces_iff hR' ha' L').mp hL').1 (y : E') 0
  rw [zero_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at hx hy
  rw [← hx, ← hy]
  subst R' a' L' P'
  unfold partialCoefficient
  have hz : point φ (0 : ↥(a ⊓ Lᗮ)) = 0 := Subtype.ext (map_zero φ)
  rw [← hz]
  apply polynomial_map φ hR ha hR' ha' hL hL'
  intro β hβ
  funext t
  let u := coord a x β
  let v := coord (mapSub (φ := φ) a) y (φ β)
  change phaseSlope (1 / 2) (((shift φ a (mapSub (φ := φ) a) x y f (φ β)).translate v).axisRatio) t =
    phaseSlope (1 / 2) ((f β).translate u).axisRatio t
  rw [shift, res_apply_self, ((hf β hβ).translate _).phaseSlope_translate,
    (hf β hβ).phaseSlope_translate, (hf β hβ).phaseSlope_translate]
  dsimp [u, v]
  congr 1
  ring

end Isometry

namespace Satake

variable {F : Type} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} {U : HeckeSpectrum F G} {W : HeckeSpectrum F H}
  {V : Finset (FinitePlace F)} {p : U.Family V} {q : W.Family V}
  {D : P → Weight U} {D' : P' → Weight W}

/-- Local agreement at two parameters after a common isometry of the root arrangements. -/
def MatchesAt (φ : E →ₗᵢ[ℝ] E') (a : Submodule ℝ E) (a' : Submodule ℝ E')
    (D : P → Weight U) (D' : P' → Weight W) (p : U.Family V) (q : W.Family V)
    (x : E) (y : E') : Prop :=
  ∀ (β : P) (β' : P'), φ β = β' →
    (D β).scale = (D' β').scale ∧
      ∀ v ∉ V, ∀ z : ℂ,
        (block (D' β') q v).factor (z + Complex.I * (D' β').scale * coord a' y β') 0 =
        (block (D β) p v).factor (z + Complex.I * (D β).scale * coord a x β) 0

theorem Products.transport {f : E → PartialL} (hf : Products D p f)
    {x : E} {y : E'} (hPφ : P.image φ = P') (he : MatchesAt φ a a' D D' p q x y) :
    Products D' q (Isometry.shift φ a a' x y f) := by
  rintro ⟨β', hβ'⟩
  obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp (hPφ.symm ▸ hβ' : β' ∈ P.image φ)
  obtain ⟨hs, hl⟩ := he ⟨β, hβ⟩ ⟨φ β, hβ'⟩ rfl
  obtain ⟨hk, σ, hσ⟩ := hf ⟨β, hβ⟩
  change (f β).scale = _ at hk
  simp only [Isometry.shift, res_apply_self]
  refine ⟨hk.trans hs, σ, fun z hz => ?_⟩
  obtain ⟨hp, hn⟩ := hσ ((f β).line z (coord a x β - coord a' y (φ β))) (by
    simpa [PartialL.line, mul_assoc] using hz)
  refine ⟨hp.congr_fun fun v => ?_, hn⟩
  by_cases hv : v ∉ V
  · have h := hl v hv (z - Complex.I * (D' ⟨φ β, hβ'⟩).scale * coord a' y (φ β))
    dsimp only at h
    rw [sub_add_cancel, ← hs] at h
    simp only [Set.mulIndicator_of_mem (show v ∈ (V : Set (FinitePlace F))ᶜ from hv), h,
      PartialL.line, hk, Complex.ofReal_sub]
    congr 1
    ring
  · simp [hv]

theorem FiniteOrder.transport (hp : FiniteOrder D p)
    {x : E} {y : E'} (hPφ : P.image φ = P') (he : MatchesAt φ a a' D D' p q x y) :
    FiniteOrder D' q := by
  obtain ⟨f, hf, hg⟩ := hp
  exact ⟨_, hf.transport hPφ he, Isometry.shift_order hg hPφ x y⟩

variable [MeasurableSpace E'] [BorelSpace E']

theorem r_transport (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hR' : IsRootSet R') (ha' : IsLeviSpace R' a') (hP' : P' ∈ parabolics R' a')
    (hL : L ∈ leviSpaces R a) (hL' : L' ∈ leviSpaces R' a')
    (hRφ : R.image φ = R') (haφ : mapSub (φ := φ) a = a')
    (hLφ : mapSub (φ := φ) L = L') (hPφ : P.image φ = P')
    (hp : FiniteOrder D p) (hq : FiniteOrder D' q)
    (x : ↥(a ⊓ Lᗮ)) (y : ↥(a' ⊓ (L')ᗮ)) (he : MatchesAt φ a a' D D' p q x y) :
    r R' a' D' q hq L' y = r R a D p hp L x := by
  rw [r_eq hR' ha' hP' hq hL' (hp.choose_spec.1.transport hPφ he)]
  exact Isometry.shift_coefficient hR ha hR' ha' hL hL' hRφ haφ hLφ hPφ hp.choose_spec.2 x y

end Satake
end Langlands.TraceFormula.Ordinary.OutsideRatios
