import Langlands.Stabilization.TwistedElliptic.ToralUnramified
import Langlands.Stabilization.TwistedElliptic.ToralEvaluation
import Langlands.Stabilization.TwistedElliptic.ToralCosets
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof

/-! # Toral neutralization at almost all finite projections -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Filter NumberField
open scoped CategoryTheory.MonObj TensorProduct NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic.Neutralization

open Global GroupScheme Elliptic.AdelicLocalization Adelic
open Approximation (Level res lc onto)
open scoped Approximation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

variable {F : Type u} [Field F] [NumberField F]

open GroupScheme.TorusPointsTensorGalois

variable (T : CommGroupScheme (Spec (CommRingCat.of F)))

private theorem larger (hT : IsTorus T.toGrp) (D : Level F) :
    ∃ E : Level F, D ≤ E ∧ IsSplitTorus (baseChanged F E T).toGrp := by
  obtain ⟨L, _, _, _, _, hs⟩ := torusFiniteGaloisSplitting F T.toGrp hT
  let i : L →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  have : FiniteDimensional F i.fieldRange := i.equivFieldRange.toLinearEquiv.finiteDimensional
  have : IsGalois F i.fieldRange := IsGalois.of_algEquiv i.equivFieldRange
  let E : Level F := .mk (D.1 ⊔ i.fieldRange)
  have hle : i.fieldRange ≤ E.1 := le_sup_right
  let j : L →ₐ[F] E := (IntermediateField.inclusion hle).comp i.equivFieldRange.toAlgHom
  let := j.toAlgebra
  have : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  exact ⟨E, show D.1 ≤ E.1 from le_sup_left, hs.baseChange_fieldTower F L E T.toGrp⟩

section Finite

variable (E : Type u) [Field E] [NumberField E] [Algebra F E]
  [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)] [IsGalois F E]
  (hs : IsSplitTorus (baseChanged F E T).toGrp)
  (z : Gal(E/F) → Gal(E/F) → AP F E T)

private abbrev V (v : FinPl F) (g h l : Gal(E/F)) := proj F E T (.inl v) g (z h l)

include hs in
private theorem finite_solution
    (hz : ∀ v g h l, V T E z v g h l * V T E z v 1 g (h * l) =
      V T E z v 1 (g * h) l * V T E z v 1 g h) :
    ∃ b : Gal(E/F) → AP F E T, ∀ᶠ v in cofinite, ∀ g h l,
      proj F E T (.inl v) g (b h) * proj F E T (.inl v) (g * h) (b l) * V T E z v g h l =
        proj F E T (.inl v) g (b (h * l)) := by
  classical
  have hall : ∀ᶠ v in cofinite, ∃ f : Gal(E/F) → Gal(E/F) → LP F T (.inl v),
      (∀ g h, f g h ∈ integral F E T hs v) ∧
      (∀ (σ : Γ F (.inl v)) g h, σ • f g h = f (d F E (.inl v) σ * g) h) ∧
      ∀ g h l, f g h * f (g * h) l * V T E z v g h l = f g (h * l) := by
    have hi : ∀ᶠ v in cofinite, ∀ g h l, V T E z v g h l ∈ integral F E T hs v :=
      eventually_all.mpr fun g => eventually_all.mpr fun h => eventually_all.mpr fun l =>
        eventually_proj F E T hs (z h l) g
    filter_upwards [eventually_unramified F E, hi] with v he hI
    let r := d F E (.inl v)
    let D := V T E z v 1
    have heq (σ : Γ F (.inl v)) (g h : Gal(E/F)) : V T E z v (r σ) g h = σ • D g h := by
      unfold D V
      rw [act_proj, mul_one]
    obtain ⟨a, ha, hf, ham⟩ := unramified_two F E T hs v he (fun σ τ => D (r σ) (r τ))
      (by intro σ τ υ; rw [← heq, map_mul, map_mul]; exact hz v _ _ _)
      (fun _ _ => hI 1 _ _) (by intro σ σ' τ τ' h k; unfold r; rw [h, k])
    exact extendNeutralization r (fun _ => 1) D (fun _ _ => 1) (V T E z v)
      (fun _ _ _ => mul_comm _ _) (fun g h l => (hz v g h l).trans (mul_comm _ _))
      (fun _ _ _ => rfl) heq a ham hf (integral F E T hs v) ha (hI 1) (fun _ _ h => h)
  let Good (v : FinPl F) := ∃ f : Gal(E/F) → Gal(E/F) → LP F T (.inl v),
      (∀ g h, f g h ∈ integral F E T hs v) ∧
      (∀ (σ : Γ F (.inl v)) g h, σ • f g h = f (d F E (.inl v) σ * g) h) ∧
      ∀ g h l, f g h * f (g * h) l * V T E z v g h l = f g (h * l)
  change ∀ᶠ v in cofinite, Good v at hall
  let f (h : Gal(E/F)) : ∀ p, Gal(E/F) → LP F T p
    | .inl v, g => if hv : Good v then hv.choose g h else 1
    | .inr _, _ => 1
  have he (h : Gal(E/F)) : ∀ p (σ : Γ F p) g, σ • f h p g = f h p (d F E p σ * g) := by
    rintro (v|v) σ g
    · by_cases hv : Good v
      · simpa only [f, dite_eq_left hv] using hv.choose_spec.2.1 σ g h
      · simp [f, hv]
    · simp [f]
  have hi (h : Gal(E/F)) : ∀ᶠ v in cofinite, ∀ g, f h (.inl v) g ∈ integral F E T hs v := by
    filter_upwards [hall] with v hv g
    simpa only [f, dite_eq_left hv] using hv.choose_spec.1 g h
  choose b hb using fun h => proj_glue F E T hs (f h) (he h) (hi h)
  refine ⟨b, ?_⟩
  filter_upwards [hall] with v hv g h l
  rw [hb, hb, hb]
  simpa only [f, dite_eq_left hv] using hv.choose_spec.2.2 g h l

end Finite

/-- At almost all finite places one torus cochain solves the equation at all
conjugate projections. -/
theorem good_solution (hT : IsTorus T.toGrp)
    (z : Gal F × Gal F → WidePoints T.toGrp) (hl : IsLocallyConstant z)
    (hz : ∀ σ τ υ, Adelic.action T.toGrp σ (z (τ, υ)) * z (σ, τ * υ) = z (σ * τ, υ) * z (σ, τ)) :
    ∃ b : Gal F → WidePoints T.toGrp, IsLocallyConstant b ∧
      ∀ᶠ v in cofinite, ∀ g h l, ev (.inl v) T.toGrp g (b h) * ev (.inl v) T.toGrp (g * h) (b l) *
        ev (.inl v) T.toGrp g (z (h,l)) = ev (.inl v) T.toGrp g (b (h*l)) := by
  obtain ⟨D, hD⟩ := Approximation.cochain_level hT z hl
  obtain ⟨E, hE, hs⟩ := larger T hT D
  let : NumberField E := NumberField.of_module_finite F E
  obtain ⟨y, hy⟩ := hD E hE hs
  let w (g h : E ≃ₐ[F] E) : AP F E T := (Approximation.chart E hs).symm (y g h)
  have hw (v : FinPl F) (g h l : Gal F) :
      ev (.inl v) T.toGrp g (z (h,l)) = V T E w v (res E g) (res E h) (res E l) := by
    rw [← hy]
    exact ev_level (.inl v) T.toGrp E g (w _ _)
  have hw' (v : FinPl F) (g h l : E ≃ₐ[F] E) :
      V T E w v g h l * V T E w v 1 g (h * l) = V T E w v 1 (g * h) l * V T E w v 1 g h := by
    obtain ⟨σ, rfl⟩ := onto E g
    obtain ⟨τ, rfl⟩ := onto E h
    obtain ⟨υ, rfl⟩ := onto E l
    have e := congrArg (ev (.inl v) T.toGrp 1) (hz σ τ υ)
    rw [map_mul, map_mul, ev_action, one_mul, hw, hw, hw, hw, map_one, map_mul, map_mul] at e
    exact e
  obtain ⟨b, hb⟩ := finite_solution T E hs w hw'
  let up : AP F E T →* WidePoints T.toGrp :=
    Lie.affineMap T.toGrp (Elliptic.levelMap (A := 𝔸[F]) E.toIntermediateField)
  refine ⟨fun g => up (b (res E g)), (lc E).comp (fun s => up (b s)), ?_⟩
  filter_upwards [hb] with v hv g h l
  unfold up
  rw [hw, ev_level, ev_level, ev_level, map_mul, map_mul]
  exact hv _ _ _

end Langlands.Stabilization.TwistedElliptic.Neutralization
