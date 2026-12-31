import Langlands.Stabilization.TwistedElliptic.ToralEvaluation

/-! # Finite changes of locally constant adelic cochains -/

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

open scoped _root_.Topology
open GaloisCohomology.Local

/-- A locally constant function factors through every sufficiently large level. -/
theorem factors {Y : Type*} {w : Gal F → Y} (h : IsLocallyConstant w) :
    ∃ L : Level F, ∀ E : Level F, L ≤ E → ∀ g h, res E g = res E h → w g = w h := by
  obtain ⟨L, hL⟩ := exists_finiteGalois_rightInvariant F (AlgebraicClosure F) h
  refine ⟨L, fun E hE g k he => ?_⟩
  have hm := IntermediateField.fixingSubgroup_le
    (show L.toIntermediateField ≤ E.toIntermediateField from hE)
  have e := hL g (g⁻¹ * k) (hm (inv_mul_mem_fixingSubgroup F (AlgebraicClosure F) he))
  rw [mul_inv_cancel_left] at e
  exact e.symm

private theorem lc_of_cofinite {D : Pl F → Type*} {f a : Gal F → ∀ p, D p}
    (ha : IsLocallyConstant a) (hf : ∀ p, IsLocallyConstant (fun g => f g p))
    (he : ∀ᶠ v in cofinite, ∀ g, f g (.inl v) = a g (.inl v)) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hfin := eventually_cofinite.mp he
  have ht : ∀ᶠ k in 𝓝 g, ∀ v, f k (.inr v) = f g (.inr v) :=
    eventually_all.mpr fun v => (hf (.inr v)).eventually_eq g
  have hu : ∀ᶠ k in 𝓝 g, ∀ v ∈ {v | ¬ ∀ s, f s (.inl v) = a s (.inl v)},
      f k (.inl v) = f g (.inl v) :=
    (eventually_all_finite hfin).mpr fun v _ => (hf (.inl v)).eventually_eq g
  filter_upwards [ha.eventually_eq g, ht, hu] with k hak htk huk
  funext p
  cases p with
  | inr v => exact htk v
  | inl v =>
    by_cases h : ∀ s, f s (.inl v) = a s (.inl v)
    · rw [h, h, hak]
    · exact huk v h

private theorem scalar_glue (x : GeomAdeles F) (f : ∀ p, Gal F → Ω F p)
    (hl : ∀ p, IsLocallyConstant (f p)) (he : ∀ p (τ : Γ F p) g, τ (f p g) = f p (down F p τ * g))
    (hx : ∀ᶠ v in cofinite, ∀ g, f (.inl v) g = place (.inl v) g x) :
    ∃ y : GeomAdeles F, ∀ p g, place p g y = f p g := by
  classical
  obtain ⟨K,hfin,hgal,hK⟩ := Elliptic.exists_finiteGalois_subset_range {x} (Set.finite_singleton x)
  let L : Level F := .mk K
  obtain ⟨a, ha⟩ := hK x (Set.mem_singleton _)
  change Elliptic.levelMap K a = x at ha
  have hc : IsLocallyConstant (fun g => fun p => place p g x) := by
    have heq : (fun g => fun p => place p g x) =
        fun g => fun p => atPlace F L p (res L g) a := by
      funext g p
      rw [← place_level, AlgHom.comp_apply]
      exact congrArg (place p g) ha.symm
    rw [heq]
    exact (lc L).comp (fun s => fun p => atPlace F L p s a)
  obtain ⟨M, hM⟩ := factors (lc_of_cofinite (f := fun g p => f p g) hc hl hx)
  let E := L ⊔ M
  let : NumberField E := NumberField.of_module_finite F E
  have hE : K ≤ E.toIntermediateField := show L ≤ E from le_sup_left
  let i := Algebra.TensorProduct.map (IntermediateField.inclusion hE) (AlgHom.id F 𝔸[F])
  have hi : (Elliptic.levelMap (A := 𝔸[F]) E.toIntermediateField).comp i = Elliptic.levelMap K :=
    Algebra.TensorProduct.ext' fun _ _ => rfl
  have ha' : Elliptic.levelMap E.toIntermediateField (i a) = x := by
    rw [← AlgHom.comp_apply, hi, ha]
  choose s hs using onto E
  let f' (p : Pl F) (g : E ≃ₐ[F] E) := f p (s g)
  have hf' (p : Pl F) (g : Gal F) : f' p (res E g) = f p g :=
    congrFun (hM E le_sup_right _ _ (hs _)) p
  have he' (p : Pl F) (τ : Γ F p) (g : E ≃ₐ[F] E) :
      τ (f' p g) = f' p (d F E p τ * g) := by
    obtain ⟨g, rfl⟩ := onto E g
    change τ (f' p _) = f' p (res E (down F p τ) * res E g)
    rw [hf', ← map_mul, hf', he]
  have hI : ∀ᶠ v in cofinite, ∀ g, atPlace F E (.inl v) g (i a) ∈ integers F E v :=
    eventually_all.mpr fun g => eventually_atPlace F E (i a) g
  have hi' : ∀ᶠ v in cofinite, ∀ g, f' (.inl v) g ∈ integers F E v := by
    filter_upwards [hI, hx] with v hv hf g
    obtain ⟨g, rfl⟩ := onto E g
    rw [hf', hf, ← ha', ← AlgHom.comp_apply, place_level]
    exact hv _
  obtain ⟨y,hy⟩ := atPlace_glue F E f' he' hi'
  refine ⟨Elliptic.levelMap E.toIntermediateField y, fun p g => ?_⟩
  rw [← AlgHom.comp_apply, place_level, hy, hf']

variable (C : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom C.X.hom]

theorem point_glue (x : WidePoints C) (f : ∀ p, Gal F → At p C)
    (hl : ∀ p, IsLocallyConstant (f p))
    (he : ∀ p (τ : Γ F p) g, τ • f p g = f p (down F p τ * g))
    (hx : ∀ᶠ v in cofinite, ∀ g, f (.inl v) g = ev (.inl v) C g x) :
    ∃ y : WidePoints C, ∀ p g, ev p C g y = f p g := by
  let a (p : Pl F) (g : Gal F) := Lie.pointCoordinates C (f p g)
  have hc (c : Lie.coordinateAlgebra C) :
      ∃ y : GeomAdeles F, ∀ p g, place p g y = a p g c := by
    apply scalar_glue (Lie.pointCoordinates C x c)
    · exact fun p => (hl p).comp (fun b => Lie.pointCoordinates C b c)
    · intro p τ g
      unfold a
      rw [← he]
      change _ = Lie.pointCoordinates C (Lie.affineMap C (τ.restrictScalars F).toAlgHom (f p g)) c
      rw [Lie.pointCoordinates_naturality]
      rfl
    · filter_upwards [hx] with v hv g
      unfold a
      rw [hv, ev, Lie.pointCoordinates_naturality]
      rfl
  choose y hy using hc
  let φ : Lie.coordinateAlgebra C →ₐ[F] GeomAdeles F := {
    toFun := y
    map_zero' := place_ext (by intro p g; rw [hy, map_zero, map_zero])
    map_one' := place_ext (by intro p g; rw [hy, map_one, map_one])
    map_add' := fun b c => place_ext (by intro p g; rw [hy, map_add, map_add, hy, hy])
    map_mul' := fun b c => place_ext (by intro p g; rw [hy, map_mul, map_mul, hy, hy])
    commutes' := fun t => place_ext (by intro p g; rw [hy, AlgHom.commutes, AlgHom.commutes]) }
  refine ⟨(Lie.pointCoordinates C).symm φ, fun p g => ?_⟩
  apply (Lie.pointCoordinates C).injective
  rw [ev, Lie.pointCoordinates_naturality, Equiv.apply_symm_apply]
  exact AlgHom.ext fun c => hy c p g

/-- Interpolate a family of locally constant cochains agreeing with an adelic
cochain outside finitely many places, preserving local constancy. -/
theorem cochain_glue (x : Gal F → WidePoints C) (hx : IsLocallyConstant x)
    (f : Gal F → ∀ p, Gal F → At p C) (hl : ∀ p, IsLocallyConstant (fun h => f h p))
    (hr : ∀ h p, IsLocallyConstant (f h p))
    (he : ∀ h p (τ : Γ F p) g, τ • f h p g = f h p (down F p τ * g))
    (hf : ∀ᶠ v in cofinite, ∀ h g, f h (.inl v) g = ev (.inl v) C g (x h)) :
    ∃ y : Gal F → WidePoints C, IsLocallyConstant y ∧ ∀ h p g, ev p C g (y h) = f h p g := by
  choose y hy using fun h => point_glue C (x h) (f h) (hr h) (he h) (hf.mono fun _ hv => hv h)
  have hc : IsLocallyConstant f := lc_of_cofinite
    (hx.comp (fun t => fun p g => ev p C g t)) hl (hf.mono fun _ hv h => funext (hv h))
  refine ⟨y, ?_, hy⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro h
  filter_upwards [hc.eventually_eq h] with k hk
  exact ev_ext (fun p g => by rw [hy, hy, hk])

end Langlands.Stabilization.TwistedElliptic.Neutralization
