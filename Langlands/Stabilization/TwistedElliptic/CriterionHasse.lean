import Langlands.Stabilization.Elliptic.FirstObstructionHasse
import Langlands.Stabilization.TwistedElliptic.CriterionTransporter

/-! # The geometric adelic Hasse principle in the twisted chart -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic Elliptic

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}

set_option maxHeartbeats 1000000 in
/-- A point of a simply connected group whose coboundary is geometric is
itself geometric modulo an adelic point. This is the universe-polymorphic
form of `Elliptic.exists_geometricDiagonal_mul_extend`. -/
theorem simplyConnected_diagonal_mul_extend (hG : IsSimplyConnected G) (g : WidePoints G)
    (hg : ∀ σ : Gal F, g * (action G σ g)⁻¹ ∈ (diagonal G).range) :
    ∃ (x : Geom G) (y : Lie.AffinePoints G 𝔸[F]), g = diagonal G x * extend G y := by
  classical
  have hred := hG.isSemisimple.isConnectedReductive
  have := hred.isAffineHom
  have := hred.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hinj : Function.Injective (diagonal G) :=
    CocharacterDatum.affineMap_injective _ (Algebra.TensorProduct.includeLeft_injective
      (S := F) (NumberField.AdeleRing.algebraMap_injective (𝓞 F) F))
  obtain ⟨E, hfin, hgal, g₀, hg₀⟩ := exists_levelMap_eq (A := 𝔸[F]) G g
  choose c hc using fun σ => MonoidHom.mem_range.mp (hg σ)
  have hcoc := map_mul_of_includeLeft_eq G g c hinj hc
  have hE := eq_one_of_mem_fixingSubgroup G g c hinj hc E g₀ hg₀
  let b := GaloisCocycleFiniteRecovery.value G c hcoc E hE
  have hb := GaloisCocycleFiniteRecovery.value_mul G c hcoc E hE
  have hb₀ := affineMap_includeLeft_value G g c hc hcoc E hE g₀ hg₀
  have hloc : (GaloisCocycle.ofValues b hb).LocallyTrivial := by
    refine Cocycle.RealLocallyTrivial.locallyTrivial_of_isSimplyConnected (fun w _ => ?_) hG
    let : CharZero w.Completion :=
      charZero_of_injective_algebraMap (algebraMap F w.Completion).injective
    exact isTrivial_baseChange_ofValues G b hb g₀ hb₀ (Kv := w.Completion)
      (Global.adeleProjection F (.inl w))
  have ht := numberFieldSimplyConnectedGaloisHasseKernel_of_absolute
    numberFieldAbsolutelyAlmostSimpleSimplyConnectedGaloisHasseKernel F G hG E
    (GaloisCocycle.ofValues b hb) hloc
  obtain ⟨f, hf⟩ := (GaloisCocycle.isTrivial_iff _).mp ht
  obtain ⟨y, hy⟩ := exists_extend_of_coboundary G b g₀ hb₀ f fun σ => by
    rw [← hf σ, GaloisCocycle.value_ofValues]
  refine ⟨Lie.affineMap G E.val f, y, ?_⟩
  rw [← hg₀, hy, map_mul, affineMap_levelMap_includeLeft, affineMap_levelMap_extend]
  rfl

/-- A change of chart with descent by `U` turns a geometric twisted
coboundary into a geometric one. It suffices that the original group is
simply connected. -/
theorem diagonal_twisted_coboundary (hG : IsSimplyConnected G)
    (e : WidePoints G ≃* WidePoints H) (e₀ : Geom G ≃* Geom H)
    (hd : ∀ x, e (diagonal G x) = diagonal H (e₀ x)) (U : Gal F → Geom H)
    (he : ∀ σ g, e (action G σ g) = diagonal H (U σ) * action H σ (e g) *
      (diagonal H (U σ))⁻¹)
    (X : WidePoints H)
    (hX : ∀ σ, X * diagonal H (U σ) * (action H σ X)⁻¹ ∈ (diagonal H).range) :
    ∃ x₀ : Geom H, ∀ σ, X * diagonal H (U σ) * (action H σ X)⁻¹ =
      diagonal H (x₀ * U σ * (σ • x₀)⁻¹) := by
  obtain ⟨g, rfl⟩ := e.surjective X
  have key (σ : Gal F) :
      e (g * (action G σ g)⁻¹) =
        e g * diagonal H (U σ) * (action H σ (e g))⁻¹ * (diagonal H (U σ))⁻¹ := by
    rw [map_mul, map_inv, he]
    group
  have hg : ∀ σ, g * (action G σ g)⁻¹ ∈ (diagonal G).range := by
    intro σ
    obtain ⟨v, hv⟩ := hX σ
    refine ⟨e₀.symm (v * (U σ)⁻¹), e.injective ?_⟩
    rw [hd, MulEquiv.apply_symm_apply, map_mul, map_inv, hv, key]
  obtain ⟨x, y, hxy⟩ := simplyConnected_diagonal_mul_extend hG g hg
  refine ⟨e₀ x, fun σ => ?_⟩
  have hh : g * (action G σ g)⁻¹ = diagonal G x * (action G σ (diagonal G x))⁻¹ := by
    rw [hxy, map_mul, action_extend]
    group
  apply mul_right_cancel (b := (diagonal H (U σ))⁻¹)
  rw [← key, hh, map_mul, map_inv, he, hd, action_diagonal_smul]
  simp only [map_mul, map_inv]
  group

end Langlands.Stabilization.TwistedElliptic
