import Langlands.Stabilization.TwistedElliptic.InnerImageHasse
import Langlands.Stabilization.TwistedElliptic.CriterionCrossedRealization
import Langlands.Stabilization.TwistedElliptic.SpecialBracketReductionProof
import Langlands.Stabilization.TwistedElliptic.AdelicChartDescentProof

/-! # Correcting a crossed cocycle with trivial adelic projection -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic.InnerImage

open GroupScheme Adelic Elliptic InnerAbCore
open GroupScheme.GaloisCocycle

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F : Type u} [Field F] [NumberField F]
  {C D G : GroupScheme (Spec (CommRingCat.of F))}

private theorem common_level (c : Gal F → Geom C) (hc : IsLocallyConstant c) (ho : c 1 = 1)
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (x : WidePoints G) :
    ∃ (E : FiniteGaloisIntermediateField F (AlgebraicClosure F))
      (y : Lie.AffinePoints G (E ⊗[F] 𝔸[F])), Lie.affineMap G (levelMap E.1) y = x ∧
      ∀ σ ∈ E.1.fixingSubgroup, c σ = 1 := by
  obtain ⟨L, hL⟩ := GaloisCohomology.Local.exists_finiteGalois_rightInvariant F _ hc
  obtain ⟨K, hfin, hgal, y, hy⟩ := exists_levelMap_eq (A := 𝔸[F]) G x
  let M : FiniteGaloisIntermediateField F (AlgebraicClosure F) := ⟨K⟩
  let E := M ⊔ L
  have hK : K ≤ E.1 := (FiniteGaloisIntermediateField.le_iff M E).mp le_sup_left
  have hLE : L.1 ≤ E.1 := (FiniteGaloisIntermediateField.le_iff L E).mp le_sup_right
  let r := Algebra.TensorProduct.map (IntermediateField.inclusion hK) (AlgHom.id F 𝔸[F])
  have hr : (levelMap E.1).comp r = levelMap K := by ext <;> simp [r, levelMap]
  refine ⟨E, Lie.affineMap (B := E ⊗[F] 𝔸[F]) G r y, ?_, fun σ hσ => ?_⟩
  · rw [← Lie.affineMap_comp, hr, hy]
  · simpa only [one_mul, ho] using hL 1 σ (IntermediateField.fixingSubgroup_le hLE hσ)

private theorem locally_trivial [IsAffine G.X.left]
    (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E] [IsGalois F E]
    (ξ : Cocycle G (cover F E)) (x : Lie.AffinePoints G (E ⊗[F] 𝔸[F]))
    (hx : ∀ σ : Gal F, diagonal G (value (ξ.refine (coverMap F E (AlgebraicClosure F))) σ) =
      Lie.affineMap G (levelMap E) x * (action G σ (Lie.affineMap G (levelMap E) x))⁻¹) :
    ξ.LocallyTrivial := by
  have he (s : E ≃ₐ[F] E) :
      Lie.affineMap G (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] 𝔸[F]) (value ξ s) =
        x * (TensorGaloisPoint.conjugate F E 𝔸[F] G s x)⁻¹ := by
    obtain ⟨σ, rfl⟩ : ∃ σ : Gal F, σ.restrictNormal E = s :=
      ⟨s.liftNormal (AlgebraicClosure F), s.restrict_liftNormal _⟩
    apply CocharacterDatum.affineMap_injective (levelMap (A := 𝔸[F]) E) (levelMap_injective E)
    rw [affineMap_levelMap_includeLeft, map_mul, map_inv, affineMap_levelMap_conjugate]
    have h := hx σ
    rw [value_refine, relativeExtend_eq_affineMap] at h
    exact h
  let ζ := ofValues (value ξ) (value_mul ξ)
  have hz : ζ.LocallyTrivial := by
    rintro (w | v)
    · let : CharZero w.Completion :=
        charZero_of_injective_algebraMap (algebraMap F w.Completion).injective
      exact isTrivial_baseChange_ofValues G (value ξ) (value_mul ξ) x he (Kv := w.Completion)
        (Global.adeleProjection F (.inl w))
    · let : CharZero (v.adicCompletion F) :=
        charZero_of_injective_algebraMap (algebraMap F (v.adicCompletion F)).injective
      exact isTrivial_baseChange_ofValues G (value ξ) (value_mul ξ) x he (Kv := v.adicCompletion F)
        (Global.adeleProjection F (.inr v))
  apply Cocycle.LocallyTrivial.of_cohomologous _ hz
  exact Cocycle.cohomologous_of_toFun_eq
    (toFun_eq_of_value_eq ζ ξ (fun σ => value_ofValues _ _ σ))

/-- If a geometric cocycle on the cover projects to an adelic coboundary,
its projection is already a geometric coboundary. -/
private theorem geometric_projection {π : C ⟶ D} {d : D ⟶ G}
    (h : IsSimplyConnectedDerivedCover d π) (c : Gal F → Geom C) (hc : IsLocallyConstant c)
    (hm : ∀ σ τ, c (σ * τ) = c σ * GaloisPoint.conjugate F (AlgebraicClosure F) C σ (c τ))
    (x : WidePoints G) (hx : ∀ σ, diagonal G (GaloisH1.onPoints (π ≫ d) (c σ)) =
      x * (action G σ x)⁻¹) :
    ∃ a : Geom G, ∀ σ : Gal F, GaloisH1.onPoints (π ≫ d) (c σ) = a * (σ • a)⁻¹ := by
  have : IsAffineHom G.X.hom := h.isConnectedReductive.isAffineHom
  have : Smooth G.X.hom := h.isConnectedReductive.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffineHom C.X.hom :=
    h.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.isAffineHom
  have : IsAffine C.X.left := isAffine_of_isAffineHom C.X.hom
  have ho : c 1 = 1 := by
    have h1 : GaloisPoint.conjugate F (AlgebraicClosure F) C 1 (c 1) = c 1 :=
      one_smul (Gal F) (c 1)
    have hh := hm 1 1
    rw [one_mul, h1] at hh
    exact (mul_left_cancel ((mul_one (c 1)).trans hh)).symm
  obtain ⟨E, y, hy, hE⟩ := common_level c hc ho x
  let b := GaloisCocycleFiniteRecovery.value C c hm E.1 hE
  let ξ := ofValues b (GaloisCocycleFiniteRecovery.value_mul C c hm E.1 hE)
  let ζ := ξ.map (π ≫ d)
  let r := coverMap F E (AlgebraicClosure F)
  have he (σ : Gal F) : value (ζ.refine r) σ = GaloisH1.onPoints (π ≫ d) (c σ) := by
    change GaloisH1.onPoints (π ≫ d) (value (ξ.refine r) σ) = _
    unfold r ξ
    rw [value_refine, value_ofValues]
    exact congrArg _ (GaloisCocycleFiniteRecovery.extend_value C c hm E.1 hE σ)
  have hl : ζ.LocallyTrivial := locally_trivial E.1 ζ y (by
    intro σ
    rw [he, hy, hx])
  obtain ⟨a, ha⟩ := (trivial_projection h E.1 ξ hl).refine r
  refine ⟨a, fun σ => ?_⟩
  rw [← he]
  exact (ha (𝟙 _) (arrow F (AlgebraicClosure F) σ)).trans
    (GaloisCocycle.value_coboundary (k := F) (L := AlgebraicClosure F) a σ)

/-- A crossed cocycle with projected coboundary `x` can be made diagonal
by `v` so that the corrected trivialization is diagonal times adelic. -/
theorem correction {π : C ⟶ D} {d : D ⟶ G} (h : IsSimplyConnectedDerivedCover d π)
    (m : Gal F → WidePoints C) (hm : IsLocallyConstant m)
    (hcross : ∀ σ τ, m (σ * τ) = m σ * action C σ (m τ))
    (x : WidePoints G) (hx : ∀ σ, wideMap (π ≫ d) (m σ) = x * (action G σ x)⁻¹) :
    ∃ (v : WidePoints C) (a : Geom G) (g : Lie.AffinePoints G 𝔸[F]),
      wideMap (π ≫ d) v * x = diagonal G a * extend G g ∧
      ∀ σ, v * m σ * (action C σ v)⁻¹ ∈ (diagonal C).range := by
  have hC := h.isSimplyConnectedCover.isSimplyConnected
  have hred := hC.isSemisimple.isConnectedReductive
  have : IsAffineHom C.X.hom := hred.isAffineHom
  have : Smooth C.X.hom := hred.smooth
  have : IsAffine C.X.left := isAffine_of_isAffineHom C.X.hom
  have : IsAffineHom G.X.hom := h.isConnectedReductive.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hinj : Function.Injective (diagonal C) :=
    CocharacterDatum.affineMap_injective _ (Algebra.TensorProduct.includeLeft_injective
      (S := F) (NumberField.AdeleRing.algebraMap_injective (𝓞 F) F))
  obtain ⟨v, hv⟩ := crossedRealization C hC m hm hcross
  choose c hc using fun σ => MonoidHom.mem_range.mp (hv σ)
  have hl : IsLocallyConstant c := by
    obtain ⟨H, hH, hfix⟩ := AdelicCoefficient.exists_open_fix C v
    have hlv := AdelicCoefficient.isLocallyConstant_orbit _ v hH H.one_mem hfix
    refine IsLocallyConstant.desc c (diagonal C) ?_ hinj
    have he : diagonal C ∘ c =
        (fun p : WidePoints C × WidePoints C => v * p.1 * p.2⁻¹) ∘
          fun σ => (m σ, action C σ v) := funext hc
    rw [he]
    exact (hm.prodMk hlv).comp _
  have hmc (σ τ : Gal F) : c (σ * τ) =
      c σ * GaloisPoint.conjugate F (AlgebraicClosure F) C σ (c τ) := by
    change c (σ * τ) = c σ * (σ • c τ)
    apply hinj
    rw [map_mul, ← action_diagonal' σ (c τ), hc, hc, hc, hcross, map_mul (action C σ),
      map_mul (action C σ), map_inv, map_mul (action C)]
    change v * (m σ * action C σ (m τ)) * (action C σ (action C τ v))⁻¹ = _
    group
  let y := wideMap (π ≫ d) v * x
  have hy (σ : Gal F) : diagonal G (GaloisH1.onPoints (π ≫ d) (c σ)) =
      y * (action G σ y)⁻¹ := by
    rw [← InnerAbCore.wideMap_diagonal, hc, map_mul, map_mul, map_inv, hx, wideMap_action]
    unfold y
    rw [map_mul]
    group
  obtain ⟨a, ha⟩ := geometric_projection h c hl hmc y hy
  have hfix (σ : Gal F) : action G σ ((diagonal G a)⁻¹ * y) = (diagonal G a)⁻¹ * y := by
    have he := hy σ
    rw [ha, map_mul, map_inv, ← action_diagonal'] at he
    rw [map_mul, map_inv]
    apply mul_left_cancel (a := diagonal G a)
    rw [← mul_assoc, he]
    group
  obtain ⟨g, hg⟩ := exists_extend_of_fixed _ hfix
  exact ⟨v, a, g, by rw [hg, mul_inv_cancel_left], hv⟩

end Langlands.Stabilization.TwistedElliptic.InnerImage
