import Langlands.Stabilization.TwistedElliptic.CocenterPoints
import Langlands.Stabilization.TwistedElliptic.CovolumeIso
import Langlands.Stabilization.TwistedElliptic.CriterionQuasiSplitDefect
import Langlands.Stabilization.TwistedElliptic.CriterionArchimedeanTorus
import Langlands.GroupScheme.Derived.CenterReduction

/-! # Surjectivity on localization kernels for the cocenter -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic.CocenterIntegration

open GroupScheme Adelic InnerAbCore Langlands.AlgebraicGeometry.PointTopology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {F : Type u} [Field F] [NumberField F]
  {D B H : GroupScheme (Spec (CommRingCat.of F))} {i : D ⟶ B} {p : B ⟶ H}

theorem diagonal_inj (hB : IsConnectedReductive B) : Function.Injective (diagonal B) := by
  have := hB.isAffineHom
  have : IsAffine B.X.left := isAffine_of_isAffineHom B.X.hom
  exact CocharacterDatum.affineMap_injective _ (Algebra.TensorProduct.includeLeft_injective
    (S := F) (NumberField.AdeleRing.algebraMap_injective (𝓞 F) F))

omit [NumberField F] in
private theorem central_lift (hi : IsDerivedSubgroup i)
    (hp : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) p)
    (hB : IsConnectedReductive B) (hH : IsConnectedReductive H) (z : Geom H) :
    ∃ b : Geom B, IsCentralPoint b ∧ GaloisH1.onPoints p b = z := by
  obtain ⟨g, rfl⟩ := geom_lift hp hB hH z
  obtain ⟨b, d, hb, hg⟩ := hB.exists_central_mul_derived hi (AlgebraicClosure F) g
  have hd : GaloisH1.onPoints p (GaloisH1.onPoints i d) = 1 :=
    (kernel_iff hp _).mp ⟨d, rfl⟩
  change g = b * GaloisH1.onPoints i d at hg
  exact ⟨b, hb, by rw [hg, map_mul, hd, mul_one]⟩

theorem diagonal_central {z : Geom B} (hz : IsCentralPoint z) :
    diagonal B z ∈ (center B).carrier (TransporterConcrete.base F) :=
  (center B).comp_mem (ringTestMap F
    (Algebra.TensorProduct.includeLeft : AlgebraicClosure F →ₐ[F] GeomAdeles F)) hz

private theorem central_defect {M : Type*} [Group M] (x y z a b c : M)
    (ha : ∀ t, Commute a t) (hb : ∀ t, Commute b t) (hc : ∀ t, Commute c t) :
    x * y⁻¹ * a⁻¹ * (y * z⁻¹ * b⁻¹) * (x * z⁻¹ * c⁻¹)⁻¹ = a⁻¹ * b⁻¹ * c := by
  rw [← (ha _).inv_left.eq, ← (hb _).inv_left.eq, ← (hc _).inv_left.eq,
    mul_assoc a⁻¹, ← mul_assoc (x * y⁻¹), ← (hb _).inv_left.eq]
  group

private theorem correct_lift (hi : IsClosedSubgroup i) (hD : IsSimplyConnected D)
    (hp : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) p)
    (hB : IsConnectedReductive B) (x : WidePoints B)
    (b : Gal F → Geom B) (hb : IsLocallyConstant b) (hc : ∀ σ, IsCentralPoint (b σ))
    (hx : ∀ σ, wideMap p (x * (action B σ x)⁻¹) = wideMap p (diagonal B (b σ))) :
    ∃ y : WidePoints B, wideMap p y = wideMap p x ∧
      ∀ σ, y * (action B σ y)⁻¹ ∈ (diagonal B).range := by
  have : Mono i.hom.hom := hi.mono_overHom
  have hl (σ : Gal F) : ∃ t : WidePoints D,
      wideMap i t = x * (action B σ x)⁻¹ * (diagonal B (b σ))⁻¹ := by
    apply (wide_kernel_iff hp _).mpr
    rw [map_mul, map_inv, hx, mul_inv_cancel]
  choose m hm using hl
  have hloc : IsLocallyConstant m := by
    refine IsLocallyConstant.desc m (wideMap i) ?_ (InnerAbCore.wideMap_injective i)
    have he : wideMap i ∘ m = fun σ => x * (action B σ x)⁻¹ * (diagonal B (b σ))⁻¹ := funext hm
    rw [he]
    exact ((IsLocallyConstant.const x).mul (orbit_lc hB x).inv).mul (hb.comp (diagonal B)).inv
  have hdef (σ τ : Gal F) :
      m σ * action D σ (m τ) * (m (σ * τ))⁻¹ ∈ (diagonal D).range ∧
      m σ * action D σ (m τ) * (m (σ * τ))⁻¹ ∈ (center D).carrier (TransporterConcrete.base F) := by
    have hc' : IsCentralPoint (σ • b τ) := (center B).comp_mem (ringTestMap F σ.toAlgHom) (hc τ)
    have he : wideMap i (m σ * action D σ (m τ) * (m (σ * τ))⁻¹) =
        (diagonal B (b σ))⁻¹ * (diagonal B (σ • b τ))⁻¹ * diagonal B (b (σ * τ)) := by
      rw [map_mul, map_mul, map_inv, wideMap_action, hm, hm, hm, map_mul (action B σ),
        map_mul (action B σ), map_inv, map_inv, action_diagonal', map_mul (action B)]
      exact central_defect x (action B σ x) (action B σ (action B τ x)) _ _ _
        (commute_of_mem_center (diagonal_central (hc σ)))
        (commute_of_mem_center (diagonal_central hc'))
        (commute_of_mem_center (diagonal_central (hc (σ * τ))))
    constructor
    · apply RationalGeometric.diagonal_of_map hi
      refine ⟨(b σ)⁻¹ * (σ • b τ)⁻¹ * b (σ * τ), ?_⟩
      rw [he, map_mul, map_mul, map_inv, map_inv]
    · apply center_comap_le_of_mono i (TransporterConcrete.base F)
      change wideMap i _ ∈ (center B).carrier (TransporterConcrete.base F)
      rw [he]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _
        (Subgroup.inv_mem _ (diagonal_central (hc σ))) (Subgroup.inv_mem _ (diagonal_central hc')))
        (diagonal_central (hc (σ * τ)))
  obtain ⟨v, hv⟩ := simplyConnectedDefect_of_realization
    (Adelic.realization_of_quasiSplitTorusChoice quasiSplitTorusChoice) D hD m hloc hdef
  refine ⟨wideMap i v * x, by rw [map_mul, wide_kernel hp, one_mul], fun σ => ?_⟩
  obtain ⟨c, hcv⟩ := hv σ
  have he := congrArg (wideMap i) hcv
  rw [InnerAbCore.wideMap_diagonal, map_mul, map_mul, map_inv, wideMap_action, hm] at he
  refine ⟨GaloisH1.onPoints i c * b σ, ?_⟩
  rw [map_mul, he, map_mul (action B σ), mul_assoc _ (action B σ (wideMap i v))⁻¹,
    ← (commute_of_mem_center (diagonal_central (hc σ)) _).eq]
  group

theorem shaMap_surjective (hi : IsDerivedSubgroup i) (hD : IsSimplyConnected D)
    (hp : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) p)
    (hB : IsConnectedReductive B) (hH : IsConnectedReductive H) :
    Function.Surjective (CovolumeIso.shaMap p) := by
  intro k
  obtain ⟨z, y, hz, hy⟩ := k.property
  obtain ⟨x, hx⟩ := wide_lift hi.1 hp hD.isSemisimple.isConnectedReductive hB hH y
  choose s hc hs using central_lift hi hp hB hH
  obtain ⟨w, hw, hdiag⟩ := correct_lift hi.1 hD hp hB x (s ∘ z.val.val) (z.property.comp s)
    (fun σ => hc _) (by
      intro σ
      rw [Function.comp_apply, InnerAbCore.wideMap_diagonal, hs, hy, map_mul, map_inv,
        wideMap_action, hx])
  choose c hcw using fun σ => MonoidHom.mem_range.mp (hdiag σ)
  have hl : IsLocallyConstant c := by
    refine IsLocallyConstant.desc c (diagonal B) ?_ (diagonal_inj hB)
    have he : diagonal B ∘ c = fun σ => w * (action B σ w)⁻¹ := funext hcw
    rw [he]
    exact (IsLocallyConstant.const w).mul (orbit_lc hB w).inv
  let t : GaloisZ1 B := ⟨⟨c, Elliptic.map_mul_of_includeLeft_eq B w c (diagonal_inj hB) hcw⟩, hl⟩
  refine ⟨⟨Quotient.mk _ t, t, w, rfl, hcw⟩, Subtype.ext ?_⟩
  change (Quotient.mk _ (GaloisH1.push p t) : GaloisH1 H) = k.val
  rw [← hz]
  apply congrArg (Quotient.mk _)
  refine Subtype.ext (Subtype.ext (funext fun σ => ?_))
  change GaloisH1.onPoints p (c σ) = z.val.val σ
  apply diagonal_inj hH
  rw [← InnerAbCore.wideMap_diagonal, hcw, map_mul, map_inv, wideMap_action, hw, hx, hy]

end Langlands.Stabilization.TwistedElliptic.CocenterIntegration
