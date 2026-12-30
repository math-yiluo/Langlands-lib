import Langlands.Stabilization.TwistedElliptic.RationalCosetEndpointProof
import Langlands.Stabilization.TwistedElliptic.CriterionRational
import Langlands.Stabilization.TwistedElliptic.EndoscopicMeasureProof
import Langlands.Stabilization.TwistedElliptic.FixedRestriction
import Langlands.Stabilization.TwistedElliptic.KappaOrbitGeometryProof
import Langlands.Stabilization.TwistedElliptic.SpecialEndpointLogProof

/-! # A compact set of adelic representatives for special prenorms -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic.SpecialSupport

open GroupScheme Global Adelic AdelicGroupPoints CosetChart Enlargement

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option maxRecDepth 1024

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {D : TwistedInnerForm θ L} {q : Geom L.group} {M : StableModel L q}
  {R : TorusResolution M.i} {P : Enlargement M R} {δ : AdelicGroupPoints F G}

private theorem cancel_central {H : Type*} [Group H] {z g t p r : H}
    (hc : Commute z r) (he : z * g * p * (z * t)⁻¹ = r) : p = g⁻¹ * r * t := by
  calc p = g⁻¹ * z⁻¹ * (z * g * p * (z * t)⁻¹) * z * t := by group
       _ = g⁻¹ * r * t := by rw [he, mul_assoc _ r, ← hc.eq]; group

/-- The transporter gives twisted conjugacy after an fppf pullback of the
geometric adelic test. The enlargement's central factor cancels. -/
theorem local_conj (h : P.LocallyEverywhere D δ) :
    ∃ (U : Over (Spec (CommRingCat.of F))) (v : U ⟶ geomAdelicSpec F)
      (g : U ⟶ L.group.X), Flat v.left ∧ Surjective v.left ∧
      LocallyOfFinitePresentation v.left ∧
      v ≫ D.phiAdelic δ = g⁻¹ * (v ≫ diagonal L.group q) * (g ≫ L.twist.hom.hom.hom) := by
  obtain ⟨_, x, hx⟩ := h
  obtain ⟨U, v, z, g, hf, hs, hp, he⟩ := P.local_factors x
  refine ⟨U, v, g, hf, hs, hp, ?_⟩
  have := P.closedJ.mono_overHom
  apply (cancel_mono P.j.hom.hom).mp
  rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp]
  have hz : z ≫ P.z.hom.hom ∈ (center P.H).carrier U := P.central _ ⟨z, rfl⟩
  apply cancel_central (commute_of_mem_center hz _)
  have hb := congrArg (fun t : WidePoints P.H => v ≫ t) hx.1
  change v ≫ (x * (D.phiAdelic δ ≫ P.j.hom.hom) * (x ≫ P.twist.hom.hom.hom)⁻¹) =
    v ≫ diagonal L.group q ≫ P.j.hom.hom at hb
  rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc v x,
    ← Category.assoc v (D.phiAdelic δ), ← Category.assoc v (diagonal L.group q), he,
    MonObj.mul_comp, Category.assoc z, ← Grp.comp_hom_hom, P.onCenter,
    Category.assoc g P.j.hom.hom, ← Grp.comp_hom_hom, P.onGroup, Grp.comp_hom_hom,
    ← Category.assoc g] at hb
  exact hb

/-- Pull the constant point back to the original geometric chart. -/
theorem local_original (h : P.LocallyEverywhere D δ) :
    ∃ (p : Geom G) (U : Over (Spec (CommRingCat.of F))) (v : U ⟶ geomAdelicSpec F)
      (y : U ⟶ G.X), Epi v.left ∧
      v ≫ extend G δ = y⁻¹ * (v ≫ diagonal G p) * (y ≫ θ.hom.hom.hom) := by
  obtain ⟨U, v, g, hf, hs, hp, he⟩ := local_conj h
  obtain ⟨y, hy⟩ := chart_surjective D v g
  refine ⟨(geomIso D.groupIso).symm (q * D.origin⁻¹), U, v, y, inferInstance, ?_⟩
  apply CosetChart.chart_injective D v
  rw [chart_mul, chart_mul, chart_inv, chart_twist, hy, chart_wide, chart_wide,
    D.psiAdelic_diagonal, MulEquiv.apply_symm_apply, map_mul, map_inv, MonObj.comp_mul,
    GrpObj.comp_inv]
  rw [D.phiAdelic_eq, MonObj.comp_mul] at he
  rw [show v ≫ D.psiAdelic (extend G δ) = _ from eq_mul_inv_of_mul_eq he]
  group

private abbrev gm (F : Type u) [Field F] := (Gm (Spec (CommRingCat.of F))).toGrp

/-- A fixed rational character of a point with a special prenorm gives a
principal idele, so its logarithm vanishes by the product formula. -/
theorem fixed_log (h : P.LocallyEverywhere D δ) (χ : MarkedCharacters.Fixed θ) :
    characterLog F G δ χ.val = 0 := by
  obtain ⟨p, U, v, y, hv, he⟩ := local_original h
  let f := χ.val.toMul
  have hχ : θ.hom ≫ f = f := congrArg Additive.toMul
    (show characterRestrict θ.hom χ.val = χ.val from
      sub_eq_zero.mp (show twistOnCharacters θ χ.val - χ.val = 0 from χ.property))
  let a := AdelicGroupPoints.map F G (gm F) f δ
  let b : Geom (gm F) := p ≫ f.hom.hom
  have hab : extend (gm F) a = diagonal (gm F) b := by
    apply AdelicCoset.cancel_left_epi v
    change v ≫ _ ≫ δ ≫ f.hom.hom = v ≫ _ ≫ p ≫ f.hom.hom
    rw [← Category.assoc _ δ, ← Category.assoc _ p, ← Category.assoc v, ← Category.assoc v]
    change (v ≫ extend G δ) ≫ f.hom.hom = (v ≫ diagonal G p) ≫ f.hom.hom
    rw [he, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc y,
      ← Grp.comp_hom_hom, hχ, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]
  have : IsAffineHom (gm F).X.hom := isSplitTorus_gm.isAffineHom
  have : IsAffine (gm F).X.left := isAffine_of_isAffineHom (gm F).X.hom
  obtain ⟨z, hz⟩ := Elliptic.exists_affineMap_ofId_eq_of_includeRight (gm F)
    (NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers F) F) a b hab
  let idχ : rationalCharacters (gm F) := Additive.ofMul (𝟙 (gm F))
  have hlog : characterLog F (gm F) a = 0 := by
    rw [← show rational F (gm F) z = a from hz, characterLog_rational]
  have heval := congrArg (fun l : RealCharacterDual F (gm F) => l idχ) hlog
  dsimp only [a] at heval
  rw [characterLog_map] at heval
  change characterLog F G δ (Additive.ofMul (f ≫ 𝟙 (gm F))) = 0 at heval
  rw [Category.comp_id] at heval
  exact heval

/-- Undo the positive central translation by a continuous correction on the
whole adelic group. It depends only on the projected logarithm. -/
theorem compact_representatives (hG : IsConnectedReductive G) (hr : SplitRegular θ)
    (Ω : Set (AdelicGroupPoints F G)) (hΩ : IsCompact Ω) :
    ∃ C : Set (AdelicGroupPoints F G), IsCompact C ∧
      ∀ {r : Geom L.group} {N : StableModel L r} {S : TorusResolution N.i}
        (Y : Enlargement N S) (z : positiveTwistedCentre θ) (d : AdelicGroupPoints F G),
        z.val * d ∈ Ω → Y.LocallyEverywhere D d → d ∈ C := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Smooth G.X.hom := hG.smooth
  have := (finiteDimensional_and_bijective hG).1
  obtain ⟨s, hs, hrec⟩ := Kappa.exists_centreSection hG
  let Z := fun y => s (splitProjection θ hr (characterLog F G y))
  have hZ : Continuous Z := hs.comp ((splitProjection θ hr).continuous_of_finiteDimensional.comp
    (continuous_characterLog F G))
  refine ⟨(fun y => (Z y)⁻¹ * y) '' Ω, hΩ.image (hZ.inv.mul continuous_id), ?_⟩
  intro r N S Y z d hd h
  have hzero : splitProjection θ hr (characterLog F G d) = 0 := by
    apply SplitConorm.fixed_ext hr (splitProjection_mem θ hr _) (Submodule.zero_mem _)
    intro χ
    rw [splitProjection_eval]
    exact fixed_log h χ
  refine ⟨_, hd, ?_⟩
  dsimp only [Z]
  rw [characterLog_mul, map_add, hzero, add_zero,
    splitProjection_fixed θ hr (log_mem_fixedSpace θ z), hrec _ z.property.1, inv_mul_cancel_left]

end Langlands.Stabilization.TwistedElliptic.SpecialSupport
