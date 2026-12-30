import Langlands.Stabilization.TwistedElliptic.SpecialOrbitalReduction
import Langlands.Stabilization.TwistedElliptic.RationalCosetEndpointProof
import Langlands.Stabilization.TwistedElliptic.FixedTorusGenerationProof
import Langlands.Stabilization.TwistedElliptic.GeomAdelicDescent

/-! # Logarithmic displacement between special endpoints -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Global.AdelicGroupPoints Adelic Enlargement

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L}
  {U : Over (Spec (CommRingCat.of F))} {δ ε : AdelicGroupPoints F G}

namespace CosetChart

/-- The geometric chart is injective even after a further change of test scheme. -/
theorem chart_injective (D : TwistedInnerForm θ L) (v : U ⟶ geomAdelicSpec F) :
    Function.Injective (chart D v) := by
  intro a b h
  obtain ⟨T, u, e, he⟩ := rebase v
  apply (cancel_epi e.hom).mp
  have h' := congrArg (fun t => e.hom ≫ t) h
  rw [← chart_pull, ← chart_pull, he, chart_forget, chart_forget] at h'
  unfold psi at h'
  exact (baseChangePointsEquiv _ G T).symm.injective
    ((cancel_mono D.groupIso.hom.hom.hom).mp ((baseChangePointsEquiv _ L.group T).injective h'))

/-- Recover twisted conjugacy in the original group from one in the chart. -/
theorem of_chart_conj (D : TwistedInnerForm θ L) (v : U ⟶ geomAdelicSpec F) (y : U ⟶ G.X)
    (he : v ≫ D.phiAdelic δ = (chart D v y)⁻¹ * (v ≫ D.phiAdelic ε) *
      (chart D v y ≫ L.twist.hom.hom.hom)) :
    (v ≫ AdelicPair.scalarExtension F) ≫ δ =
      y⁻¹ * ((v ≫ AdelicPair.scalarExtension F) ≫ ε) * (y ≫ θ.hom.hom.hom) := by
  rw [Category.assoc, Category.assoc]
  change v ≫ extend G δ = y⁻¹ * (v ≫ extend G ε) * (y ≫ θ.hom.hom.hom)
  apply chart_injective D v
  rw [chart_mul, chart_mul, chart_inv, chart_wide, chart_wide, chart_twist]
  rw [D.phiAdelic_eq, D.phiAdelic_eq, MonObj.comp_mul, MonObj.comp_mul] at he
  calc
    _ = (v ≫ D.psiAdelic (extend G δ)) * (v ≫ diagonal L.group D.origin) *
        (v ≫ diagonal L.group D.origin)⁻¹ := (mul_inv_cancel_right _ _).symm
    _ = _ := by rw [he]; group

end CosetChart

namespace Enlargement

private theorem rel_conj {A : Type*} [Group A] (x b d e t u : A)
    (h : x * d * t⁻¹ = b * e * u⁻¹) : d = (b⁻¹ * x)⁻¹ * e * (u⁻¹ * t) := by
  calc
    d = x⁻¹ * (x * d * t⁻¹) * t := by group
    _ = _ := by rw [h]; group

private theorem drop_central {A : Type*} [Group A] (z y d e t : A)
    (h : d = (z * y)⁻¹ * e * (z * t)) (hz : Commute z e) : d = y⁻¹ * e * t := by
  rw [h, mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc e, ← hz.eq, mul_assoc z,
    inv_mul_cancel_left, mul_assoc]

/-- Two transporters to the same special point give twisted conjugate endpoints
on a cover of the geometric adeles, with no rationality condition on the point. -/
theorem IsTransporter.local_conj {x b : WidePoints P.H}
    (hx : P.IsTransporter D δ x) (hb : P.IsTransporter D ε b) :
    ∃ (V : Over (Spec (CommRingCat.of F))) (v : V ⟶ geomAdelicSpec F) (y : V ⟶ G.X),
      Flat v.left ∧ Surjective v.left ∧ LocallyOfFinitePresentation v.left ∧
      (v ≫ AdelicPair.scalarExtension F) ≫ δ =
        y⁻¹ * ((v ≫ AdelicPair.scalarExtension F) ≫ ε) * (y ≫ θ.hom.hom.hom) := by
  obtain ⟨V, v, z, g, hf, hs, hp, he⟩ := P.local_factors (b⁻¹ * x)
  obtain ⟨y, rfl⟩ := CosetChart.chart_surjective D v g
  refine ⟨V, v, y, hf, hs, hp, CosetChart.of_chart_conj D v y ?_⟩
  have hr := rel_conj _ _ _ _ _ _ (hx.1.trans hb.1.symm)
  rw [← map_inv, ← map_mul] at hr
  have hv := congrArg (fun a => v ≫ a) hr
  change v ≫ D.phiAdelic δ ≫ P.j.hom.hom = v ≫ ((b⁻¹ * x)⁻¹ *
    (D.phiAdelic ε ≫ P.j.hom.hom) * ((b⁻¹ * x) ≫ P.twist.hom.hom.hom)) at hv
  rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc v (b⁻¹ * x), he,
    MonObj.mul_comp, Category.assoc z, ← Grp.comp_hom_hom, P.onCenter,
    Category.assoc (CosetChart.chart D v y), ← Grp.comp_hom_hom, P.onGroup,
    Grp.comp_hom_hom] at hv
  have hz : z ≫ P.z.hom.hom ∈ (center P.H).carrier V := P.central _ ⟨z, rfl⟩
  have : Mono P.j.hom.hom := P.closedJ.mono_overHom
  apply (cancel_mono P.j.hom.hom).mp
  rw [Category.assoc, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp,
    Category.assoc v, Category.assoc (CosetChart.chart D v y)]
  exact drop_central _ _ _ _ _ hv (commute_of_mem_center hz _)

/-- A twist-invariant rational character cannot distinguish the two endpoints. -/
theorem IsTransporter.fixed_character {x b : WidePoints P.H}
    (hx : P.IsTransporter D δ x) (hb : P.IsTransporter D ε b)
    (χ : rationalCharacters G) (hχ : characterRestrict θ.hom χ = χ) :
    δ ≫ χ.toMul.hom.hom = ε ≫ χ.toMul.hom.hom := by
  obtain ⟨V, v, y, hf, hs, hp, he⟩ := hx.local_conj hb
  have : EffectiveEpi (AdelicPair.scalarExtension F).left := scalarExtension_effectiveEpi F
  apply AdelicCoset.cancel_left_epi (AdelicPair.scalarExtension F)
  apply AdelicCoset.cancel_left_epi v
  have h : θ.hom.hom.hom ≫ χ.toMul.hom.hom = χ.toMul.hom.hom :=
    congrArg (fun ψ : rationalCharacters G => ψ.toMul.hom.hom) hχ
  rw [← Category.assoc v, ← Category.assoc v, ← Category.assoc _ δ, ← Category.assoc _ ε,
    he, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc y, h]
  exact inv_mul_cancel_comm _ _

/-- The difference between the logarithms factors through the difference on characters. -/
theorem IsTransporter.log_displacement {x b : WidePoints P.H}
    (hx : P.IsTransporter D δ x) (hb : P.IsTransporter D ε b) :
    ∃ l, characterLog F G δ - characterLog F G ε = splitDifference θ l := by
  let d := characterRestrict θ.hom - AddMonoidHom.id (rationalCharacters G)
  let f := characterLog F G δ - characterLog F G ε
  have hk : d.ker ≤ f.ker := by
    intro χ hχ
    change characterRestrict θ.hom χ - χ = 0 at hχ
    have he := hx.fixed_character hb χ (sub_eq_zero.mp hχ)
    change characterLog F G δ χ - characterLog F G ε χ = 0
    apply sub_eq_zero.mpr
    let T := (Gm (Spec (CommRingCat.of F))).toGrp
    have hm : AdelicGroupPoints.map F G T χ.toMul δ = AdelicGroupPoints.map F G T χ.toMul ε := he
    have hl := congrArg (characterLog F T) hm
    rw [characterLog_map, characterLog_map] at hl
    have hh := DFunLike.congr_fun hl (Additive.ofMul (𝟙 T))
    change characterLog F G δ (Additive.ofMul (χ.toMul ≫ 𝟙 T)) =
      characterLog F G ε (Additive.ofMul (χ.toMul ≫ 𝟙 T)) at hh
    rwa [Category.comp_id] at hh
  obtain ⟨l, hl⟩ := FixedTorusGeneration.extend d f hk
  refine ⟨l, AddMonoidHom.ext fun χ => ?_⟩
  have h : l (characterRestrict θ.hom χ - χ) = f χ := hl χ
  rw [map_sub] at h
  exact h.symm

end Enlargement

/-- One offset works across all enlargement orbits. -/
theorem specialEndpointLog : SpecialEndpointLogStatement.{u} := by
  intro F _ _ G hG θ L D q M R P hq _ _ hD
  have ht (a : P.Space D) : ∃ x, P.IsTransporter D (P.endpoint D a) x :=
    ((P.locallyEverywhere_iff D hD hq _).mpr ⟨a, rfl⟩).2
  rcases isEmpty_or_nonempty (P.Space D) with h | h
  · exact ⟨0, fun b => isEmptyElim b⟩
  obtain ⟨a⟩ := h
  obtain ⟨x, hx⟩ := ht a
  refine ⟨characterLog F G (P.endpoint D a), fun b => ?_⟩
  obtain ⟨y, hy⟩ := ht b
  exact hy.log_displacement hx

end Langlands.Stabilization.TwistedElliptic
