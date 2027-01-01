import Langlands.Stabilization.TwistedElliptic.CocenterShaLift
import Langlands.Stabilization.TwistedElliptic.ShaOneHasseEmbeddingProof
import Langlands.Stabilization.TwistedElliptic.SimplyConnectedDerivedHasseFinite
import Langlands.GroupScheme.Torus.MaximalAmbient

/-! # Equality of localization kernel orders for the cocenter -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic.CocenterIntegration

open GroupScheme Adelic InnerAbCore Global AdelicGroupPoints

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {F : Type u} [Field F] [NumberField F]
  {D B H : GroupScheme (Spec (CommRingCat.of F))} {i : D ⟶ B} {p : B ⟶ H}

local notation "U" => GaloisCocycle.cover F (AlgebraicClosure F)

private theorem adjoint_trivial (hB : IsAdjoint B) (ξ : Cocycle B U)
    (hξ : ξ.LocallyTrivial) : ξ.IsTrivial := by
  let := hB.isSemisimple.isConnectedReductive.isAffineHom
  let := hB.isSemisimple.isConnectedReductive.smooth
  obtain ⟨R⟩ := Cocycle.exists_finiteGaloisRepresentative ξ hξ
  let z : Cocycle B (GaloisCocycle.cover F R.field) := Cocycle.coboundary 1
  have hz : z.IsTrivial := ⟨1, fun _ _ => rfl⟩
  have h : z.Cohomologous R.cocycle := numberFieldHassePrinciple F B (Or.inr (Or.inl hB))
    R.field z R.cocycle (fun v => (hz.baseChange _ _ _).cohomologous (R.locallyTrivial v))
  exact Cocycle.IsTrivial.of_cohomologous R.cohomologous.symm
    ((Cocycle.IsTrivial.of_cohomologous h hz).refine R.refinement)

private theorem central_adjustment (hB : IsConnectedReductive B) (z : GaloisZ1 B) (x : WidePoints B)
    (hx : ∀ σ : Gal F, diagonal B (z.val.val σ) = x * (action B σ x)⁻¹) :
    ∃ t : Geom B, ∀ σ : Gal F, IsCentralPoint (t⁻¹ * z.val.val σ * σ • t) := by
  have := hB.smooth
  have := hB.isAffineHom
  have : IsAffine B.X.left := isAffine_of_isAffineHom B.X.hom
  obtain ⟨ξ, hξ, hv⟩ := ShaOne.exists_locallyTrivial_cocycle z x hx
  obtain ⟨A, q, hq⟩ := adjointQuotientExistence F B hB
  obtain ⟨f, hf⟩ := adjoint_trivial hq.isAdjoint (ξ.map q) (hξ.map q)
  let : LocallyOfFinitePresentation q.hom.hom.left := hq.locallyOfFinitePresentation
  let : Surjective q.hom.hom.left := hq.surjective
  obtain ⟨g, hg⟩ := exists_rationalPoint_lift_of_mem_range (k := AlgebraicClosure F)
    q.hom.hom.left f.left (q.hom.hom.left.surjective _)
  let t : U ⟶ B.X := Over.homMk g (by
    rw [← Over.w q.hom.hom, ← Category.assoc, hg, Over.w])
  have ht : t ≫ q.hom.hom = f := Over.OverMorphism.ext hg
  refine ⟨t, fun σ => ?_⟩
  have he : GaloisCocycle.value ξ σ = z.val.val σ := congrArg (fun c => c.val σ) hv
  rw [← he]
  change IsCentralPoint (t⁻¹ * GaloisCocycle.value ξ σ * GaloisPoint.conjugate F (AlgebraicClosure F) B σ t)
  rw [← GaloisCocycle.value_twist]
  apply (hq.mem_center_iff_comp_eq_one _ _).2
  have hab : ξ.toFun (𝟙 U) (GaloisCocycle.arrow F (AlgebraicClosure F) σ) ≫ q.hom.hom =
      (𝟙 U ≫ f) * (GaloisCocycle.arrow F (AlgebraicClosure F) σ ≫ f)⁻¹ := hf _ _
  simp only [GaloisCocycle.value, Cocycle.twist, MonObj.mul_comp, GrpObj.inv_comp,
    Category.assoc, ht, hab]
  group

private def boundary (x : WidePoints B) (σ : Gal F) := x * (action B σ x)⁻¹

private theorem boundary_change (x : WidePoints B) (a z : Geom B) (σ : Gal F)
    (hx : diagonal B z = boundary x σ) :
    diagonal B (a⁻¹ * z * σ • a) = boundary ((diagonal B a)⁻¹ * x) σ := by
  rw [map_mul, map_mul, map_inv, hx, ← action_diagonal']
  unfold boundary
  rw [map_mul, map_inv]
  group

private theorem fixed_factor (hi : IsDerivedSubgroup i) (hD : IsSimplyConnected D)
    (hp : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) p)
    (hB : IsConnectedReductive B) (hH : IsConnectedReductive H) (w : WidePoints B)
    (hw : ∀ σ : Gal F, boundary w σ ∈ (diagonal B).range)
    (hfix : ∀ σ : Gal F, action H σ (wideMap p w) = wideMap p w) :
    ∃ (a : Geom B) (g : AdelicGroupPoints F B), w = diagonal B a * extend B g := by
  have := hH.isAffineHom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  obtain ⟨y, hy⟩ := exists_extend_of_fixed _ hfix
  obtain ⟨g, hg⟩ := factor hi hD hp hB hH y
  obtain ⟨c, hc⟩ := (rational_iff hH _).mp hg
  obtain ⟨b, hb⟩ := geom_lift hp hB hH c
  have hk : wideMap p ((diagonal B b)⁻¹ * w * (extend B g)⁻¹) = 1 := by
    rw [map_mul, map_mul, map_inv, map_inv, InnerAbCore.wideMap_diagonal, hb, hc,
      map_mul, map_inv, hy, wideMap_extend]
    group
  obtain ⟨t, ht⟩ := (wide_kernel_iff hp _).mpr hk
  have hd (σ : Gal F) : t * (action D σ t)⁻¹ ∈ (diagonal D).range := by
    apply RationalGeometric.diagonal_of_map hi.1
    obtain ⟨z, hz⟩ := hw σ
    refine ⟨b⁻¹ * z * σ • b, ?_⟩
    rw [boundary_change w b z σ hz, map_mul, map_inv, wideMap_action, ht,
      map_mul (action B σ), map_inv, action_extend]
    unfold boundary
    group
  obtain ⟨a, d, rfl⟩ := simplyConnected_diagonal_mul_extend hD t hd
  rw [map_mul, InnerAbCore.wideMap_diagonal, wideMap_extend] at ht
  refine ⟨b * GaloisH1.onPoints i a, AdelicGroupPoints.map F D B i d * g, ?_⟩
  rw [map_mul, map_mul, mul_assoc (diagonal B b), ← mul_assoc (diagonal B (GaloisH1.onPoints i a)), ht]
  group

private theorem difference (x y : WidePoints B) (σ : Gal F)
    (hc : ∀ w, Commute (boundary x σ) w) :
    boundary (y * x⁻¹) σ = boundary y σ * (boundary x σ)⁻¹ := by
  calc
    _ = y * (action B σ x)⁻¹ * (boundary x σ)⁻¹ * action B σ x * (action B σ y)⁻¹ := by
      unfold boundary
      rw [map_mul, map_inv]
      group
    _ = _ := by
      rw [mul_assoc _ (boundary x σ)⁻¹, (hc _).inv_left.eq, ← mul_assoc,
        inv_mul_cancel_right, mul_assoc, (hc _).inv_left.eq, ← mul_assoc]
      rfl

private theorem compare (hi : IsDerivedSubgroup i) (hD : IsSimplyConnected D)
    (hp : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) p)
    (hB : IsConnectedReductive B) (hH : IsTorus H) (x y : WidePoints B)
    (z t : Gal F → Geom B) (hx : ∀ σ, diagonal B (z σ) = boundary x σ)
    (hy : ∀ σ, diagonal B (t σ) = boundary y σ) (hc : ∀ σ, IsCentralPoint (z σ))
    (he : ∀ σ, GaloisH1.onPoints p (t σ) = GaloisH1.onPoints p (z σ)) :
    ∃ a : Geom B, ∀ σ, t σ = a⁻¹ * z σ * σ • a := by
  have hd (σ : Gal F) : diagonal B (t σ * (z σ)⁻¹) = boundary (y * x⁻¹) σ := by
    rw [map_mul, map_inv, hy, hx, difference x y σ]
    rw [← hx]
    exact commute_of_mem_center (diagonal_central (hc σ))
  have hfix (σ : Gal F) : action H σ (wideMap p (y * x⁻¹)) = wideMap p (y * x⁻¹) := by
    have hh := congrArg (wideMap p) (hd σ)
    unfold boundary at hh
    rw [InnerAbCore.wideMap_diagonal, map_mul, map_inv, he, mul_inv_cancel, map_one,
      map_mul (wideMap p), map_inv, wideMap_action] at hh
    exact (mul_inv_eq_one.mp hh.symm).symm
  obtain ⟨a, g, ha⟩ := fixed_factor hi hD hp hB hH.isConnectedReductive_of_fieldSplitting
    _ (fun σ => ⟨_, hd σ⟩) hfix
  refine ⟨a⁻¹, fun σ => ?_⟩
  have hv := hd σ
  rw [ha] at hv
  unfold boundary at hv
  rw [map_mul (action B σ), action_extend, action_diagonal', map_mul, map_inv] at hv
  apply diagonal_inj hB
  have htg := mul_inv_eq_iff_eq_mul.mp hv
  rw [htg, inv_inv, smul_inv', map_mul, map_mul, map_inv,
    mul_assoc (diagonal B a) (diagonal B (z σ)),
    (commute_of_mem_center (diagonal_central (hc σ)) _).eq]
  group

theorem shaMap_injective (hi : IsDerivedSubgroup i) (hD : IsSimplyConnected D)
    (hp : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) p)
    (hB : IsConnectedReductive B) (hH : IsTorus H) :
    Function.Injective (CovolumeIso.shaMap p) := by
  intro c d h
  obtain ⟨z, x, hz, hx⟩ := c.property
  obtain ⟨t, y, ht, hy⟩ := d.property
  have hh : GaloisH1.map p c.val = GaloisH1.map p d.val := congrArg Subtype.val h
  rw [← hz, ← ht] at hh
  obtain ⟨f, hf⟩ := Quotient.exact hh
  obtain ⟨b, hb⟩ := geom_lift hp hB hH.isConnectedReductive_of_fieldSplitting f
  obtain ⟨r, hr⟩ := central_adjustment hB z x hx
  let s := b⁻¹ * r
  have he (σ : Gal F) : GaloisH1.onPoints p (s⁻¹ * t.val.val σ * σ • s) =
      GaloisH1.onPoints p (r⁻¹ * z.val.val σ * σ • r) := by
    have he' : GaloisH1.onPoints p (t.val.val σ) =
        f⁻¹ * GaloisH1.onPoints p (z.val.val σ) * σ • f := hf σ
    simp only [s, map_mul, map_inv, GaloisH1.onPoints_smul, hb, he', smul_mul', smul_inv']
    group
  obtain ⟨a, ha⟩ := compare hi hD hp hB hH _ _ _ _
    (fun σ => boundary_change x r _ σ (hx σ)) (fun σ => boundary_change y s _ σ (hy σ)) hr he
  apply Subtype.ext
  rw [← hz, ← ht]
  refine Quotient.sound ⟨r * a * s⁻¹, fun σ => ?_⟩
  change t.val.val σ = (r * a * s⁻¹)⁻¹ * z.val.val σ * σ • (r * a * s⁻¹)
  have hσ : s⁻¹ * t.val.val σ * σ • s = a⁻¹ * (r⁻¹ * z.val.val σ * σ • r) * σ • a := ha σ
  simp only [smul_mul', smul_inv']
  calc
    _ = s * (s⁻¹ * t.val.val σ * σ • s) * (σ • s)⁻¹ := by group
    _ = _ := by rw [hσ]; group

theorem card_sha (hi : IsDerivedSubgroup i) (hD : IsSimplyConnected D)
    (hp : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) p)
    (hB : IsConnectedReductive B) (hH : IsTorus H) :
    Nat.card (ShaOne B) = Nat.card (ShaOne H) :=
  Nat.card_congr (Equiv.ofBijective (CovolumeIso.shaMap p) ⟨shaMap_injective hi hD hp hB hH,
    shaMap_surjective hi hD hp hB hH.isConnectedReductive_of_fieldSplitting⟩)

end Langlands.Stabilization.TwistedElliptic.CocenterIntegration
