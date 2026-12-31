import Langlands.Stabilization.TwistedElliptic.CentralExactness
import Langlands.Stabilization.TwistedElliptic.StableIndexProof
import Langlands.Stabilization.TwistedElliptic.AdelicChartDescentProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicMeasureProof

/-! # Geometric lifts and the connecting map of a central extension -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.TwistedElliptic.CentralSequence

open GroupScheme Global AdelicGroupPoints Adelic GaloisH1 InnerAbCore

variable {F : Type u} [Field F] [NumberField F]
  {B H : GroupScheme (Spec (CommRingCat.of F))}
  {K : CommGroupScheme (Spec (CommRingCat.of F))} {k : K.toGrp ⟶ B} {π : B ⟶ H}
  (h : CentralSequence k π)

local notation "geo" => GaloisPoint.extend F (AlgebraicClosure F)
local notation "p" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.map F B H π)

namespace Boundary

theorem extend_principal (r : RationalGroupPoints F H) :
    extend H (rational F H r) = diagonal H (geo H r) := by
  change Lie.affineMap H _ (Lie.affineMap H _ r) = Lie.affineMap H _ (Lie.affineMap H _ r)
  rw [← Lie.affineMap_comp, ← Lie.affineMap_comp]
  exact congrArg (fun f => Lie.affineMap H f r) (Subsingleton.elim _ _)

theorem wideMap_extend (f : B ⟶ H) (b : AdelicGroupPoints F B) :
    wideMap f (extend B b) = extend H (AdelicGroupPoints.map F B H f b) :=
  Category.assoc _ b f.hom.hom

omit [NumberField F] in
theorem onPoints_geo (f : B ⟶ H) (r : RationalGroupPoints F B) :
    onPoints f (geo B r) = geo H (B.affinePointsTarget f _ r) :=
  Category.assoc _ r f.hom.hom

include h

omit [NumberField F] in
theorem injective : Function.Injective (onPoints k) := by
  have := h.1.mono_overHom
  exact fun _ _ e => (cancel_mono k.hom.hom).mp e

omit [NumberField F] in
theorem surjective : Function.Surjective (onPoints π) := by
  have := h.2.2.2.1
  have := h.2.2.2.2.1
  intro y
  obtain ⟨x, hx⟩ := exists_lift_of_surjective (K := AlgebraicClosure F) π.hom.hom.left y.left
  let t : ((algSpec (CommRingCat.of F)).obj
      (Opposite.op (CommAlgCat.of F (AlgebraicClosure F)))).left ⟶ B.X.left := x
  have ht : t ≫ π.hom.hom.left = y.left := hx
  refine ⟨Over.homMk t ?_, Over.OverMorphism.ext ht⟩
  rw [← Over.w π.hom.hom, reassoc_of% ht]
  exact Over.w y

omit [NumberField F] in
theorem geom_zero (t : Geom K.toGrp) : onPoints π (onPoints k t) = 1 :=
  (h.point_kernel _).mpr ⟨t, rfl⟩

theorem wide_zero (t : WidePoints K.toGrp) : wideMap π (wideMap k t) = 1 :=
  (h.point_kernel _).mpr ⟨t, rfl⟩

omit [NumberField F] in
/-- The coboundary of a geometric lift is a locally constant cocycle in the kernel. -/
theorem cocycle [IsAffine B.X.left] [LocallyOfFiniteType B.X.hom]
    {x : Geom B} {r : RationalGroupPoints F H} (hx : onPoints π x = geo H r) :
    ∃ z : GaloisZ1 K.toGrp, ∀ σ : Gal F, onPoints k (z.val.val σ) = x * (σ • x)⁻¹ := by
  have hex (σ : Gal F) : ∃ t, onPoints k t = x * (σ • x)⁻¹ := by
    apply (h.point_kernel _).mp
    change onPoints π _ = 1
    have hf : σ • (geo H r) = geo H r := GaloisPoint.conjugate_extend _ _ _ σ _
    rw [map_mul, map_inv, onPoints_smul, hx, hf, mul_inv_cancel]
  choose z hz using hex
  refine ⟨⟨⟨z, ?_⟩, ?_⟩, hz⟩
  · intro σ τ
    apply injective h
    rw [map_mul, onPoints_smul, hz, hz, hz, mul_smul, smul_mul', smul_inv']
    group
  · have lc : IsLocallyConstant (fun σ : Gal F => σ • x) :=
      GaloisPoint.conjugate_isLocallyConstant F (AlgebraicClosure F) B x
    rw [IsLocallyConstant.iff_eventually_eq] at lc ⊢
    intro σ
    filter_upwards [lc σ] with τ hτ
    apply injective h
    rw [hz, hz, hτ]

omit h [NumberField F] in
theorem neutral_iff (z : GaloisZ1 K.toGrp) :
    GaloisH1.map k (Quotient.mk _ z) = neutral B ↔
      ∃ x : Geom B, ∀ σ : Gal F, onPoints k (z.val.val σ) = x * (σ • x)⁻¹ := by
  constructor
  · intro he
    obtain ⟨x, hx⟩ := Quotient.exact he
    refine ⟨x, fun σ => ?_⟩
    have heq : 1 = x⁻¹ * onPoints k (z.val.val σ) * σ • x := hx σ
    calc
      _ = x * (x⁻¹ * onPoints k (z.val.val σ) * σ • x) * (σ • x)⁻¹ := by group
      _ = _ := by rw [← heq, mul_one]
  · rintro ⟨x, hx⟩
    refine Quotient.sound ⟨x, fun σ => ?_⟩
    change 1 = x⁻¹ * onPoints k (z.val.val σ) * σ • x
    rw [hx]
    group

/-- Two lifts define the same cohomology class precisely up to a kernel point on the
left and a rational point of the middle group on the right. -/
theorem eq_iff [IsAffine B.X.left] {x y : Geom B} {z w : GaloisZ1 K.toGrp}
    (hx : ∀ σ : Gal F, onPoints k (z.val.val σ) = x * (σ • x)⁻¹)
    (hy : ∀ σ : Gal F, onPoints k (w.val.val σ) = y * (σ • y)⁻¹) :
    (Quotient.mk _ z : GaloisH1 K.toGrp) = Quotient.mk _ w ↔
      ∃ b : RationalGroupPoints F B, onPoints π (geo B b) = (onPoints π x)⁻¹ * onPoints π y := by
  constructor
  · intro he
    obtain ⟨a, ha⟩ := Quotient.exact he
    have hf (σ : Gal F) : σ • (x⁻¹ * onPoints k a * y) = x⁻¹ * onPoints k a * y := by
      have heq := congrArg (onPoints k) (ha σ)
      change onPoints k (w.val.val σ) = onPoints k (a⁻¹ * z.val.val σ * σ • a) at heq
      rw [map_mul, map_mul, map_inv, onPoints_smul, hx, hy] at heq
      rw [smul_mul', smul_mul', smul_inv']
      calc
        _ = x⁻¹ * onPoints k a * ((onPoints k a)⁻¹ * (x * (σ • x)⁻¹) * σ • onPoints k a) *
              σ • y := by group
        _ = _ := by rw [← heq]; group
    obtain ⟨b, hb⟩ := (GaloisPoint.mem_range_extend_iff_algebraic F (AlgebraicClosure F) B _).mpr hf
    exact ⟨b, by rw [hb, map_mul, map_mul, map_inv, geom_zero h, mul_one]⟩
  · rintro ⟨b, hb⟩
    have he : onPoints π (x * geo B b * y⁻¹) = 1 := by
      rw [map_mul, map_mul, map_inv, hb]; group
    obtain ⟨a, ha⟩ := (h.point_kernel _).mp he
    change onPoints k a = x * geo B b * y⁻¹ at ha
    refine Quotient.sound ⟨a, fun σ => ?_⟩
    change w.val.val σ = a⁻¹ * z.val.val σ * σ • a
    apply injective h
    have hf : σ • (geo B b) = geo B b := GaloisPoint.conjugate_extend _ _ _ σ _
    rw [map_mul, map_mul, map_inv, onPoints_smul, hx, hy, ha, smul_mul', smul_mul', smul_inv', hf]
    group

/-- A geometric lift projects to a rational point if its coboundary lies in the kernel. -/
theorem descend [IsAffine H.X.left] {x : Geom B} {z : GaloisZ1 K.toGrp}
    (hx : ∀ σ : Gal F, onPoints k (z.val.val σ) = x * (σ • x)⁻¹) :
    ∃ r : RationalGroupPoints F H, onPoints π x = geo H r := by
  have hf (σ : Gal F) : σ • onPoints π x = onPoints π x := by
    have he := geom_zero h (z.val.val σ)
    rw [hx, map_mul, map_inv, onPoints_smul, mul_inv_eq_one] at he
    exact he.symm
  obtain ⟨r, hr⟩ := (GaloisPoint.mem_range_extend_iff_algebraic F (AlgebraicClosure F) H _).mpr hf
  exact ⟨r, hr.symm⟩

/-- The exact lifting criterion for an individual cocycle representative. -/
theorem local_iff [IsAffine B.X.left] [IsAffineHom H.X.hom]
    {x : Geom B} {r : RationalGroupPoints F H} {z : GaloisZ1 K.toGrp}
    (hr : onPoints π x = geo H r)
    (hx : ∀ σ : Gal F, onPoints k (z.val.val σ) = x * (σ • x)⁻¹) :
    rational F H r ∈ (p).range ↔
    ∃ t : WidePoints K.toGrp, ∀ σ : Gal F,
      diagonal K.toGrp (z.val.val σ) = t * (action K.toGrp σ t)⁻¹ := by
  have hd : wideMap π (diagonal B x) = extend H (rational F H r) := by
    rw [InnerAbCore.wideMap_diagonal, hr, extend_principal]
  constructor
  · rintro ⟨b, hb⟩
    have he : wideMap π (diagonal B x * (extend B b)⁻¹) = 1 := by
      change AdelicGroupPoints.map F B H π b = rational F H r at hb
      rw [map_mul, map_inv, hd, wideMap_extend, hb, mul_inv_cancel]
    obtain ⟨t, ht⟩ := (h.point_kernel _).mp he
    change wideMap k t = diagonal B x * (extend B b)⁻¹ at ht
    have := h.1.mono_overHom
    refine ⟨t, fun σ => ?_⟩
    apply wideMap_injective k
    rw [InnerAbCore.wideMap_diagonal, map_mul, map_inv, wideMap_action, ht, hx, map_mul, map_inv,
      map_mul, map_inv, action_extend, action_diagonal']
    group
  · rintro ⟨t, ht⟩
    have hf (σ : Gal F) : action B σ ((wideMap k t)⁻¹ * diagonal B x) =
        (wideMap k t)⁻¹ * diagonal B x := by
      have he := congrArg (wideMap k) (ht σ)
      rw [InnerAbCore.wideMap_diagonal, hx, map_mul, map_inv, map_mul, map_inv, wideMap_action] at he
      rw [map_mul, map_inv, action_diagonal']
      calc
        _ = (wideMap k t)⁻¹ * (wideMap k t * (action B σ (wideMap k t))⁻¹) *
              diagonal B (σ • x) := by group
        _ = _ := by rw [← he]; group
    obtain ⟨b, hb⟩ := exists_extend_of_fixed _ hf
    refine ⟨b, extend_injective H ?_⟩
    change extend H (AdelicGroupPoints.map F B H π b) = _
    rw [← wideMap_extend, hb, map_mul, map_inv, wide_zero h, inv_one, one_mul, hd]

end Boundary
end Langlands.Stabilization.TwistedElliptic.CentralSequence
