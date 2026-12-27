import Langlands.Stabilization.TwistedElliptic.CriterionResidual
import Langlands.Stabilization.TwistedElliptic.CriterionProduct
import Langlands.Stabilization.TwistedElliptic.InnerFormCochain

/-! # Reduction of the stable discrepancy to the simply connected cover -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic.Enlargement.Factorization

open GroupScheme Global Adelic

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {L : QuasiSplitChart F} {q : Geom L.group} {M : StableModel L q}
  {R : TorusResolution M.i} {P : Enlargement M R} {D : TwistedInnerForm θ L}
  {x : WidePoints P.H} (A : P.Factorization D x)

/-- Data of the normalized comparison with a lift of the geometric
degree-zero difference and its compensating stable torus point. -/
structure CoverReduction (z : R.AmbientH0) where
  Z : R.ambient.cycles
  d₀ : Gal F × Gal F → Geom R.Ssc.toGrp
  w₀ : Gal F → Geom R.Tsc.toGrp
  t₀ : Geom R.T.toGrp
  a : WidePoints P.S.toGrp
  class_eq : R.ambient.classOf Z = z
  d_cont : IsLocallyConstant d₀
  w_cont : IsLocallyConstant w₀
  stable : A.StableEquation (fun p => diagonal R.Ssc.toGrp (d₀ p))
  ambient : A.AmbientEquation (fun σ => (show WidePoints R.Tsc.toGrp from Z.val.2.1 σ) *
    diagonal R.Tsc.toGrp (w₀ σ))
  torus : A.t = wideMap P.s a * wideMap P.incl
    ((show WidePoints R.T.toGrp from Z.val.2.2) * diagonal R.T.toGrp t₀)

/-- The stable torus correction requires no further assumption on a
factorization with diagonal defects. -/
theorem hasDiagonalDefects_iff_coverReduction (z : R.AmbientH0) :
    A.HasDiagonalDefects z ↔ Nonempty (A.CoverReduction z) := by
  constructor
  · rintro ⟨Z, d, w, v, hz, hd, hw, hs, he, hv⟩
    obtain ⟨a, t₀, -, ht⟩ := P.exists_torus_correction hv
    exact ⟨⟨Z, d, w, t₀, a, hz, hd, hw, hs, he, ht⟩⟩
  · rintro ⟨C⟩
    refine ⟨C.Z, C.d₀, C.w₀, GaloisH1.onPoints R.v C.t₀, C.class_eq, C.d_cont, C.w_cont,
      C.stable, C.ambient, ?_⟩
    have ha : wideMap P.v (wideMap P.s C.a) = 1 := by
      apply (mem_range_kernelι_iff P.v _).mp
      rw [P.quotient.2.2.2]
      exact ⟨C.a, rfl⟩
    rw [C.torus, map_mul, ha, one_mul, ← wideMap_comp P.incl, P.v_spec, map_mul,
      wideMap_diagonal]
    rfl

namespace CoverReduction

variable {A} {z : R.AmbientH0} (C : A.CoverReduction z)

/-- The geometric part of the stable cochain. -/
def c (σ : Gal F) : Geom L.group :=
  (A.b σ)⁻¹ * (GaloisH1.onPoints R.t
    (GaloisH1.onPoints R.r (C.w₀ σ) * C.t₀ * (σ • C.t₀)⁻¹) * A.z σ)

theorem c_cont : IsLocallyConstant C.c := by
  have : IsAffine R.T.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ R.maxT.1
  have : Smooth R.T.toGrp.X.hom := R.maxT.1.smooth
  have hc := InnerFormCochain.isLocallyConstant_smul C.t₀
  exact A.b_cont.inv.mul ((((C.w_cont.comp (fun t => GaloisH1.onPoints R.r t * C.t₀)).mul
    hc.inv).comp (GaloisH1.onPoints R.t)).mul A.z_cont)

private theorem stable_cancel {H : Type*} [Group H] {a s a' b z t : H}
    (hb : Commute b a) (hz : Commute z a') (he : b * s * z⁻¹ = a * t * a'⁻¹) :
    a⁻¹ * s * a' = b⁻¹ * (t * z) := by
  have hs : s = b⁻¹ * (a * t * a'⁻¹ * z) :=
    eq_inv_mul_iff_mul_eq.mpr (mul_inv_eq_iff_eq_mul.mp he)
  rw [hs, mul_assoc _ a'⁻¹ z, hz.symm.inv_left.eq, ← mul_assoc,
    hb.inv_left.inv_right.symm.eq]
  group

theorem stable_eq (σ : Gal F) :
    (wideMap P.stableTorus C.a)⁻¹ * wideMap P.stableTorus (A.s σ) *
        action P.H σ (wideMap P.stableTorus C.a) = P.constantPoint (C.c σ) := by
  have he := A.residual_of_correction (Z := C.Z) C.ambient C.torus σ
  have hb : Commute (P.constantPoint (A.b σ)) (wideMap P.stableTorus C.a) := by
    obtain ⟨v, hv⟩ := P.stableTorus_mem C.a
    rw [← hv]
    exact P.commute_stable_point (A.centerJ σ) _
  have hz := P.commute_constantPoint (A.central σ) (action P.H σ (wideMap P.stableTorus C.a))
  rw [c, map_mul, map_inv, map_mul]
  exact stable_cancel hb hz he

theorem c_mem (σ : Gal F) : C.c σ ∈ L.I q := by
  obtain ⟨u, hu⟩ := P.stableTorus_mem C.a
  obtain ⟨v, hv⟩ := P.stableTorus_mem (A.s σ)
  apply P.mem_I_of_widePoint (y := u⁻¹ * v * action P.I σ u)
  rw [← C.stable_eq, map_mul, map_mul, map_inv, ← action_wideMap, hu, hv]

/-- The corrected representative of the stable coset. -/
def corrected : WidePoints P.H := (wideMap P.stableTorus C.a)⁻¹ * x

theorem mem_range : C.corrected ∈ (wideMap P.j).range :=
  A.corrected_mem_range C.torus

theorem isTransporter {δ : Lie.AffinePoints G 𝔸[F]} (hx : P.IsTransporter D δ x) :
    P.IsTransporter D δ C.corrected := by
  obtain ⟨v, hv⟩ := P.stableTorus_mem C.a
  rw [corrected, ← hv, ← map_inv]
  exact P.isTransporter_stable_mul D hx _

/-- The only factor outside the displayed geometric cochain is the
stable cover factor conjugated by the same torus point for every `σ`. -/
theorem discrepancy_eq (σ : Gal F) :
    P.discrepancy D C.corrected σ =
      (wideMap P.stableTorus C.a)⁻¹ * wideMap P.stableCover (A.k σ) *
        wideMap P.stableTorus C.a * P.constantPoint (A.b σ * C.c σ) := by
  have hb : Commute (P.constantPoint (A.b σ)) (wideMap P.stableTorus C.a) := by
    obtain ⟨v, hv⟩ := P.stableTorus_mem C.a
    rw [← hv]
    exact P.commute_stable_point (A.centerJ σ) _
  have he : P.discrepancy D C.corrected σ =
      (wideMap P.stableTorus C.a)⁻¹ * P.discrepancy D x σ *
        action P.H σ (wideMap P.stableTorus C.a) := by
    rw [corrected, discrepancy, discrepancy, map_mul (action P.H σ), map_inv]
    group
  rw [he, A.discrepancy_eq, (P.commute_stableCover (A.centerJ σ) _).eq, map_mul,
    ← C.stable_eq, ← mul_assoc _ (P.constantPoint (A.b σ)), mul_assoc _ (wideMap P.stableTorus C.a)
      (P.constantPoint (A.b σ)), hb.symm.eq]
  group

theorem corrected_iff :
    P.HasGeometricTranslate D x ↔ P.HasGeometricTranslate D C.corrected := by
  obtain ⟨u, hu⟩ := P.stableTorus_mem C.a
  rw [corrected, ← hu]
  constructor
  · rintro ⟨v, y, hv, hd⟩
    refine ⟨v * u, y, ?_⟩
    rw [map_mul, mul_assoc, mul_inv_cancel_left]
    exact ⟨hv, hd⟩
  · rintro ⟨v, y, hv, hd⟩
    refine ⟨v * u⁻¹, y, ?_⟩
    rw [map_mul, map_inv, mul_assoc]
    exact ⟨hv, hd⟩

private theorem translate_original {h : WidePoints P.H} (hh : h ∈ (wideMap P.j).range) :
    P.HasGeometricTranslate D h ↔
      ∃ (v : WidePoints M.I) (y : Geom L.group),
        ∀ σ, wideMap P.j (wideMap M.i v) * P.discrepancy D h σ *
          (action P.H σ (wideMap P.j (wideMap M.i v)))⁻¹ =
          P.constantPoint (D.translatedCochain y σ) := by
  have he (u : WidePoints P.H) (σ : Gal F) :
      u * P.discrepancy D h σ * (action P.H σ u)⁻¹ = P.discrepancy D (u * h) σ := by
    rw [discrepancy, discrepancy, map_mul (action P.H σ)]
    group
  constructor
  · rintro ⟨u, y, hu, hd⟩
    obtain ⟨g, hg⟩ : wideMap P.i u ∈ (wideMap P.j).range :=
      (Subgroup.mul_mem_cancel_right _ hh).mp hu
    have hm : g ∈ ((SubgroupFunctor.range P.i).comap P.j).carrier _ := ⟨u, hg.symm⟩
    rw [P.restrict] at hm
    obtain ⟨v, hv⟩ := SubgroupFunctor.mem_range.mp hm
    refine ⟨v, y, fun σ => ?_⟩
    rw [he, show wideMap M.i v = g from hv, hg, hd]
  · rintro ⟨v, y, hd⟩
    have hm : wideMap M.i v ∈ (SubgroupFunctor.range M.i).carrier _ := ⟨v, rfl⟩
    rw [← P.restrict, SubgroupFunctor.mem_comap] at hm
    obtain ⟨u, hu⟩ := SubgroupFunctor.mem_range.mp hm
    have heq : wideMap P.i u = wideMap P.j (wideMap M.i v) := hu
    refine ⟨u, y, ?_, fun σ => ?_⟩
    · rw [heq]
      exact (wideMap P.j).range.mul_mem ⟨_, rfl⟩ hh
    · rw [heq, ← he]
      exact hd σ

/-- After the torus correction, the remaining adjustment in the same
stable coset may be sought in the original stable group. -/
theorem hasGeometricTranslate_iff :
    P.HasGeometricTranslate D x ↔
      ∃ (v : WidePoints M.I) (y : Geom L.group),
        ∀ σ, wideMap P.j (wideMap M.i v) *
          ((wideMap P.stableTorus C.a)⁻¹ * wideMap P.stableCover (A.k σ) *
            wideMap P.stableTorus C.a * P.constantPoint (A.b σ * C.c σ)) *
          (action P.H σ (wideMap P.j (wideMap M.i v)))⁻¹ =
          P.constantPoint (D.translatedCochain y σ) := by
  rw [C.corrected_iff, translate_original C.mem_range]
  simp only [C.discrepancy_eq]

end CoverReduction

end Langlands.Stabilization.TwistedElliptic.Enlargement.Factorization
