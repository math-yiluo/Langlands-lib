import Langlands.Stabilization.TwistedElliptic.CriterionPrescribed
import Langlands.Stabilization.TwistedElliptic.CriterionInnerHasse
import Langlands.Stabilization.TwistedElliptic.SpecialBracketReductionProof

/-! # Reducing the product assertion to a correction on the stable cover -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic.Enlargement

open GroupScheme Global Adelic GaloisH1

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {L : QuasiSplitChart F} {q : Geom L.group} {M : StableModel L q}
  {R : TorusResolution M.i} {P : Enlargement M R} {D : TwistedInnerForm θ L}
  {x : WidePoints P.H}

namespace TranslateLaws

variable (E : P.TranslateLaws)

include E in
theorem reverse_conj {h : WidePoints P.H} {a b : WidePoints R.CG}
    (e : P.EnlConj h a b) : P.EnlConj h⁻¹ b a := by
  obtain ⟨c, hc⟩ := E.exists_conj h⁻¹ b
  have he := E.comp_conj _ _ _ _ _ e hc
  have h := E.conj_cover 1 a
  rw [map_one, one_mul, inv_one, mul_one] at h
  rw [inv_mul_cancel] at he
  exact E.unique_conj _ _ _ _ he h ▸ hc

include E in
theorem cancel_conj {h : WidePoints P.H} {a b c : WidePoints R.CG}
    (e : P.EnlConj h a c) (e' : P.EnlConj h b c) : a = b :=
  E.unique_conj _ _ _ _ (E.reverse_conj e) (E.reverse_conj e')

end TranslateLaws

namespace Factorization

variable (A : P.Factorization D x)

/-- A stable covering point corrects the stable cochain to a geometric
cochain in the ambient cover, in the torus coordinates of `A`. -/
def IsStableCorrection (v : WidePoints R.CI) : Prop :=
  ∀ σ : Gal F, ∃ (g : Geom R.CG) (a b : WidePoints R.CG),
    P.EnlConj (wideMap P.t A.t) (diagonal R.CG g) a ∧
    P.EnlConj (A.residual σ) (action R.CG σ (wideMap R.lift v)) b ∧
    wideMap R.lift (v * A.k σ) = a * b

private theorem conjugate_action (E : P.TranslateLaws) {σ : Gal F}
    {Y V b u : WidePoints R.CG} {w : Gal F → WidePoints R.Tsc.toGrp}
    (hw : A.AmbientEquation w)
    (hY : P.EnlConj (wideMap P.t A.t) Y (V * A.X))
    (hb : P.EnlConj (A.residual σ) (action R.CG σ V) b)
    (hu : P.EnlConj (A.residual σ) (action R.CG σ A.X) u) :
    P.EnlConj (wideMap P.t A.t) (action R.CG σ Y)
      ((wideMap R.tsc (w σ))⁻¹ * (b * u) * wideMap R.tsc (w σ)) := by
  have h₁ := E.galois_conj σ _ _ _ hY
  rw [map_mul] at h₁
  have h₂ := E.comp_conj _ _ _ _ _ h₁ (E.mul_conj _ _ _ _ _ hb hu)
  rw [residual_mul_action E A hw σ] at h₂
  have h₃ := E.comp_conj _ _ _ _ _ h₂ (E.conj_cover (wideMap R.tsc (w σ))⁻¹ _)
  rw [map_inv, inv_mul_cancel_left, inv_inv] at h₃
  exact h₃

/-- The correction equation gives diagonality before projecting off
    the simply connected ambient cover. -/
theorem diagonal_of_stableCorrection (E : P.TranslateLaws)
    {w₀ : Gal F → Geom R.Tsc.toGrp}
    (hw : A.AmbientEquation (fun σ => diagonal R.Tsc.toGrp (w₀ σ)))
    {v : WidePoints R.CI} (hv : A.IsStableCorrection v)
    {Y : WidePoints R.CG}
    (hY : P.EnlConj (wideMap P.t A.t) Y (wideMap R.lift v * A.X))
    (σ : Gal F) : A.coverDiscrepancy Y σ ∈ (diagonal R.CG).range := by
  obtain ⟨g, a, b, ha, hb, he⟩ := hv σ
  obtain ⟨y, u, hy, hu, hx⟩ := hw σ
  have hc := A.conjugate_action E hw hY hb hu
  have h₁ := E.mul_conj _ _ _ _ _ hY hy
  have h₂ := E.mul_conj _ _ _ _ _ (E.mul_conj _ _ _ _ _ ha
    (E.torus_conj A.t (diagonal R.Tsc.toGrp (w₀ σ)))) hc
  have h : wideMap R.lift v * A.X * y = a * wideMap R.tsc (diagonal R.Tsc.toGrp (w₀ σ)) *
      ((wideMap R.tsc (diagonal R.Tsc.toGrp (w₀ σ)))⁻¹ * (b * u) *
        wideMap R.tsc (diagonal R.Tsc.toGrp (w₀ σ))) := by
    rw [mul_assoc, hx, ← mul_assoc, ← mul_assoc, ← map_mul, he]
    group
  rw [h] at h₁
  have e := E.cancel_conj h₁ h₂
  refine ⟨g * onPoints R.tsc (w₀ σ), ?_⟩
  rw [map_mul, coverDiscrepancy, e, mul_inv_cancel_right, wideMap_diagonal]
  rfl

/-- A diagonal factor times the projection of a point satisfying the
cover Hasse hypothesis is a product representative. -/
theorem product_of_coverDiscrepancy (t : Geom L.group) (Y : WidePoints R.CG)
    (hY : ∀ σ, A.coverDiscrepancy Y σ ∈ (diagonal R.CG).range) :
    ∃ (x₀ : Geom L.group) (y : Lie.AffinePoints G 𝔸[F]),
      P.constantPoint t * wideMap P.ambientCover Y = P.prenormTransporter D x₀ y := by
  have hr : P.constantPoint t * wideMap P.ambientCover Y ∈ (wideMap P.j).range := by
    rw [ambientCover, ← Category.assoc, wideMap_comp]
    exact (wideMap P.j).range.mul_mem ⟨_, rfl⟩ ⟨_, rfl⟩
  have hd (σ : Gal F) : P.discrepancy D (P.constantPoint t * wideMap P.ambientCover Y) σ =
      P.constantPoint t * wideMap P.ambientCover (A.coverDiscrepancy Y σ) *
        P.constantPoint (A.z σ * (σ • t)⁻¹) := by
    have ht : action P.H σ (P.constantPoint t) = P.constantPoint (σ • t) := by
      simp only [constantPoint, MonoidHom.comp_apply, action_wideMap, action_diagonal_smul]
    rw [discrepancy, j_diagonal_u A, map_mul (action P.H σ), ht, action_wideMap,
      coverDiscrepancy, map_mul, map_mul, map_inv, map_mul, map_inv, mul_inv_rev]
    have hz := P.commute_constantPoint (A.central σ) (wideMap P.ambientCover (action R.CG σ Y))⁻¹
    simp only [mul_assoc]
    rw [← mul_assoc (P.constantPoint (A.z σ)), hz.eq, mul_assoc]
  obtain ⟨y₀, y, hy⟩ := A.exists_prenormTransporter_of_diagonal_lift hr t Y hY hd
  exact ⟨_, y, hy⟩

namespace CoverReduction

variable {A} {z : R.AmbientH0} (C : A.CoverReduction z)

/-- A stable correction suffices at the identity ambient cycle. -/
theorem hasGeometricTranslate_of_correction (E : P.TranslateLaws) (hZ : C.Z = 1)
    {v : WidePoints R.CI} (hv : A.IsStableCorrection v) : P.HasGeometricTranslate D x := by
  have hw := C.ambient
  rw [hZ] at hw
  change A.AmbientEquation (fun σ => 1 * diagonal R.Tsc.toGrp (C.w₀ σ)) at hw
  simp only [one_mul] at hw
  obtain ⟨Y, hy⟩ := E.exists_conj (wideMap P.t A.t)⁻¹ (wideMap R.lift v * A.X)
  have hY := E.reverse_conj hy
  rw [inv_inv] at hY
  have hd := A.diagonal_of_stableCorrection E hw hv hY
  obtain ⟨x₀, y, he⟩ := A.product_of_coverDiscrepancy (onPoints R.t C.t₀) Y hd
  have ht : wideMap P.t A.t =
      wideMap P.stableTorus C.a * P.constantPoint (onPoints R.t C.t₀) := by
    rw [C.torus, hZ]
    change wideMap P.t (wideMap P.s C.a * wideMap P.incl (1 * diagonal R.T.toGrp C.t₀)) = _
    rw [one_mul, map_mul, ← wideMap_comp P.s, ← wideMap_comp P.incl, P.incl_spec,
      wideMap_comp R.t, wideMap_diagonal]
    rfl
  have hs : wideMap P.stableCover v * x = wideMap P.t A.t * wideMap P.ambientCover Y := by
    have hp := E.proj_conj _ _ _ hY
    rw [map_mul, ← stableCover_eq] at hp
    calc
      _ = wideMap P.stableCover v * (wideMap P.ambientCover A.X * wideMap P.t A.t) :=
        congrArg (wideMap P.stableCover v * ·) A.point_eq
      _ = _ := by rw [← mul_assoc, hp]; group
  obtain ⟨s, hs'⟩ := P.stableTorus_mem C.a
  have hv' : wideMap P.stableCover v ∈ (wideMap P.i).range := P.stableCover_mem v
  obtain ⟨r, hr⟩ := hv'
  apply (P.hasGeometricTranslate_iff D x).mpr
  refine ⟨s⁻¹ * r, x₀, y, ?_⟩
  rw [map_mul, map_inv, hs', hr, mul_assoc, hs, ht, mul_assoc, inv_mul_cancel_left, he]

end CoverReduction

end Factorization

/-- A right translate by an adelic point of the inner form has the same
geometric translate condition. The stable multiplier and the geometric
point witnessing the condition can both be kept. -/
theorem hasGeometricTranslate_right (H : R.InnerLaws D) (x : WidePoints P.H)
    (g : AdelicGroupPoints F G) :
    P.HasGeometricTranslate D (x * wideMap P.j (D.linearPart g)) ↔
      P.HasGeometricTranslate D x := by
  have hg : wideMap P.j (D.linearPart g) ∈ (wideMap P.j).range := ⟨_, rfl⟩
  simp only [HasGeometricTranslate, ← mul_assoc, Subgroup.mul_mem_cancel_right _ hg,
    discrepancy_translate (H.descent g)]

/-- Kill the represented class by right translation and prescribe the
identity cycle. The new point has the same geometric translate condition. -/
theorem Factorization.exists_unit_reduction (H : R.InnerLaws D) (E : P.TranslateLaws)
    (hcov : R.ImageCovers D) (A : P.Factorization D x) {z : R.AmbientH0}
    (hA : A.Represents (R.ambientToClasses z)) :
    ∃ (g : AdelicGroupPoints F G)
      (B : P.Factorization D (x * wideMap P.j (D.linearPart g)))
      (C : B.CoverReduction 1), C.Z = 1 := by
  obtain ⟨g, z', hg, he⟩ := hcov z⁻¹
  obtain ⟨B, hB⟩ := represents_translate H E hA hg
  rw [he, map_inv, mul_inv_cancel] at hB
  have hu : B.Represents (R.ambientToClasses (R.ambient.classOf 1)) := by
    rwa [map_one, map_one]
  obtain ⟨B', C, hC⟩ := B.exists_prescribedReduction 1 hu
  exact ⟨g, B', ⟨C.Z, C.d₀, C.w₀, C.t₀, C.a, C.class_eq.trans (map_one _),
    C.d_cont, C.w_cont, C.stable, C.ambient, C.torus⟩, hC⟩

/-- The remaining stable correction only needs to be constructed for
factorizations with the identity ambient cycle. -/
theorem hasProductTransporter_of_correction (H : R.InnerLaws D) (E : P.TranslateLaws)
    (hcov : R.ImageCovers D)
    {δ : Lie.AffinePoints G 𝔸[F]} (hx : P.IsTransporter D δ x)
    {A : P.Factorization D x} {z : R.AmbientH0} (hA : A.Represents (R.ambientToClasses z))
    (h : ∀ (g : AdelicGroupPoints F G)
      (B : P.Factorization D (x * wideMap P.j (D.linearPart g)))
      (C : B.CoverReduction 1), C.Z = 1 → ∃ v, B.IsStableCorrection v) :
    P.HasProductTransporter D δ := by
  obtain ⟨g, B, C, hC⟩ := A.exists_unit_reduction H E hcov hA
  obtain ⟨v, hv⟩ := h g B C hC
  have ht := (hasGeometricTranslate_right H x g).mp
    (C.hasGeometricTranslate_of_correction E hC hv)
  obtain ⟨_, x₀, y, -, hy⟩ := P.exists_isTransporter_of_geometricTranslate D hx ht
  exact ⟨x₀, y, hy⟩

end Langlands.Stabilization.TwistedElliptic.Enlargement
