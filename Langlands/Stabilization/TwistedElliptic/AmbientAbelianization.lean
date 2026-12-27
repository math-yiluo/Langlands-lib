import Langlands.Stabilization.TwistedElliptic.AdelicTranslate
import Langlands.Stabilization.TwistedElliptic.AdelicCoefficientProof
import Langlands.Stabilization.TwistedElliptic.CriterionTransporter
import Langlands.Stabilization.TwistedElliptic.SpecialBracketReductionProof

/-! # Existence and uniqueness of the ambient abelianization class -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic

universe u

variable {F : Type u} [Field F] [NumberField F]

variable {I G : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
  [Smooth I.X.hom] [IsAffineHom I.X.hom]

namespace TorusResolution

variable (R : TorusResolution i)

/-- A geometric adelic point of the simply connected cover whose image in `G` is toral comes
from `Tsc`. -/
theorem exists_tsc_of_toral {X : WidePoints R.CG} {s : WidePoints R.T.toGrp}
    (h : wideMap (R.πG ≫ R.dG) X = wideMap R.t s) :
    ∃ v : WidePoints R.Tsc.toGrp, wideMap R.tsc v = X := by
  have hmem : X ∈ ((SubgroupFunctor.range R.t).comap (R.πG ≫ R.dG)).carrier _ :=
    ⟨s, h.symm⟩
  rw [← R.preimage] at hmem
  exact hmem

/-- The ambient abelianization class of an adelic point is unique. -/
theorem hasAmbientAb_unique {g : AdelicGroupPoints F G} {z z' : R.AmbientH0}
    (hz : R.HasAmbientAb g z) (hz' : R.HasAmbientAb g z') : z = z' := by
  obtain ⟨X, t, w, he, hw, hc, rfl⟩ := hz
  obtain ⟨X', t', w', he', hw', hc', rfl⟩ := hz'
  let : Mono R.tsc.hom.hom := R.maxTsc.2.1.mono_overHom
  let : Mono R.t.hom.hom := R.maxT.2.1.mono_overHom
  have hsame := he.symm.trans he'
  have htor : wideMap (R.πG ≫ R.dG) (X'⁻¹ * X) = wideMap R.t (t' * t⁻¹) := by
    rw [map_mul, map_inv, map_mul, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hsame,
      mul_inv_cancel_right]
  obtain ⟨v, hv⟩ := R.exists_tsc_of_toral htor
  have hX : X = X' * wideMap R.tsc v := by rw [hv, mul_inv_cancel_left]
  have hr : wideMap R.r v = t' * t⁻¹ := by
    apply InnerAbCore.wideMap_injective R.t
    rw [← wideMap_comp, R.r_spec, wideMap_comp, wideMap_comp, ← wideMap_comp R.πG R.dG, hv,
      htor]
  have hw'' : ∀ σ, w' σ = w σ * (action R.Tsc.toGrp σ v / v) := by
    intro σ
    have h1 := hw σ
    have h3 : action R.CG σ X' = X' * (wideMap R.tsc (w' σ))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq]
      exact (hw' σ).symm
    rw [hX, map_mul, ← wideMap_action, h3, mul_assoc, mul_assoc, mul_right_inj] at h1
    have h4 := eq_inv_mul_iff_mul_eq.mp h1
    rw [← map_mul, ← map_mul] at h4
    have h5 := InnerAbCore.wideMap_injective R.tsc h4
    calc w' σ = w' σ * v / v := (mul_div_cancel_right _ _).symm
      _ = action R.Tsc.toGrp σ v * w σ / v := by rw [h5]
      _ = w σ * (action R.Tsc.toGrp σ v / v) := by rw [mul_comm (action R.Tsc.toGrp σ v),
          mul_div_assoc]
  apply (QuotientGroup.eq).mpr
  refine ⟨((1 : LocallyConstant (Gal F) PUnit), v), ?_⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext p
    exact Subsingleton.elim (α := PUnit.{u+1}) _ _
  · funext σ
    show 1 * action R.Tsc.toGrp σ v / v = (w σ)⁻¹ * w' σ
    rw [hw'' σ, inv_mul_cancel_left, one_mul]
  · show wideMap R.r v = t⁻¹ * t'
    rw [hr, mul_comm]

/-- The Galois orbit of a geometric adelic point of the simply connected cover is locally
constant. -/
theorem isLocallyConstant_action_cover (X : WidePoints R.CG) :
    IsLocallyConstant fun σ => action R.CG σ X := by
  have hC := R.coverG.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have : IsAffineHom R.CG.X.hom := hC.isAffineHom
  have : Smooth R.CG.X.hom := hC.smooth
  obtain ⟨H, hH, hx⟩ := AdelicCoefficient.exists_open_fix R.CG X
  exact AdelicCoefficient.isLocallyConstant_orbit _ X hH H.one_mem hx

/-- A decomposition `g = π(X) t` of an adelic point over `F̄ ⊗ 𝔸` gives an ambient
abelianization class of `g`. -/
theorem exists_hasAmbientAb_of_eq {g : AdelicGroupPoints F G} {X : WidePoints R.CG}
    {t : WidePoints R.T.toGrp} (h : extend G g = wideMap (R.πG ≫ R.dG) X * wideMap R.t t) :
    ∃ z, R.HasAmbientAb g z := by
  let : Mono R.tsc.hom.hom := R.maxTsc.2.1.mono_overHom
  let : Mono R.t.hom.hom := R.maxT.2.1.mono_overHom
  have hinj := InnerAbCore.wideMap_injective R.tsc
  have htor : ∀ σ, wideMap (R.πG ≫ R.dG) ((action R.CG σ X)⁻¹ * X) =
      wideMap R.t (action R.T.toGrp σ t * t⁻¹) := by
    intro σ
    have hσ := congrArg (action G σ) h
    rw [action_extend, map_mul, ← wideMap_action, ← wideMap_action] at hσ
    rw [map_mul, map_inv, map_mul, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hσ, h,
      mul_inv_cancel_right]
  choose w hw using fun σ => R.exists_tsc_of_toral (htor σ)
  have hdec : ∀ σ, X = action R.CG σ X * wideMap R.tsc (w σ) := fun σ => by
    rw [hw σ, mul_inv_cancel_left]
  have hlc : IsLocallyConstant w := by
    have hw' : w = (fun Y => Function.invFun (wideMap R.tsc) (Y⁻¹ * X)) ∘
        fun σ => action R.CG σ X := by
      funext σ
      rw [Function.comp_apply, ← hw σ]
      exact (Function.leftInverse_invFun hinj (w σ)).symm
    rw [hw']
    exact (R.isLocallyConstant_action_cover X).comp _
  have hcyc : ((1 : Gal F × Gal F → PUnit.{u+1}), w, t) ∈ R.ambient.cycles := by
    show R.ambient.IsCycle (1, w, t)
    refine ⟨IsLocallyConstant.one, hlc, ?_, ?_, ?_⟩
    · intro σ τ υ
      exact Subsingleton.elim (α := PUnit.{u+1}) _ _
    · intro σ τ
      show action R.Tsc.toGrp σ (w τ) * w σ = (1 : PUnit.{u+1} →* _) 1 * w (σ * τ)
      rw [MonoidHom.one_apply, one_mul]
      have e1 : wideMap R.tsc (action R.Tsc.toGrp σ (w τ) * w σ) =
          (action R.CG σ (action R.CG τ X))⁻¹ * X := by
        rw [map_mul, wideMap_action, hw τ, hw σ, map_mul, map_inv, mul_assoc,
          mul_inv_cancel_left]
      have e2 : wideMap R.tsc (w (σ * τ)) = (action R.CG σ (action R.CG τ X))⁻¹ * X := by
        rw [hw, map_mul, Monoid.End.coe_mul, Function.comp_apply]
      exact hinj (e1.trans e2.symm)
    · intro σ
      show action R.T.toGrp σ t = wideMap R.r (w σ) * t
      have hr : wideMap R.r (w σ) = action R.T.toGrp σ t * t⁻¹ := by
        apply InnerAbCore.wideMap_injective R.t
        rw [← wideMap_comp, R.r_spec, wideMap_comp, wideMap_comp, ← wideMap_comp R.πG R.dG,
          hw σ, htor σ]
      rw [hr, inv_mul_cancel_right]
  exact ⟨_, X, t, w, h, hdec, hcyc, rfl⟩

/-- If every geometric adelic point of `G` is a product `π(X) t`, then every adelic point has
exactly one ambient abelianization class. -/
theorem existsUnique_hasAmbientAb
    (hdec : ∀ x : WidePoints G, ∃ (X : WidePoints R.CG) (t : WidePoints R.T.toGrp),
      x = wideMap (R.πG ≫ R.dG) X * wideMap R.t t)
    (g : AdelicGroupPoints F G) : ∃! z, R.HasAmbientAb g z := by
  obtain ⟨X, t, h⟩ := hdec (extend G g)
  obtain ⟨z, hz⟩ := R.exists_hasAmbientAb_of_eq h
  exact ⟨z, hz, fun z' hz' => R.hasAmbientAb_unique hz' hz⟩

end TorusResolution

end Langlands.Stabilization.TwistedElliptic
