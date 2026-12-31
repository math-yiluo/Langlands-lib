import Langlands.Stabilization.TwistedElliptic.AdelicPartialCoboundary
import Langlands.Stabilization.TwistedElliptic.SpecialMeasureReductionProof
import Langlands.Stabilization.TwistedElliptic.EnlargementCentreProof
import Langlands.Stabilization.TwistedElliptic.TransporterClassConcrete
import Langlands.GroupScheme.Adjoint.Quotient

/-! # Correcting the stable discrepancy in the adjoint quotient -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.Enlargement

open GroupScheme Global Adelic GeometricTransport

set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F]
  {G A : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L} {x : WidePoints P.H}

/-- An adjoint point correcting the descent action of a discrepancy
on the stable factor, with the same exceptional set for all Galois elements. -/
structure AdjointCorrection (P : Enlargement M R) (D : TwistedInnerForm θ L)
    (x : WidePoints P.H) (π : P.I ⟶ A) where
  m : Gal F → WidePoints P.I
  w : WidePoints A
  s : Finset (Place F)
  conjugation : ∀ σ t, P.discrepancy D x σ * wideMap P.i t * (P.discrepancy D x σ)⁻¹ =
    wideMap P.i (m σ * t * (m σ)⁻¹)
  corrects : ∀ p ∉ s, ∀ σ,
    specializePoint A p (w * wideMap π (m σ)) = specializePoint A p (action A σ w)

private abbrev centralizer (P : Enlargement M R) : Subgroup (WidePoints P.H) :=
  (SubgroupFunctor.range P.i).centralizer.carrier (TransporterConcrete.base F)

private theorem commutes_with_stable {z : WidePoints P.H} (hz : z ∈ centralizer P)
    (t : WidePoints P.I) : Commute z (wideMap P.i t) := by
  have h := hz _ (𝟙 _) (wideMap P.i t) ⟨t, rfl⟩
  rwa [Category.id_comp] at h

private theorem trivial_in_adjoint {π : P.I ⟶ A} (hπ : IsAdjointQuotient π)
    {t : WidePoints P.I} (ht : wideMap P.i t ∈ centralizer P) : wideMap π t = 1 := by
  apply (hπ.mem_center_iff_comp_eq_one (TransporterConcrete.base F) t).mp
  have := P.closedI.mono_overHom
  intro V f g
  apply (commute_iff_eq _ _).mpr
  apply (cancel_mono P.i.hom.hom).mp
  simp only [MonObj.mul_comp, Category.assoc]
  exact (ht V f (g ≫ P.i.hom.hom) ⟨g, rfl⟩).eq

private theorem adjoint_crossed {π : P.I ⟶ A} (hπ : IsAdjointQuotient π)
    (hc : P.Cochain D (P.discrepancy D x))
    (z : Gal F → WidePoints P.H) (hz : ∀ σ, z σ ∈ centralizer P)
    (m : Gal F → WidePoints P.I)
    (hm : ∀ σ, P.discrepancy D x σ = z σ * wideMap P.i (m σ)) (σ τ : Gal F) :
    wideMap π (m (σ * τ)) = wideMap π (m σ) * action A σ (wideMap π (m τ)) := by
  have hτ : action P.H σ (z τ) ∈ centralizer P :=
    (SubgroupFunctor.range P.i).centralizer.comp_mem (TransporterConcrete.rho σ) (hz τ)
  have hd : P.constantPoint (defect D.u σ τ) ∈ centralizer P :=
    TransporterConcrete.center_mem_centralizer _ ((enlargementCentre P).1 _ (D.defect_central σ τ))
  have hh : wideMap P.i (m σ * action P.I σ (m τ) * (m (σ * τ))⁻¹) =
      (z σ * action P.H σ (z τ))⁻¹ * P.constantPoint (defect D.u σ τ) * z (σ * τ) := by
    have he := hc.2.1 σ τ
    rw [hm, hm, hm, map_mul, action_wideMap] at he
    rw [← he, map_mul, map_mul, map_inv, mul_assoc (z σ) (wideMap P.i (m σ)),
      ← mul_assoc (wideMap P.i (m σ)), (commutes_with_stable hτ (m σ)).symm.eq]
    group
  have he := trivial_in_adjoint hπ (hh.symm ▸
    (show (z σ * action P.H σ (z τ))⁻¹ * P.constantPoint (defect D.u σ τ) * z (σ * τ) ∈
      centralizer P from mul_mem (mul_mem (inv_mem (mul_mem (hz σ) hτ)) hd) (hz _)))
  rw [map_mul, map_mul, map_inv, mul_inv_eq_one] at he
  rw [action_wideMap, he]

/-- Admissibility supplies an adjoint correction without choosing a common
lift through the centre at all places. -/
theorem exists_adjointCorrection {π : P.I ⟶ A} (hπ : IsAdjointQuotient π)
    (hx : P.Admissible D x) : Nonempty (P.AdjointCorrection D x π) := by
  classical
  have hc := cochain_discrepancy hx
  obtain ⟨b, hb, _, hJ, hi⟩ := hc.2.2
  let z := fun σ => P.constantPoint (b σ)
  have hz (σ) : z σ ∈ centralizer P := (enlargementCentre P).2.2 _ (hJ σ)
  let m := fun σ => Function.invFun (wideMap P.i) ((z σ)⁻¹ * P.discrepancy D x σ)
  have hm (σ) : P.discrepancy D x σ = z σ * wideMap P.i (m σ) := by
    rw [show wideMap P.i (m σ) = (z σ)⁻¹ * P.discrepancy D x σ from
      Function.invFun_eq (MonoidHom.mem_range.mp (hi σ)), mul_inv_cancel_left]
  have hl : IsLocallyConstant m := (IsLocallyConstant.comp₂ hb hc.1
    fun a y => (P.constantPoint a)⁻¹ * y).comp (Function.invFun (wideMap P.i))
  obtain ⟨w, hw⟩ := crossed_partial_coboundary hπ.isAdjoint.isSemisimple.isConnectedReductive
    (fun σ => wideMap π (m σ)) (hl.comp (wideMap π)) (adjoint_crossed hπ hc z hz m hm)
  let bad := (eventually_cofinite.mp hw).toFinset
  let s : Finset (Place F) := Finset.univ.image Sum.inl ∪ bad.image Sum.inr
  refine ⟨⟨m, w, s, ?_, ?_⟩⟩
  · intro σ t
    rw [hm, map_mul, map_mul, map_inv, mul_inv_rev]
    have h := commutes_with_stable (hz σ) (m σ * t * (m σ)⁻¹)
    rw [map_mul, map_mul, map_inv] at h
    calc
      _ = z σ * (wideMap P.i (m σ) * wideMap P.i t * (wideMap P.i (m σ))⁻¹) * (z σ)⁻¹ := by group
      _ = _ := by rw [h.eq, mul_inv_cancel_right]
  · rintro (v | v) hv
    · exact (hv (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)))).elim
    · by_contra hn
      apply hv
      have hv' : v ∈ bad := (eventually_cofinite.mp hw).mem_toFinset.mpr hn
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv')

end Langlands.Stabilization.TwistedElliptic.Enlargement
