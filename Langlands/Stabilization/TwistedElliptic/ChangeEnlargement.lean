import Langlands.Stabilization.TwistedElliptic.AlignedSubgroups
import Langlands.Stabilization.TwistedElliptic.ChangeRepresentative

/-! # Independence of the adelic coset class from the central enlargement -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic.AdelicPair

open GroupScheme Global Adelic

universe u

variable {F : Type u} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {R : TorusResolution i}
  {P Q : AdelicPair R} {x : WidePoints P.H} {y : WidePoints Q.H}

namespace Aligned

theorem ambient (P Q : AdelicPair R) (X : WidePoints R.CG) :
    Aligned P Q (wideMap P.ambientCover X) (wideMap Q.ambientCover X) := by
  simp only [wideMap_apply, ambientCover, Grp.comp_hom_hom, ← Category.assoc]
  exact of_j P Q _

theorem stableCover (P Q : AdelicPair R) (Y : WidePoints R.CI) :
    Aligned P Q (wideMap P.stableCover Y) (wideMap Q.stableCover Y) := by
  rw [← P.map_lift, ← Q.map_lift]
  exact ambient P Q _

theorem exists_torus (h : Aligned P Q x y) (hx : x ∈ (wideMap P.t).range) :
    ∃ s : WidePoints Q.T.toGrp, wideMap Q.t s = y := h.toral hx

theorem exists_stableTorus (h : Aligned P Q x y) (hx : x ∈ (wideMap (P.s ≫ P.t)).range) :
    ∃ s : WidePoints Q.S.toGrp, wideMap (Q.s ≫ Q.t) s = y := by
  have hy := h.stable (P.stable_torus_range _ hx)
  obtain ⟨s, rfl⟩ := hx
  rw [wideMap_comp] at h
  obtain ⟨t, ht⟩ := h.exists_torus ⟨_, rfl⟩
  rw [← ht] at hy
  have ht' : t ∈ (SubgroupFunctor.range Q.s).carrier _ := by
    rw [Q.intersection]
    exact hy
  obtain ⟨s', hs'⟩ := SubgroupFunctor.mem_range.mp ht'
  refine ⟨s', ?_⟩
  rw [wideMap_comp, wideMap_apply Q.s, hs', ht]

end Aligned

namespace Factors

variable (B : P.Factors x) (h : Aligned P Q x y)

include h in
theorem exists_transfer_t : ∃ s : WidePoints Q.T.toGrp,
    wideMap Q.t s = (wideMap Q.ambientCover B.X)⁻¹ * y := by
  apply ((Aligned.ambient P Q B.X).inv.mul h).exists_torus
  exact ⟨B.t, (inv_mul_eq_iff_eq_mul.mpr B.point_eq).symm⟩

include h in
theorem exists_transfer_s (σ : Gal F) : ∃ s : WidePoints Q.S.toGrp,
    wideMap (Q.s ≫ Q.t) s = (wideMap Q.stableCover (B.k σ))⁻¹ * (y * (action Q.H σ y)⁻¹) := by
  apply ((Aligned.stableCover P Q (B.k σ)).inv.mul (h.mul (h.gal σ).inv)).exists_stableTorus
  exact ⟨B.s σ, by rw [B.discrepancy_eq, inv_mul_cancel_left]⟩

/-- Transport a factorization to any aligned point in a second enlargement, keeping the
cover point and the cover component of the discrepancy. -/
def transfer : Q.Factors y where
  X := B.X
  t := (B.exists_transfer_t h).choose
  point_eq := by rw [(B.exists_transfer_t h).choose_spec, mul_inv_cancel_left]
  k := B.k
  s σ := (B.exists_transfer_s h σ).choose
  k_cont := B.k_cont
  s_cont := by
    have : IsAffineHom Q.H.X.hom := Q.reductive.isAffineHom
    have : Smooth Q.H.X.hom := Q.reductive.smooth
    let : Mono (Q.s ≫ Q.t).hom.hom := (Q.closedS.comp Q.maxT.2.1).mono_overHom
    obtain ⟨H, hH, hfix⟩ := AdelicCoefficient.exists_open_fix Q.H y
    have horb := AdelicCoefficient.isLocallyConstant_orbit _ y hH H.one_mem hfix
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [horb.eventually_eq σ, B.k_cont.eventually_eq σ] with τ he hk
    apply InnerAbCore.wideMap_injective (Q.s ≫ Q.t)
    rw [(B.exists_transfer_s h τ).choose_spec, (B.exists_transfer_s h σ).choose_spec, he, hk]
  discrepancy_eq σ := by rw [(B.exists_transfer_s h σ).choose_spec, mul_inv_cancel_left]

theorem transfer_t : Aligned P Q (wideMap P.t B.t) (wideMap Q.t (B.transfer h).t) := by
  have e := (Aligned.ambient P Q B.X).inv.mul h
  rw [inv_mul_eq_iff_eq_mul.mpr B.point_eq] at e
  change Aligned P Q _ (wideMap Q.t (B.exists_transfer_t h).choose)
  rw [(B.exists_transfer_t h).choose_spec]
  exact e

theorem transfer_toral (σ : Gal F) :
    Aligned P Q (B.toral σ) ((B.transfer h).toral σ) := by
  have e := (Aligned.stableCover P Q (B.k σ)).inv.mul (h.mul (h.gal σ).inv)
  rw [B.discrepancy_eq, inv_mul_cancel_left] at e
  change Aligned P Q _ (wideMap (Q.s ≫ Q.t) (B.exists_transfer_s h σ).choose)
  rw [(B.exists_transfer_s h σ).choose_spec]
  exact e

variable {d : Gal F × Gal F → WidePoints R.Ssc.toGrp} {w : Gal F → WidePoints R.Tsc.toGrp}

theorem transfer_defects (hd : B.Defects d w) : (B.transfer h).Defects d w := by
  constructor
  · intro σ τ
    obtain ⟨z, hz, he⟩ := hd.1 σ τ
    exact ⟨z, (B.transfer_toral h σ).lifted_stable hz, he⟩
  · intro σ
    obtain ⟨z, hz, he⟩ := hd.2 σ
    exact ⟨z, (B.transfer_toral h σ).lifted_ambient hz, he⟩

theorem transfer_triple : (B.transfer h).triple d w = B.triple d w := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  exact (B.transfer_t h).quotient.symm

theorem transfer_represents {z : R.AdelicH0} (hz : B.Represents z) : (B.transfer h).Represents z := by
  obtain ⟨d, w, hd, hc, rfl⟩ := hz
  refine ⟨d, w, B.transfer_defects h hd, ?_, ?_⟩
  · rw [B.transfer_triple]
    exact hc
  · apply congrArg R.tori.adelic.classOf
    exact Subtype.ext (B.transfer_triple h)

end Factors

theorem CosetClass.changeEnlargement (ht : GeomAdelicTorsorStatement.{u}) (Q : AdelicPair R)
    {c : AdelicCoset i} {z : R.AdelicH0} (hz : P.CosetClass c z) : Q.CosetClass c z := by
  obtain ⟨x, hx, B, hB⟩ := hz
  obtain ⟨y, h⟩ := P.exists_aligned Q ht x
  exact ⟨y, h.presents hx, B.transfer h, B.transfer_represents h hB⟩

theorem hasAb_iff_cosetClass (P : AdelicPair R) (ht : GeomAdelicTorsorStatement.{u})
    (c : AdelicCoset i) (z : R.AdelicH0) : R.HasAb c z ↔ P.CosetClass c z := by
  rw [hasAb_iff]
  exact ⟨fun ⟨_, h⟩ => h.changeEnlargement ht P, fun h => ⟨P, h⟩⟩

end Langlands.Stabilization.TwistedElliptic.AdelicPair
