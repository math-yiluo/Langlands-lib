import Langlands.Stabilization.TwistedElliptic.InnerImageChart
import Langlands.Stabilization.TwistedElliptic.RationalGeometricFactors

/-! # The inner adelic image modulo geometric diagonals -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic TorusResolution

namespace InnerImage

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {D : TwistedInnerForm θ L} {q : Geom L.group} {M : StableModel L q}
  {R : TorusResolution M.i} {U : Gal F → Geom R.CG}

/-- Lift a torus cycle to a crossed cocycle for the inner Galois action. The
central defect of the chosen lift occurs twice and cancels by conjugation. -/
private theorem correct_cycle (H : R.InnerLaws D) (hU : R.IsInnerLift D U)
    {w : Gal F → WidePoints R.Tsc.toGrp} {t : WidePoints R.T.toGrp}
    (hc : (1, w, t) ∈ R.ambient.cycles) (Y : Geom R.CG → WidePoints R.CG)
    (hY : ∀ a, R.AmbientConj (wideMap R.t t) (diagonal R.CG a) (Y a)) :
    ∃ (X : WidePoints R.CG) (z : Geom L.group) (g : Global.AdelicGroupPoints F G),
      IsCentralPoint z ∧ wideMap (R.πG ≫ R.dG) X * wideMap R.t t =
        diagonal L.group z * D.linearPart g ∧
      ∀ σ, ∃ c : Geom R.CG, IsCentralPoint c ∧
        diagonal R.CG c = X * (Y (U σ) * (wideMap R.tsc (w σ))⁻¹ * (diagonal R.CG (U σ))⁻¹) *
          (diagonal R.CG (U σ) * action R.CG σ X * (diagonal R.CG (U σ))⁻¹)⁻¹ := by
  change R.ambient.IsCycle (1, w, t) at hc
  have hw : IsLocallyConstant w := hc.2.1
  have hwc : ∀ σ τ, action R.Tsc.toGrp σ (w τ) * w σ = w (σ * τ) := by
    intro σ τ
    have h : action R.Tsc.toGrp σ (w τ) * w σ = 1 * w (σ * τ) := hc.2.2.2.1 σ τ
    rwa [one_mul] at h
  have hσt : ∀ σ, action L.group σ (wideMap R.t t) =
      wideMap (R.πG ≫ R.dG) (wideMap R.tsc (w σ)) * wideMap R.t t := by
    intro σ
    have ht : action R.T.toGrp σ t = wideMap R.r (w σ) * t := hc.2.2.2.2 σ
    rw [← wideMap_action, ht, map_mul, wideMap_t_r]
  let m := fun σ : Gal F =>
    Y (U σ) * (wideMap R.tsc (w σ))⁻¹ * (diagonal R.CG (U σ))⁻¹
  have hm : IsLocallyConstant m :=
    (hU.1.prodMk hw).comp (fun p : Geom R.CG × WidePoints R.Tsc.toGrp =>
      Y p.1 * (wideMap R.tsc p.2)⁻¹ * (diagonal R.CG p.1)⁻¹)
  refine central_correction H hU m hm ?_ (wideMap R.t t) ?_
  · intro σ τ
    set e := U σ * (σ • U τ) * (U (σ * τ))⁻¹ with hedef
    have hec : IsCentralPoint e := isCentralPoint_defect H hU σ τ
    have hUe : diagonal R.CG (U σ) * diagonal R.CG (σ • U τ) =
        diagonal R.CG e * diagonal R.CG (U (σ * τ)) := by
      rw [← map_mul, ← map_mul, hedef, inv_mul_cancel_right]
    have hg := H.galois_conj σ _ _ _ (hY (U τ))
    rw [hσt σ, InnerAbCore.action_diagonal'] at hg
    have hsy := H.unique_conj _ _ _ _ hg (H.comp_conj _ _ _ _ _ (hY (σ • U τ))
      (H.conj_cover (wideMap R.tsc (w σ)) (Y (σ • U τ))))
    have hp := H.mul_conj _ _ _ _ _ (hY (U σ)) (hY (σ • U τ))
    rw [hUe] at hp
    have hyz := H.unique_conj _ _ _ _ hp (H.mul_conj _ _ _ _ _
      (H.central_conj (wideMap R.t t) e hec) (hY (U (σ * τ))))
    symm
    calc
      _ = Y (U σ) * Y (σ • U τ) *
          (action R.CG σ (wideMap R.tsc (w τ)) * wideMap R.tsc (w σ))⁻¹ *
          (diagonal R.CG (U σ) * diagonal R.CG (σ • U τ))⁻¹ := by
        unfold m
        rw [map_mul, map_mul, map_inv, map_inv, hsy, InnerAbCore.action_diagonal']
        group
      _ = diagonal R.CG e * m (σ * τ) * (diagonal R.CG e)⁻¹ := by
        rw [hyz, hUe, ← wideMap_action, ← map_mul, hwc]
        unfold m
        group
      _ = _ := by rw [(H.diag_central_C _ hec _).eq, mul_inv_cancel_right]
  · intro σ
    calc
      _ = wideMap R.t t * (wideMap (R.πG ≫ R.dG) (diagonal R.CG (U σ)) *
          (action L.group σ (wideMap R.t t))⁻¹ *
          (wideMap (R.πG ≫ R.dG) (diagonal R.CG (U σ)))⁻¹) := by
        unfold m
        rw [map_mul, map_mul, map_inv, map_inv, H.proj_conj _ _ _ (hY (U σ)), hσt]
        group
      _ = _ := by rw [← compare_conjugators H hU σ]; group

private theorem cancel_defect {A : Type*} [Group A] {X Y W W' U S C : A}
    (he : X * Y = U * S * W') (hc : C = X * (Y * W⁻¹ * U⁻¹) * (U * S * U⁻¹)⁻¹)
    (hz : ∀ x, Commute C x) : W' * W⁻¹ = C := by
  calc
    _ = (U * S)⁻¹ * (X * Y * W⁻¹) := by rw [he]; group
    _ = (U * S)⁻¹ * C * (U * S) := by rw [hc]; group
    _ = _ := by rw [mul_assoc, (hz _).eq, inv_mul_cancel_left]

/-- After correction, both torus components agree modulo diagonal points. -/
private theorem realize_cycle (H : R.InnerLaws D)
    {w : Gal F → WidePoints R.Tsc.toGrp} {t : WidePoints R.T.toGrp}
    (hc : (1, w, t) ∈ R.ambient.cycles) :
    ∃ g z', R.HasInnerAb D g z' ∧ R.ambientToClasses z' =
      R.ambientToClasses (R.ambient.classOf ⟨(1, w, t), hc⟩) := by
  obtain ⟨U, hU⟩ := exists_isInnerLift H
  choose Y hY using fun a : Geom R.CG => H.exists_conj (wideMap R.t t) (diagonal R.CG a)
  obtain ⟨X, z, g, hz, hX, hδ⟩ := correct_cycle H hU hc Y hY
  obtain ⟨s, hs⟩ := TransporterConcrete.central_mem_torus R hz
  change GaloisH1.onPoints R.t s = z at hs
  let t' := (diagonal R.T.toGrp s)⁻¹ * t
  have ht' : wideMap R.t t' = (diagonal L.group z)⁻¹ * wideMap R.t t := by
    unfold t'
    rw [map_mul, map_inv, InnerAbCore.wideMap_diagonal, hs]
  have he : D.linearPart g = wideMap (R.πG ≫ R.dG) X * wideMap R.t t' := by
    rw [ht', ← mul_assoc, ← (H.diag_central_L z hz _).inv_left.eq, mul_assoc, hX,
      inv_mul_cancel_left]
  obtain ⟨w', hc', hy'⟩ := exists_cycle_of_lift H hU he
  refine ⟨g, R.ambient.classOf ⟨(1, w', t'), hc'⟩,
    ⟨X, t', w', U, he, hU.1, hU.2, hy', hc', rfl⟩, ?_⟩
  have hw : ∀ σ, proj R.Tsc (w' σ) = proj R.Tsc (w σ) := by
    intro σ
    obtain ⟨y, hy, hxy⟩ := hy' σ
    have hy0 : y = Y (U σ) := by
      apply H.unique_conj _ _ _ _ hy
      rw [ht']
      have hz' : diagonal L.group z ∈ (center L.group).carrier _ :=
        (center L.group).comp_mem _ hz
      exact TransporterConcrete.lifted_neutral (R.πG ≫ R.dG) (center L.group)
        (Subgroup.inv_mem _ hz') (hY (U σ))
    rw [hy0] at hxy
    obtain ⟨c, hc0, hc1⟩ := hδ σ
    have hd : w' σ * (w σ)⁻¹ ∈ (diagonal R.Tsc.toGrp).range := by
      apply RationalGeometric.diagonal_of_map R.maxTsc.2.1
      refine ⟨c, ?_⟩
      rw [map_mul, map_inv]
      exact (cancel_defect hxy hc1 (H.diag_central_C c hc0)).symm
    have hp := TransporterConcrete.proj_diagonal R.Tsc _ hd
    rw [map_mul, map_inv] at hp
    exact mul_inv_eq_one.mp hp
  have ht : proj R.T t' = proj R.T t := by
    have hp := TransporterConcrete.proj_diagonal R.T (diagonal R.T.toGrp s) ⟨s, rfl⟩
    unfold t'
    rw [map_mul, map_inv, hp, inv_one, one_mul]
  change R.tori.classes.classOf _ = R.tori.classes.classOf _
  apply congrArg
  apply Subtype.ext
  exact Prod.ext rfl (Prod.ext (funext hw) (congrArg (classMap R.v) ht))

end InnerImage

/-- Every relative class coming from ambient abelianization has a representative
obtained by abelianizing an adelic point of the inner form. -/
theorem innerImageCovers : InnerImageCoversStatement.{u} := by
  intro F _ _ G hG θ L D q M R hq z
  obtain ⟨⟨⟨a, w, t⟩, hc⟩, rfl⟩ := Quotient.exists_rep z
  have ha : a = 1 := by
    funext p
    exact Subsingleton.elim (α := PUnit.{u+1}) _ _
  subst a
  exact InnerImage.realize_cycle (innerLaws hG D R hq) (w := w) (t := t) hc

end Langlands.Stabilization.TwistedElliptic
