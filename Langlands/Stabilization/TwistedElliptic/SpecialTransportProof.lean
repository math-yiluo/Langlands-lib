import Langlands.Stabilization.TwistedElliptic.InnerAdjointCorrection
import Langlands.Stabilization.TwistedElliptic.InnerLocalLift
import Langlands.Stabilization.TwistedElliptic.InnerContinuousFamily
import Langlands.Stabilization.TwistedElliptic.InnerOutsideDescent
import Langlands.Stabilization.TwistedElliptic.InnerStabilizerLocal
import Langlands.GroupScheme.Adjoint.InnerAction
import Langlands.GroupScheme.Adjoint.ExistenceProof
import Langlands.Stabilization.TwistedElliptic.InnerLocalDescent
import Langlands.Stabilization.TwistedElliptic.ConnectedTamagawaProof

/-! Descent by the adjoint action and transport of the stabilizer measure. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic GeometricTransport TraceDensity

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

namespace Enlargement.AdjointCorrection

variable {F : Type u} [Field F] [NumberField F]
  {I H A : GroupScheme (Spec (CommRingCat.of F))}

private theorem wide_ext [IsAffine I.X.left] {t u : WidePoints I}
    (h : ∀ p, specializePoint I p t = specializePoint I p u) : t = u := by
  apply I.affinePointEvaluation_injective (CommAlgCat.of F (GeomAdeles F))
  funext r
  apply sub_eq_zero.mp
  apply (eq_zero_iff_specialize _).mpr
  intro p
  rw [map_sub, sub_eq_zero]
  have he (z : WidePoints I) :=
    I.affinePointEvaluation_map (CommAlgCat.ofHom ((specialize p).restrictScalars F)) z r
  exact (he t).symm.trans ((congrArg (fun z =>
    I.affinePointEvaluation (CommAlgCat.of F (LocalCoefficients p)) z r) (h p)).trans (he u))

private theorem map_inj {i : I ⟶ H} (hi : IsClosedSubgroup i) :
    Function.Injective (wideMap i) := by
  have : Mono i.hom.hom := hi.mono_overHom
  exact fun _ _ h => (cancel_mono i.hom.hom).mp h

private theorem map_away {i : I ⟶ H} (hi : IsClosedSubgroup i) (s : Finset (Place F))
    (t : WidePoints I) : wideMap i t ∈ away H s ↔ t ∈ away I s := by
  have : Mono i.hom.hom := hi.mono_overHom
  rw [mem_away, mem_away]
  apply forall_congr'
  intro p
  have hinj : Function.Injective (localMap i p) :=
    fun _ _ h => (cancel_mono i.hom.hom).mp h
  change (p ∈ s → specializePoint H p (wideMap i t) = 1) ↔ _
  rw [specializePoint_wideMap, map_eq_one_iff _ hinj]
  rfl

private theorem specialize_act (a : AutomorphicAction A I) (p : Place F)
    (w : WidePoints A) (t : WidePoints I) :
    specializePoint I p (a.act w t) =
      a.act (specializePoint A p w) (specializePoint I p t) :=
  a.naturality _ _ _

private theorem action_act (a : AutomorphicAction A I) (σ : Gal F)
    (w : WidePoints A) (t : WidePoints I) :
    action I σ (a.act w t) = a.act (action A σ w) (action I σ t) :=
  a.naturality _ _ _

private theorem act_away (a : AutomorphicAction A I) (w : WidePoints A)
    {s : Finset (Place F)} {t : WidePoints I} (ht : t ∈ away I s) :
    a.act w t ∈ away I s := by
  apply (mem_away s _).mpr
  intro p hp
  have h : specializePoint I p t = 1 := (mem_away s _).mp ht p hp
  change specializePoint I p (a.act w t) = 1
  rw [specialize_act, h, a.act_one]

variable {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L} {x : WidePoints P.H}
  {π : P.I ⟶ A} (hπ : IsAdjointQuotient π) (c : P.AdjointCorrection D x π) (Y : P.Inner D)

variable [IsAffine P.I.X.left]

-- At an exceptional place both actions fix the identity.
private theorem intertwine (σ : Gal F) (t : WidePoints P.I) (ht : t ∈ away P.I c.s) :
    hπ.innerAction.act (action A σ c.w) t =
      hπ.innerAction.act c.w (c.m σ * t * (c.m σ)⁻¹) := by
  have hl : hπ.innerAction.act (wideMap π (c.m σ)) t = c.m σ * t * (c.m σ)⁻¹ :=
    hπ.innerAction_act_lift _ _
  rw [← hl, ← hπ.innerAction.act_mul_left]
  apply wide_ext (I := P.I)
  intro p
  rw [specialize_act, specialize_act]
  by_cases hp : p ∈ c.s
  · have h : specializePoint P.I p t = 1 := (mem_away c.s _).mp ht p hp
    rw [h, hπ.innerAction.act_one, hπ.innerAction.act_one]
  · rw [c.corrects p hp σ]

private theorem fixed_iff (z : WidePoints Y.B) (t : WidePoints P.I) (ht : t ∈ away P.I c.s)
    (hz : conjugate Y.e x z = wideMap P.i t) (σ : Gal F) :
    action Y.B σ z = z ↔ action P.I σ (hπ.innerAction.act c.w t) = hπ.innerAction.act c.w t := by
  have ht' : (c.m σ)⁻¹ * t * c.m σ ∈ away P.I c.s := by
    apply (mem_away c.s _).mpr
    intro p hp
    rw [map_mul, map_mul, map_inv, (mem_away c.s _).mp ht p hp, mul_one, inv_mul_cancel]
  have h := intertwine hπ c σ _ ht'
  rw [mul_assoc (c.m σ), mul_inv_cancel_right, mul_inv_cancel_left] at h
  have hinj : Function.Injective (fun v : WidePoints P.I =>
      hπ.innerAction.act (action A σ c.w) v) :=
    (hπ.innerAction.pointAut _ (action A σ c.w)).injective
  rw [← (conjugate Y.e x).injective.eq_iff, Y.conjugate_action, hz, action_wideMap,
    c.conjugation, (map_inj P.closedI).eq_iff, action_act, ← h]
  refine Iff.trans ?_ hinj.eq_iff.symm
  rw [mul_inv_eq_iff_eq_mul, mul_assoc (c.m σ)⁻¹, eq_inv_mul_iff_mul_eq]

variable [IsAffine Y.B.X.left] [IsAffine P.H.X.left]

private theorem forward (g : outside (Y.stabilizer x) c.s) :
    ∃ (t : outside (adelicImage P.i) c.s) (y : WidePoints P.I),
      conjugate Y.e x (extend Y.B g.val) = wideMap P.i y ∧
      extend P.H t.val = wideMap P.i (hπ.innerAction.act c.w y) := by
  obtain ⟨hg, hs⟩ := (mem_outside_iff c.s (Y.stabilizer x) g.val).mp g.property
  change conjugate Y.e x (extend Y.B g.val) ∈ (wideMap P.i).range at hg
  obtain ⟨y, hy⟩ := hg
  have ha := (conjugate_mem_away Y.e x c.s _).mpr hs
  rw [← hy, map_away P.closedI] at ha
  have hfix (σ : Gal F) :
      action P.I σ (hπ.innerAction.act c.w y) = hπ.innerAction.act c.w y :=
    (fixed_iff hπ c Y _ y ha hy.symm σ).mp (action_extend _ _ _)
  obtain ⟨u, hu⟩ := exists_extend_of_fixed _ hfix
  let t := AdelicGroupPoints.map F P.I P.H P.i u
  have he : extend P.H t = wideMap P.i (hπ.innerAction.act c.w y) :=
    (extend_map P.i u).trans (congrArg _ hu)
  refine ⟨⟨t, (mem_outside_iff c.s _ t).mpr ⟨⟨u, rfl⟩, ?_⟩⟩, y, hy.symm, he⟩
  rw [he, map_away P.closedI]
  exact act_away _ _ ha

private theorem backward (t : outside (adelicImage P.i) c.s) :
    ∃ (g : outside (Y.stabilizer x) c.s) (v : WidePoints P.I),
      extend P.H t.val = wideMap P.i v ∧
      extend Y.B g.val = (conjugate Y.e x).symm (wideMap P.i (hπ.innerAction.act c.w⁻¹ v)) := by
  obtain ⟨ht, hs⟩ := (mem_outside_iff c.s (adelicImage P.i) t.val).mp t.property
  obtain ⟨u, hu⟩ := ht
  have he := (congrArg (extend P.H) hu.symm).trans (extend_map P.i u)
  rw [he, map_away P.closedI] at hs
  let y : WidePoints P.I := hπ.innerAction.act c.w⁻¹ (extend P.I u)
  have ha : y ∈ away P.I c.s := act_away _ _ hs
  let z := (conjugate Y.e x).symm (wideMap P.i y)
  have hz : conjugate Y.e x z = wideMap P.i y := MulEquiv.apply_symm_apply _ _
  have hfix (σ : Gal F) : action Y.B σ z = z := by
    apply (fixed_iff hπ c Y z y ha hz σ).mpr
    rw [show hπ.innerAction.act c.w y = extend P.I u from hπ.innerAction.act_act_inv _ _,
      action_extend]
  obtain ⟨g, hg⟩ := exists_extend_of_fixed z hfix
  have hy : conjugate Y.e x (extend Y.B g) = wideMap P.i y := by rw [hg, hz]
  refine ⟨⟨g, (mem_outside_iff c.s _ g).mpr ⟨⟨y, hy.symm⟩, ?_⟩⟩, extend P.I u, he, hg⟩
  rw [← conjugate_mem_away Y.e x, hy, map_away P.closedI]
  exact ha

private theorem comparison :
    ∃ (e : outside (Y.stabilizer x) c.s ≃ₜ outside (adelicImage P.i) c.s),
      ∀ g, ∃ y : WidePoints P.I, conjugate Y.e x (extend Y.B g.val) = wideMap P.i y ∧
        extend P.H (e g).val = wideMap P.i (hπ.innerAction.act c.w y) := by
  choose f y hy hf using forward hπ c Y
  choose j v hv hj using backward hπ c Y
  have hleft (g : outside (Y.stabilizer x) c.s) : j (f g) = g := by
    have h := map_inj P.closedI ((hv (f g)).symm.trans (hf g))
    apply Subtype.ext
    apply extend_inj Y.B
    rw [hj, h, hπ.innerAction.act_inv_act, ← hy, MulEquiv.symm_apply_apply]
  have hright (t : outside (adelicImage P.i) c.s) : f (j t) = t := by
    have h := hy (j t)
    rw [hj, MulEquiv.apply_symm_apply, (map_inj P.closedI).eq_iff] at h
    apply Subtype.ext
    apply extend_inj P.H
    rw [hf, ← h, hπ.innerAction.act_act_inv, hv]
  refine ⟨⟨⟨f, j, hleft, hright⟩, ?_, ?_⟩, fun g => ⟨y g, hy g, hf g⟩⟩
  · suffices h : Continuous fun g => (f g).val from h.subtype_mk _
    apply ContinuousFamily.continuous
    rw [funext hf]
    apply ContinuousFamily.map
    apply ContinuousFamily.act
    apply ContinuousFamily.of_map P.i P.closedI
    rw [← funext hy]
    exact ContinuousFamily.conj Y.e x (ContinuousFamily.of_continuous continuous_subtype_val)
  · suffices h : Continuous fun t => (j t).val from h.subtype_mk _
    apply ContinuousFamily.continuous
    rw [funext hj, conjugate_symm]
    apply ContinuousFamily.conj
    apply ContinuousFamily.map
    apply ContinuousFamily.act
    apply ContinuousFamily.of_map P.i P.closedI
    rw [← funext hv]
    exact ContinuousFamily.of_continuous continuous_subtype_val

include hπ in
private theorem outsideMap : ∃ e, Y.OutsideMap x c.s e := by
  have hA := hπ.isAdjoint.isSemisimple.isConnectedReductive
  have := hA.smooth
  have := P.connected.smooth
  have := hA.isAffineHom
  have := P.connected.isAffineHom
  have := hπ.surjective
  have := hπ.locallyOfFinitePresentation
  obtain ⟨e, he⟩ := comparison hπ c Y
  refine ⟨e, ?_⟩
  intro p _
  let l := localLift π p (specializePoint A p c.w)
  refine ⟨l, fun g => ?_⟩
  obtain ⟨y, hy, ht⟩ := he g
  have hl : hπ.innerAction.act (specializePoint A p c.w) (specializePoint P.I p y) =
      l * specializePoint P.I p y * l⁻¹ := by
    have hw : localMap π p l = specializePoint A p c.w := localMap_localLift _ _ _
    rw [← hw]
    exact hπ.innerAction_act_lift l _
  rw [ht, specializePoint_wideMap, specialize_act, hl, map_mul, map_mul, map_inv,
    ← specializePoint_wideMap, ← hy]
  change localMap P.i p l * specializePoint P.H p (x * Y.wide (extend Y.B g.val) * x⁻¹) *
    (localMap P.i p l)⁻¹ = _
  rw [map_mul, map_mul, map_inv]
  group

end Enlargement.AdjointCorrection

/-- Transport of the connected Tamagawa measure to every admissible stabilizer. -/
theorem specialTransport : SpecialTransportStatement.{u} := by
  apply specialTransport_of_outsideMap connectedTamagawa
  intro F _ _ G _ θ L D q M R P _ Y x hx
  obtain ⟨A, π, hπ⟩ := adjointQuotientExistence F P.I P.connected
  obtain ⟨c⟩ := Enlargement.exists_adjointCorrection hπ hx
  have := Y.reductive.isAffineHom
  have := P.reductive.isAffineHom
  have := P.connected.isAffineHom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have : IsAffine P.I.X.left := isAffine_of_isAffineHom P.I.X.hom
  exact ⟨c.s, Enlargement.AdjointCorrection.outsideMap hπ c Y⟩

end Langlands.Stabilization.TwistedElliptic
