import Langlands.Stabilization.TwistedElliptic.CorrectedMarkingDescent
import Langlands.Stabilization.TwistedElliptic.AlignmentReduction
import Langlands.Stabilization.TwistedElliptic.EllipticResolutionProof

/-! # A rational marking in an elliptic torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Centralizer GaloisH1 Endoscopy.SimultaneousTransfer
open TorusResolution SpecialPrenormInner RegularPrenormPair WeylPoints

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Corrected

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {hG : IsConnectedReductive G}
  {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}
  {p : EllipticPoint hG θ} {R : Kappa.Resolution p}
  {T : EndoscopicTorus L} {x : Geom L.group}
  {f : T.R.T.toGrp ≅ R.T.toGrp} {g : T.R.Tsc.toGrp ≅ R.Tsc.toGrp}

local notation "bc" => (GroupScheme.baseChange (toAlgebraicClosure F))

/-- On the torus, conjugation by the translated point drops out of the
transported adjoint action. -/
private theorem torus_twist
    (hf : (bc).map (f.hom ≫ R.t) ≫ (transport D x).hom = (bc).map T.R.t)
    (hq : D.translate x (geometricPoint p.val) ∈ T.incl.range) :
    (f.hom ≫ R.t) ≫ (adjointAt θ p.val).hom = T.twistT.hom ≫ (f.hom ≫ R.t) := by
  let := GaloisCocharacterDescent.faithful_algebraPullback F (AlgebraicClosure F)
  apply (GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map_injective
  apply (cancel_mono (transport D x).hom).mp
  change (bc).map ((f.hom ≫ R.t) ≫ (adjointAt θ p.val).hom) ≫ _ =
    (bc).map (T.twistT.hom ≫ (f.hom ≫ R.t)) ≫ _
  rw [Functor.map_comp, Functor.map_comp _ T.twistT.hom, Category.assoc, transport_intertwines,
    ← Category.assoc, hf, Category.assoc, hf, ← Functor.map_comp, T.restricts, Functor.map_comp]
  apply hom_ext_geom_reductive T.R.maxT.1.isConnectedReductive_of_fieldSplitting
    L.quasiSplit.isConnectedReductive
  intro s
  rw [atGeom_comp', atGeom_comp', ← onPoints_eq_atGeom, ← geomIso_eq_atGeom,
    geomIso_actionAt]
  change D.translate x (geometricPoint p.val) * geomAut L.twist (T.incl s) *
    (D.translate x (geometricPoint p.val))⁻¹ = geomAut L.twist (T.incl s)
  obtain ⟨t, ht⟩ := hq
  rw [← ht, ← (endoscopicTorusGeometric L T).2.2.1, ← map_mul, mul_comm t, map_mul,
    mul_inv_cancel_right]

omit [NumberField F] in
private theorem fixed_iff {H K : GroupScheme (Spec (CommRingCat.of F))}
    {i : H ⟶ K} (hi : IsClosedSubgroup i) {a : H ⟶ H} {b : K ⟶ K}
    (h : i ≫ b = a ≫ i) {U : Over (Spec (CommRingCat.of F))} (w : U ⟶ H.X) :
    (w ≫ i.hom.hom) ≫ b.hom.hom = w ≫ i.hom.hom ↔ w ≫ a.hom.hom = w := by
  have := hi.mono_overHom
  rw [Category.assoc, ← Grp.comp_hom_hom, h, Grp.comp_hom_hom, ← Category.assoc, cancel_mono]

/-- Use the full fixed subgroup, including components, as the common kernel. -/
private theorem fixed_subgroup (h : R.HasFixedData (adjointAt θ p.val))
    (ht : (f.hom ≫ R.t) ≫ (adjointAt θ p.val).hom = T.twistT.hom ≫ (f.hom ≫ R.t)) :
    (R.S.comap R.t).comap f.hom = T.R.S.comap T.R.t := by
  rw [h.2.1, T.toral, ← SubgroupFunctor.comap_comp]
  ext U w
  rw [SubgroupFunctor.mem_comap, SubgroupFunctor.mem_comap, T.fixed]
  have hi := (IsClosedSubgroup.of_iso f).comp R.maxT.2.1
  have hr : w ≫ (f.hom ≫ R.t).hom.hom ∈ (SubgroupFunctor.range R.t).carrier U :=
    SubgroupFunctor.mem_range.mpr ⟨w ≫ f.hom.hom.hom, by rw [Grp.comp_hom_hom, Category.assoc]⟩
  have he : w ≫ T.R.t.hom.hom ∈ (SubgroupFunctor.range T.R.t).carrier U :=
    SubgroupFunctor.mem_range.mpr ⟨w, rfl⟩
  exact (and_iff_right hr).trans ((fixed_iff hi ht w).trans
    ((fixed_iff T.R.maxT.2.1 T.restricts.symm w).symm.trans (and_iff_right he).symm))

omit [NumberField F] in
private theorem torus_qc {X Y : GroupScheme (Spec (CommRingCat.of F))}
    (hX : IsTorus X) (hY : IsTorus Y) (q : X ⟶ Y) : QuasiCompact q.hom.hom.left := by
  have := hX.isConnectedReductive_of_fieldSplitting.isAffineHom
  have := hY.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : QuasiCompact (q.hom.hom.left ≫ Y.X.hom) := by
    rw [Over.w]
    infer_instance
  exact QuasiCompact.of_comp _ Y.X.hom

private theorem quotient_iso (hs : (R.S.comap R.t).comap f.hom = T.R.S.comap T.R.t) :
    ∃ c : T.R.V.toGrp ≅ R.V.toGrp, T.R.v ≫ c.hom = f.hom ≫ R.v := by
  have hr : RelativeRoot.IsFppfQuotient ((R.S.comap R.t).comap f.hom) (f.hom ≫ R.v) :=
    R.quotient.iso_comp f
  rw [hs] at hr
  have := torus_qc T.R.maxT.1 T.R.torusV T.R.v
  have := torus_qc T.R.maxT.1 R.torusV (f.hom ≫ R.v)
  exact ⟨FppfQuotientComparison.iso T.R.quotient hr, FppfQuotientComparison.iso_fac T.R.quotient hr⟩

private theorem elliptic_of_fixed (h : R.HasFixedData (adjointAt θ p.val))
    (hs : (R.S.comap R.t).comap f.hom = T.R.S.comap T.R.t)
    (hg : T.R.r ≫ f.hom = g.hom ≫ R.r) : T.Elliptic := by
  apply h.2.2 T.Usc (T.j ≫ g.hom) T.torusUsc (T.closed.comp_iso g)
  rw [Category.assoc, ← Category.assoc g.hom, ← hg, Category.assoc T.R.r]
  intro U z hz
  obtain ⟨w, rfl⟩ := SubgroupFunctor.mem_range.mp hz
  have hw : w ≫ (T.j ≫ T.R.r).hom.hom ∈ (T.R.S.comap T.R.t).carrier U := by
    rw [T.toral, SubgroupFunctor.mem_comap]
    apply T.fixedCover_le
    exact SubgroupFunctor.mem_range.mpr ⟨w, by simp only [Grp.comp_hom_hom, Category.assoc]⟩
  rw [← hs, SubgroupFunctor.mem_comap, SubgroupFunctor.mem_comap] at hw
  simpa only [Grp.comp_hom_hom, Category.assoc] using hw

/-- Construct the marking with this resolution and this transporter. -/
theorem marking_of_transport (h : R.HasFixedData (adjointAt θ p.val))
    (hq : D.translate x (geometricPoint p.val) ∈ T.incl.range)
    (ha : ∀ σ, D.translatedCochain x σ ∈ T.incl.range)
    (hr : ∀ z, z ∈ T.incl.range ↔ ∃ s, geomIso (transport D x) (onPoints R.t s) = z) :
    Nonempty (Marking D p R T) := by
  obtain ⟨u, hu⟩ := descend_torus ha hr
  obtain ⟨b, hb⟩ := descend_cover hu
  have hf : (bc).map (u.symm.hom ≫ R.t) ≫ (transport D x).hom = (bc).map T.R.t := by
    rw [Functor.map_comp, Category.assoc, ← hu, ← Category.assoc, ← Functor.map_comp,
      Iso.symm_hom, Iso.inv_hom_id, (bc).map_id, Category.id_comp]
  have hg : T.R.r ≫ u.symm.hom = b.symm.hom ≫ R.r := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, hb, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  have hs := fixed_subgroup h (torus_twist hf hq)
  obtain ⟨c, hc⟩ := quotient_iso hs
  obtain ⟨P, hP⟩ := translated_pair D h x
  let q := D.translate x (geometricPoint p.val)
  have hmem (σ : Gal F) : D.translatedCochain x σ ∈ L.J q := by
    have hi : L.pairTorus q P ≤ L.J q := le_trans (le_iSup (L.pairTorus q) P) le_sup_right
    exact hi ((hP _).mpr ((hr _).mp (ha σ)))
  have hd := ((twistedInnerForm_forall hG θ L D).2.2.2 (geometricPoint p.val) x).mp ⟨p.val, rfl⟩
  let X : LPair D := ⟨q, ⟨P⟩, D.translatedCochain x, D.translatedCochain_isLocallyConstant x,
    hmem, D.defect_translatedCochain x, hd⟩
  obtain ⟨t, ht⟩ := hq
  refine ⟨⟨X, x, rfl, rfl, ha, elliptic_of_fixed h hs hg, T.conorm t, ⟨t, ht, rfl⟩,
    T.rational_of_descent D (endoscopicTorusGeometric L T) t ?_, u.symm, b.symm, c, hg, hc, ?_⟩⟩
  · intro σ
    obtain ⟨a, ha'⟩ := ha σ
    exact ⟨a, by rw [ht, ha']; exact hd σ⟩
  · intro s
    unfold EndoscopicTorus.incl
    rw [← geomIso_transport, ← StableIndexCount.onPoints_comp, onPoints_eq_atGeom,
      onPoints_eq_atGeom, geomIso_eq_atGeom, ← atGeom_comp', hf]

end Corrected

/-- Every rational elliptic point has a marking in an elliptic endoscopic torus. -/
theorem correctedMarking : CorrectedMarkingStatement.{u} := by
  intro F _ _ G hG θ L D p
  obtain ⟨R, ha, h⟩ := ellipticResolution hG θ p.val p.property
  have hr : R.HasFixedData (adjointAt θ p.val) := h
  obtain ⟨T, x, hq, hc, ht⟩ := Corrected.toral_transport (p := p) D hr
  exact ⟨R, ha, hr, T, Corrected.marking_of_transport hr hq hc ht⟩

end Langlands.Stabilization.TwistedElliptic
