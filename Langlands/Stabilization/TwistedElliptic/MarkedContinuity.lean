import Langlands.Stabilization.TwistedElliptic.MarkedCompatibility
import Langlands.Endoscopy.Data.CorootRestriction
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Maps.Proper.Basic

/-! # Continuity of the relative Weil cocycle -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Set
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.TwistedElliptic.MatrixPairing

open GroupScheme GeometricRoot Elliptic Multiplicative TorusDual
  Elliptic.DualRealization Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

section Baire

variable {W X Y : Type*} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]

private theorem closed_projection {s : Set (W × X)} (hs : IsClosed s)
    {K : Set X} (hK : IsCompact K) : IsClosed {w | ∃ x ∈ K, (w,x) ∈ s} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have h : IsClosed {a : W × K | (a.1,a.2.val) ∈ s} :=
    hs.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  convert isClosedMap_fst_of_compactSpace _ h using 1
  ext w
  constructor
  · rintro ⟨x,hx,hw⟩
    exact ⟨(w,⟨x,hx⟩),hw,rfl⟩
  · rintro ⟨⟨w,⟨x,hx⟩⟩,hw,rfl⟩
    exact ⟨x,hx,hw⟩

private theorem continuousAt_of_closed_lifts [Nonempty W] [BaireSpace W] [SigmaCompactSpace X]
    {s : Set (W × X)} (hs : IsClosed s) (he : ∀ w, ∃ x, (w,x) ∈ s)
    {f : W → Y} (hf : Continuous fun a : s => f a.val.1) :
    ∃ w, ContinuousAt f w := by
  let D := fun n => {w | ∃ x ∈ compactCovering X n, (w,x) ∈ s}
  have hc (n) : IsClosed (D n) := closed_projection hs (isCompact_compactCovering X n)
  have hu : ⋃ n, D n = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro w
    obtain ⟨x,hx⟩ := he w
    obtain ⟨n,hn⟩ := exists_mem_compactCovering x
    exact ⟨n,x,hn,hx⟩
  obtain ⟨n,w,hw⟩ := nonempty_interior_of_iUnion_of_closed hc hu
  refine ⟨w,tendsto_nhds.mpr fun t ht hwt => ?_⟩
  have hb : IsClosed {a : W × X | a ∈ s ∧ f a.1 ∉ t} := by
    have h := hs.isClosedEmbedding_subtypeVal.isClosedMap _ (ht.isClosed_compl.preimage hf)
    convert h using 1
    ext a
    constructor
    · rintro ⟨ha,ht'⟩
      exact ⟨⟨a,ha⟩,ht',rfl⟩
    · rintro ⟨⟨a,ha⟩,ht',rfl⟩
      exact ⟨ha,ht'⟩
  have ho := (closed_projection hb (isCompact_compactCovering X n)).isOpen_compl
  have hw' : w ∈ {v | ∃ x ∈ compactCovering X n, (v,x) ∈ s ∧ f v ∉ t}ᶜ := by
    rintro ⟨x,_,_,hx⟩
    exact hx hwt
  filter_upwards [mem_interior_iff_mem_nhds.mp hw, ho.mem_nhds hw'] with v hv hv'
  obtain ⟨x,hx,he⟩ := hv
  exact by_contra fun h => hv' ⟨x,hx,he,h⟩

end Baire

private theorem sigmaCompact_gl (n : ℕ) : SigmaCompactSpace (ComplexGL n) := by
  let M := Matrix (Fin n) (Fin n) ℂ
  have : SigmaCompactSpace M := inferInstanceAs (SigmaCompactSpace (Fin n → Fin n → ℂ))
  have : SigmaCompactSpace Mᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
  exact Units.isClosedEmbedding_embedProduct.sigmaCompactSpace

private theorem coordinates_continuous {X Y : Type*} [AddCommGroup X] [TopologicalSpace Y]
    {n : ℕ} {j : (Multiplicative X →* ℂˣ) →* ComplexGL n}
    (hj : Function.Injective j) (p : ComplexGL n) (w : Fin n → X)
    (hp : ∀ z, (p * j z * p⁻¹).val = Matrix.diagonal (fun i => (z (ofAdd (w i)) : ℂ)))
    (z : Y → Multiplicative X →* ℂˣ) (hz : Continuous fun y => j (z y)) (x : X) :
    Continuous fun y => z y (ofAdd x) := by
  let H : AddSubgroup X :=
    { carrier := {v | Continuous fun y => z y (ofAdd v)}
      zero_mem' := by simp [continuous_const]
      add_mem' := by
        intro a b ha hb
        simp only [mem_ofPred_eq, ofAdd_add, map_mul]
        exact Continuous.mul ha hb
      neg_mem' := by
        intro a ha
        simp only [mem_ofPred_eq, ofAdd_neg, map_inv]
        exact Continuous.inv ha }
  have hw : AddSubgroup.closure (range w) ≤ H := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    change Continuous fun y => z y (ofAdd (w i))
    apply Units.isEmbedding_val₀.continuous_iff.mpr
    have h : Continuous fun y => (p * j (z y) * p⁻¹).val i i :=
      (Units.continuous_val.comp ((continuous_const.mul hz).mul continuous_const)).matrix_elem i i
    simpa only [Function.comp_def, hp, Matrix.diagonal_apply_eq] using h
  exact hw (closure_weights_eq_top j hj p w hp x)

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {A A' : EllipticEndoscopy L} {W : Type u} [Group W] [TopologicalSpace W]
  {B : TwistedMatrixLGroup W} {b : W → ComplexGL B.n} {U V : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U) (Q : MatrixPairing A'.E.torus A'.M.group V)
  {x : ComplexGL B.n} {e : A.Mark ≅ A'.Mark}

private theorem closed_extension (D : EndoscopicDatum B b)
    (h : IsClosed (B.dual : Set (ComplexGL B.n))) :
    IsClosed (D.group : Set (ComplexGL B.n × W)) := by
  let S := MatrixSection.ofDatum D
  have he : S.extension = D.group := MatrixSection.extension_ofSplitting D _ _ _
  rw [← he]
  exact (S.closed_H h).preimage (continuous_fst.mul (S.c.continuous.comp continuous_snd).inv)

include Q in
private theorem closed_ambient : IsClosed (B.dual : Set (ComplexGL B.n)) := by
  change IsClosed ((B.group.comap (MonoidHom.inl _ W)) : Set (ComplexGL B.n))
  rw [← Q.ambient.dual_eq]
  exact Q.ambient.model.closed.preimage (continuous_id.prodMk continuous_const)

private theorem closed_full (hQ : Q.AmbientMarking) :
    IsClosed (Q.fullMark.range : Set (ComplexGL B.n)) := by
  rw [← hQ.centralizer]
  exact Q.closed_ambient.inter (Set.isClosed_centralizer _)

private theorem continuous_action (z : TorusDualPoints A'.E.torus.choice) :
    Continuous fun w => Q.fullMark (PairLift.act A'.E.torus.choice (Q.projection w) z) := by
  have hl := Endoscopy.LocalDuality.isLocallyConstant_torusAction F (AlgebraicClosure F)
    A'.E.torus.R.T A'.E.torus.R.maxT.1
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_eventually_eq]
  intro w
  have hc := hl.comp_continuous Q.continuous.inv
  rw [IsLocallyConstant.iff_eventually_eq] at hc
  filter_upwards [hc w] with v hv
  change torusAction A'.E.torus.choice (Q.projection v)⁻¹ =
    torusAction A'.E.torus.choice (Q.projection w)⁻¹ at hv
  unfold PairLift.act
  rw [hv]

/-- Simultaneous lifts over a Weil element whose relative matrix belongs
to the full torus and whose target lift induces the specified action. -/
def liftSpace (U : EndoscopicDatum B b) (x : ComplexGL B.n) :
    Set (W × ComplexGL B.n × ComplexGL B.n) :=
  {a | (a.2.1,a.1) ∈ U.group ∧ (a.2.2,a.1) ∈ V.group ∧
    (∀ z, a.2.2 * Q.fullMark z * a.2.2⁻¹ =
      Q.fullMark (PairLift.act A'.E.torus.choice (Q.projection a.1) z)) ∧
    x * a.2.1 * x⁻¹ * a.2.2⁻¹ ∈ Q.fullMark.range}

theorem closed_liftSpace (hQ : Q.AmbientMarking) :
    IsClosed (Q.liftSpace U x) := by
  have hg : Continuous fun a : W × ComplexGL B.n × ComplexGL B.n => a.2.1 :=
    continuous_fst.comp continuous_snd
  have hh : Continuous fun a : W × ComplexGL B.n × ComplexGL B.n => a.2.2 :=
    continuous_snd.comp continuous_snd
  refine ((closed_extension U Q.closed_ambient).preimage (hg.prodMk continuous_fst)).inter
    (((closed_extension V Q.closed_ambient).preimage (hh.prodMk continuous_fst)).inter
      (IsClosed.inter ?_ ((Q.closed_full hQ).preimage
        (((continuous_const.mul hg).mul continuous_const).mul hh.inv))))
  change IsClosed {a : W × ComplexGL B.n × ComplexGL B.n | ∀ z,
    a.2.2 * Q.fullMark z * a.2.2⁻¹ =
      Q.fullMark (PairLift.act A'.E.torus.choice (Q.projection a.1) z)}
  rw [ofPred_forall]
  exact isClosed_iInter fun z => isClosed_eq ((hh.mul continuous_const).mul hh.inv)
    ((Q.continuous_action z).comp continuous_fst)

private theorem lifts_continuous (hQ : Q.AmbientMarking) (ha : P.Aligns Q e x)
    {u : W → Points A'.E.torus.R.T} (hu : ∀ w, Q.IsWeilDifference U x w (u w))
    (v : Multiplicative (Adelic.X A'.E.torus.R.V)) :
    Continuous fun a : Q.liftSpace U x => pull A'.E.torus.image (u a.val.1) v := by
  have he (a : Q.liftSpace U x) : ∃ z : Points A'.E.torus.R.T,
      Q.fullMark z = x * a.val.2.1 * x⁻¹ * a.val.2.2⁻¹ := a.property.2.2.2
  choose z hz using he
  have hc : Continuous fun a => Q.fullMark (z a) := by
    simp_rw [hz]
    exact ((continuous_const.mul (continuous_fst.comp (continuous_snd.comp
      continuous_subtype_val))).mul continuous_const).mul
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).inv
  have ht (a : Q.liftSpace U x) : Q.IsWeilDifference U x a.val.1 (z a) :=
    ⟨_,_,a.property.1,a.property.2.1,a.property.2.2.1,hz a⟩
  have eqn (a : Q.liftSpace U x) :
      pull A'.E.torus.image (u a.val.1) = pull A'.E.torus.image (z a) :=
    P.restrict_unique Q hQ ha (hu _) (ht a)
  simp_rw [eqn]
  obtain ⟨hj,_,⟨p,w,hp⟩,_⟩ := Q.ambient.model.isDual A'.E.torus.choice
  exact coordinates_continuous hj p w hp z hc (push A'.E.torus.image v).toAdd

omit [NumberField F] in
private theorem continuous_of_cocycle [IsTopologicalGroup W]
    {S : CommGroupScheme (Spec (CommRingCat.of F))}
    (p : W →* Gal(AlgebraicClosure F/F)) (a : W → Points S)
    (ha : ∀ v w, a (v * w) = a v * action S (p v) (a w))
    {w : W} (hc : ContinuousAt (fun w v => a w v) w) (t : Multiplicative (Adelic.X S)) :
    Continuous fun v => a v t := by
  rw [continuous_iff_continuousAt]
  intro b
  let v := b * w⁻¹
  let r := ofAdd (Adelic.latticeAction S (p v)⁻¹ t.toAdd)
  have hv : v⁻¹ * b = w := by dsimp [v]; group
  have h : ContinuousAt (fun u => a (v⁻¹ * u) r) b :=
    ((continuous_apply r).continuousAt.comp
      (show ContinuousAt (fun u => fun y => a u y) (v⁻¹ * b) by rw [hv]; exact hc)).comp
        (continuous_const.mul continuous_id).continuousAt
  have he : (fun u => a u t) = (fun u => a v t * a (v⁻¹ * u) r) := by
    funext u
    exact DFunLike.congr_fun ((congrArg a (mul_inv_cancel_left v u).symm).trans (ha _ _)) t
  rw [he]
  exact continuousAt_const.mul h

/-- For a Baire topological group, continuity on the dual of `V` follows
from closedness of the space of matrix lifts. -/
theorem continuous_restriction [IsTopologicalGroup W] [BaireSpace W]
    (hQ : Q.AmbientMarking) (ha : P.Aligns Q e x) {u : W → Points A'.E.torus.R.T}
    (hu : ∀ w, Q.IsWeilDifference U x w (u w)) (v : Multiplicative (Adelic.X A'.E.torus.R.V)) :
    Continuous fun w => pull A'.E.torus.image (u w) v := by
  have : SigmaCompactSpace (ComplexGL B.n) := sigmaCompact_gl _
  have he (w : W) : ∃ a, (w,a) ∈ Q.liftSpace U x := by
    obtain ⟨g,h,hg,hh,ha',hu'⟩ := hu w
    exact ⟨(g,h),hg,hh,ha',_,hu'⟩
  let a := fun w => pull A'.E.torus.image (u w)
  obtain ⟨w,hw⟩ := continuousAt_of_closed_lifts (Q.closed_liftSpace hQ) he
    (f := fun w v => a w v) (continuous_pi (P.lifts_continuous Q hQ ha hu))
  exact continuous_of_cocycle Q.projection a (P.restrict_cocycle Q hQ ha hu) hw v

theorem continuous_relative_cycle [IsTopologicalGroup W] [BaireSpace W]
    (hQ : Q.AmbientMarking) (hx : x ∈ B.dual) (ha : P.Aligns Q e x)
    {d : Points A'.E.torus.R.T} {u : W → Points A'.E.torus.R.T}
    (hd : Q.fullMark d = x * U.s * x⁻¹ * V.s⁻¹) (hu : ∀ w, Q.IsWeilDifference U x w (u w)) :
    (weilComplex Q.projection (A'.E.torus.R.r ≫ A'.E.torus.R.v)).IsCycle
      (relativePair A'.E.torus d u) :=
  P.relative_cycle Q hQ hx ha hd hu (P.continuous_restriction Q hQ ha hu)

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
