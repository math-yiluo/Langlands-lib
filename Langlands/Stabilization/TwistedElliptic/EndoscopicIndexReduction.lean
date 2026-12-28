import Langlands.Stabilization.TwistedElliptic.AdmissibleTripleReduction
import Langlands.Stabilization.TwistedElliptic.EndoscopicComponentTransport

/-! # Identifying rational components by normalizer representatives -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global GaloisH1

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The stable centralizer criterion for a torus normalizer in the twisted centralizer,
using the Weyl action on the coinvariant torus. -/
def AdmissibleTriple.CentralWeylCriterionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} (_hG : IsConnectedReductive G) {θ : G ≅ G}
    {D : TwistedInnerForm θ L} (U : AdmissibleTriple D) (x : Geom L.group)
    (w : MulAut U.A.I.T.Target),
    (geomChart L.twist).conj x U.pair.base.point = U.pair.base.point →
    U.A.I.T.Carries U.A.I.T x w →
    (x ∈ L.I U.pair.base.point ↔ w ∈ U.A.centralWeyl U.c)

namespace ComponentCount

/-- A relation on representatives identifying the left cosets of `K` with the right
cosets of `I` meeting `P`. In the applications `w` acts through the inverse of `x`. -/
theorem quotientEquivClasses {W H : Type*} [Group W] [Group H] (K : Subgroup W)
    (I : Subgroup H) (P : H → Prop) (R : W → H → Prop)
    (lift : ∀ w, ∃ x, P x ∧ R w x)
    (cover : ∀ y, P y → ∃ w x, P x ∧ R w x ∧ x * y⁻¹ ∈ I)
    (compare : ∀ w v x y, P x → R w x → P y → R v y → (x * y⁻¹ ∈ I ↔ w⁻¹ * v ∈ K)) :
    Nonempty ((W ⧸ K) ≃ Classes I P) := by
  choose f hp hr using lift
  let g : W → Classes I P := fun w => ⟨Quotient.mk _ (f w), f w, hp w, rfl⟩
  have eq (w v : W) : g w = g v ↔ (QuotientGroup.mk w : W ⧸ K) = QuotientGroup.mk v := by
    rw [Subtype.ext_iff, eq_comm, QuotientGroup.eq]
    change Quotient.mk (QuotientGroup.rightRel I) (f v) = Quotient.mk _ (f w) ↔ _
    rw [Quotient.eq, QuotientGroup.rightRel_apply]
    exact compare w v _ _ (hp w) (hr w) (hp v) (hr v)
  let h : W ⧸ K → Classes I P := Quotient.lift g (fun w v hv => (eq w v).mpr (Quotient.sound hv))
  refine ⟨Equiv.ofBijective h ⟨?_, ?_⟩⟩
  · intro a b
    induction a using Quotient.inductionOn with
    | _ w =>
      induction b using Quotient.inductionOn with
      | _ v => exact (eq w v).mp
  · rintro ⟨_, y, hy, rfl⟩
    obtain ⟨w,x,hx,hR,hxy⟩ := cover y hy
    refine ⟨QuotientGroup.mk w, Subtype.ext ?_⟩
    have hfx := (compare w w _ x (hp w) (hr w) hx hR).mpr (by simp)
    apply Eq.symm
    apply Quotient.sound
    apply (QuotientGroup.rightRel_apply (s := I)).mpr
    simpa only [mul_assoc, inv_mul_cancel_left] using I.mul_mem hfx hxy

end ComponentCount

namespace AdmissibleTriple

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}

private theorem fixes_conorm (ha : AmbientToriStatement.{u}) (U : AdmissibleTriple D)
    {x : Geom L.group} {w : MulAut U.A.I.T.Target}
    (hq : (geomChart L.twist).conj x U.pair.base.point = U.pair.base.point)
    (hx : U.A.I.T.Carries U.A.I.T x⁻¹ w) : w U.c = U.c := by
  obtain ⟨b, hb⟩ := (ha U.A.I.T U.A.I.T U.A.geometric U.A.geometric).2 x⁻¹ w hx
  obtain ⟨s, hs, hsc⟩ := (hx.incl_mul b).represents U.represents
  obtain ⟨t, ht, htc⟩ : U.A.I.T.Represents U.pair.base.point U.c := U.represents
  rw [← hsc, ← htc]
  refine (U.A.I.T.conorm_eq_iff U.A.geometric s t).mpr ⟨b, ?_⟩
  change (U.A.I.T.incl b)⁻¹ * U.A.I.T.incl s * geomAut L.twist (U.A.I.T.incl b) = _
  change x⁻¹ * U.pair.base.point * geomAut L.twist x = U.pair.base.point at hq
  rw [hs, ht]
  nth_rw 2 [← hb]
  rw [map_mul, map_inv]
  calc
    _ = x⁻¹ * U.pair.base.point * geomAut L.twist x := by group
    _ = _ := hq

variable (hG : IsConnectedReductive G) (hp : SpecialPairsStatement.{u})
  (hi : SpecialIndexStatement.{u}) (hr : EndoscopicRestrictionStatement.{u})
  (ht : EndoscopicTransportStatement.{u}) (hw : EndoscopicWeylStatement.{u})
  (hc : PreCharacterStatement.{u}) (ha : AmbientToriStatement.{u})
  (hm : MarkedTorusStatement.{u}) (hy : WeylComparisonStatement.{u})
  (hn : TransportNaturalityStatement.{u}) (hk : CentralWeylCriterionStatement.{u})

private theorem point_eq (U : AdmissibleTriple D) {x : Geom L.group}
    (hx : U.pair.Carries U.pair x) :
    (geomChart L.twist).conj x U.pair.base.point = U.pair.base.point := by
  obtain ⟨_, h, _⟩ := hx
  exact h.1.1

include hG hp hr ht ha hy hn in
set_option maxHeartbeats 1500000 in
/-- Every automorphism in the stabilizer admits a simultaneous representative on
both the torus and the special pair. This also treats the subgroup closure in `autAt`. -/
theorem lift_autAt (U : AdmissibleTriple D) (w : U.A.autAt U.c) :
    ∃ x, U.pair.Carries U.pair x ∧ U.A.I.T.Carries U.A.I.T x⁻¹ w.val.val := by
  let S : Subgroup U.A.Aut := {
    carrier := {v | ∃ x, U.pair.Carries U.pair x ∧ U.A.I.T.Carries U.A.I.T x⁻¹ v.val}
    one_mem' := ⟨1, AdmissiblePair.carries_one hG hp U.pair, by
      rw [inv_one]; exact U.A.I.T.carries_one⟩
    mul_mem' := by
      rintro u v ⟨x,hx,hxu⟩ ⟨y,hy',hyv⟩
      exact ⟨y*x, AdmissiblePair.carries_mul hG hp hy' hx, by rw [mul_inv_rev]; exact hyv.trans hxu⟩
    inv_mem' := by
      rintro u ⟨x,hx,hxu⟩
      exact ⟨x⁻¹, AdmissiblePair.carries_inv hG hp hx, hxu.symm⟩ }
  have le : U.A.autAt U.c ≤ S := by
    apply (Subgroup.closure_le _).mpr
    intro v hv
    obtain ⟨he,hd⟩ := (show U.A.Fixes U.c v from hv)
    have hv' := (U.A.mem_aut ht v.val).mp v.property
    obtain ⟨x₀,hx₀⟩ := hv'.geometric
    obtain ⟨x,hq,hx⟩ := conj_of_conorm ha U U v.val x₀ hx₀ he
    have hid := (hy hG U U x v.val hx).2 hv' hq hd
    obtain ⟨C',hC'⟩ := ((hp hG D U.pair.base).2 U.pair.base x).1 hid
    obtain ⟨C,hC,hχ⟩ := hv'
    exact ⟨x, ⟨C', hC', pair_character hG hr hn U U x v.val C' C hC' hx hC hχ⟩, hx⟩
  exact le w.property

include hG hp hr ht ha hy hn in
/-- The defining conditions hold on the entire stabilizer of an admissible triple. -/
theorem fixes_autAt (U : AdmissibleTriple D) (w : U.A.autAt U.c) : U.A.Fixes U.c w.val := by
  obtain ⟨x,hp',hx⟩ := lift_autAt hG hp hr ht ha hy hn U w
  exact ⟨fixes_conorm ha U (point_eq U hp') hx, ((hy hG U U x _ hx).1 hp').2⟩

include hG hr ht hw hc ha hy hn in
set_option maxHeartbeats 1500000 in
private theorem autAt_of_pair (U : AdmissibleTriple D) {x : Geom L.group}
    {w : MulAut U.A.I.T.Target} (hp' : U.pair.Carries U.pair x)
    (hx : U.A.I.T.Carries U.A.I.T x⁻¹ w) :
    ∃ v : U.A.autAt U.c, v.val.val = w := by
  obtain ⟨hR,hd⟩ := (hy hG U U x w hx).1 hp'
  have hRel : U.A.I.Related U.A.I w :=
    ⟨⟨_,hx⟩, hR, fun σ => EllipticEndoscopy.centralWeyl_le hw U.A U.c (hd σ)⟩
  obtain ⟨C, hC⟩ := ((ht U.A.I U.A.good).2 U.A.I U.A.good).1 w hRel
  have hfix := fixes_conorm ha U (point_eq U hp') hx
  obtain ⟨C',hC',hev⟩ := hp'
  have hA : U.A.Carries U.A w := ⟨C, ⟨hRel,hC⟩,
    endoscopic_character hG hr hn hc U U x w C' C hC' hx ⟨hRel,hC⟩ hev⟩
  let v : U.A.Aut := ⟨w, (U.A.mem_aut ht w).mpr hA⟩
  have hv : U.A.Fixes U.c v := ⟨hfix,hd⟩
  exact ⟨⟨v, Subgroup.subset_closure hv⟩, rfl⟩

include hG hp hi hr ht hw hc ha hy hn hk in
set_option maxHeartbeats 2000000 in
/-- The automorphisms at the conorm modulo the stable Weyl subgroup parametrize
precisely the rational components fixing the special character. -/
theorem pair_components (U : AdmissibleTriple D) :
    Nonempty ((U.A.autAt U.c ⧸ U.centralAt) ≃ U.pair.base.Fix U.pair.character) := by
  refine ComponentCount.quotientEquivClasses U.centralAt (L.I U.pair.base.point)
    (U.pair.Carries U.pair) (fun w x => U.A.I.T.Carries U.A.I.T x⁻¹ w.val.val)
    (lift_autAt hG hp hr ht ha hy hn U) ?_ ?_
  · intro y hpy
    have hpy' := AdmissiblePair.carries_inv hG hp hpy
    obtain ⟨g,hg,w,hT⟩ := (ha U.A.I.T U.A.I.T U.A.geometric U.A.geometric).1 _ _ y⁻¹
      U.alignment.contains U.alignment.contains (point_eq U hpy')
    have hpg : U.pair.Carries U.pair g := ⟨_,(hi hG D U.pair.base).2.1 g hg,fun _ => rfl⟩
    have hpx := AdmissiblePair.carries_inv hG hp (AdmissiblePair.carries_mul hG hp hpy' hpg)
    obtain ⟨v,hv⟩ := autAt_of_pair hG hr ht hw hc ha hy hn U hpx hT.symm
    refine ⟨v, _, hpx, by rw [hv]; exact hT.symm, ?_⟩
    rw [mul_inv_rev, inv_inv, mul_inv_cancel_right]
    exact Subgroup.inv_mem _ hg
  · intro w v x y hpx hx hpy hy'
    have hxy := AdmissiblePair.carries_mul hG hp hpx (AdmissiblePair.carries_inv hG hp hpy)
    have hT := hy'.trans hx.symm
    rw [inv_inv] at hT
    exact hk hG U (x * y⁻¹) (w.val.val⁻¹ * v.val.val) (point_eq U hxy) hT

private theorem acts_div (A : EllipticEndoscopy L) {x y : Geom A.M.group}
    {w v : MulAut A.I.T.Target} (hx : A.H.Acts x w) (hy : A.H.Acts y v) :
    A.H.Acts (x * y⁻¹) (w * v⁻¹) := by
  intro a
  change x * y⁻¹ * A.M.incl a * (x * y⁻¹)⁻¹ = A.M.incl (w (v.symm a))
  have h : y * A.M.incl (v.symm a) * y⁻¹ = A.M.incl (v (v.symm a)) := hy _
  rw [v.apply_symm_apply] at h
  have k : x * A.M.incl (v.symm a) * x⁻¹ = A.M.incl (w (v.symm a)) := hx _
  rw [← k]
  conv_lhs => rw [← h]
  group

private theorem acts_discrepancy (A : EllipticEndoscopy L) {x : Geom A.M.group}
    {w : MulAut A.I.T.Target} (hx : A.H.Acts x w) (σ : Gal F) :
    A.H.Acts (x * (σ • x)⁻¹) (A.I.discrepancy A.I w σ) := by
  intro a
  let b := w.symm (σ⁻¹ • a)
  have h : x * A.M.incl b * x⁻¹ = A.M.incl (σ⁻¹ • a) := by
    exact (hx b).trans (congrArg A.M.incl (w.apply_symm_apply _))
  have k := congrArg (fun z => σ • z) h
  rw [smul_mul', smul_mul', smul_inv', ← A.M.incl_smul, ← A.M.incl_smul,
    smul_inv_smul] at k
  change x * (σ • x)⁻¹ * A.M.incl a * (x * (σ • x)⁻¹)⁻¹ = A.M.incl (w (σ • b))
  have e : x * A.M.incl (σ • b) * x⁻¹ = A.M.incl (w (σ • b)) := hx _
  rw [← k, ← e]
  group

include hm in
private theorem stable_iff_weyl (U : AdmissibleTriple D) {x : Geom U.A.M.group}
    {w : MulAut U.A.I.T.Target} (hx : U.A.H.Acts x w) :
    x ∈ U.A.stableGroup U.point.val ↔ w ∈ U.A.centralWeyl U.c := by
  refine ⟨fun h => ⟨x,h,hx⟩, ?_⟩
  rintro ⟨z,hz,he⟩
  have h : ∀ a, x * z⁻¹ * U.A.M.incl a * (x * z⁻¹)⁻¹ = U.A.M.incl a := by
    have k := acts_div U.A hx (show U.A.H.Acts z w from he)
    rw [mul_inv_cancel] at k
    exact k
  obtain ⟨a,ha'⟩ := (hm U.A).1 _ h
  have hmem : x * z⁻¹ ∈ U.A.stableGroup (U.A.M.incl U.c) := by
    rw [← ha']; exact (hm U.A).2.1 _ _
  have hx' := Subgroup.mul_mem _ hmem hz
  rw [inv_mul_cancel_right] at hx'
  exact hx'

include hm in
private theorem rational_iff_fixes (U : AdmissibleTriple D) {x : Geom U.A.M.group}
    {w : U.A.Aut} (hx : U.A.H.Acts x w.val) :
    (x⁻¹ * U.point.val * x = U.point.val ∧
      ∀ σ : Gal F, x * (σ • x)⁻¹ ∈ U.A.stableGroup U.point.val) ↔ U.A.Fixes U.c w := by
  have h : x * U.point.val * x⁻¹ = U.A.M.incl (w.val U.c) := hx U.c
  refine and_congr ?_ (forall_congr' fun σ =>
    stable_iff_weyl hm U (acts_discrepancy U.A hx σ))
  constructor
  · intro he
    apply U.A.M.incl_injective
    rw [← h]
    change _ = U.point.val
    conv_lhs => rw [← he]
    group
  · intro he
    rw [he] at h
    change x * U.point.val * x⁻¹ = U.point.val at h
    conv_lhs => rw [← h]
    group

include hm in
private theorem stable_smul (U : AdmissibleTriple D) {h : Geom U.A.M.group}
    (hh : h ∈ U.A.stableGroup U.point.val) (σ : Gal F) : σ • h ∈ U.A.stableGroup U.point.val := by
  have e : σ • U.point.val = U.A.M.z D σ * U.point.val := by
    have k := U.point.property σ
    change (U.A.M.z D σ)⁻¹ * (σ • U.point.val) = U.point.val at k
    exact inv_mul_eq_iff_eq_mul.mp k
  have hs := (hm U.A).2.2.2.1 σ _ h hh
  rwa [e, (hm U.A).2.2.2.2.1 _ _ (U.A.M.z_central D σ)] at hs

include hm in
private theorem rational_mul (U : AdmissibleTriple D) {h y : Geom U.A.M.group}
    (hh : h ∈ U.A.stableGroup U.point.val) (hy : y⁻¹ * U.point.val * y = U.point.val)
    (hrat : ∀ σ : Gal F, y * (σ • y)⁻¹ ∈ U.A.stableGroup U.point.val) :
    (h * y)⁻¹ * U.point.val * (h * y) = U.point.val ∧
      ∀ σ : Gal F, h * y * (σ • (h * y))⁻¹ ∈ U.A.stableGroup U.point.val := by
  constructor
  · have hc := (hm U.A).2.2.1 _ _ hh
    rw [mul_inv_rev, mul_assoc, ← mul_assoc U.point.val, ← hc, mul_assoc h,
      mul_assoc y⁻¹, inv_mul_cancel_left, ← mul_assoc]
    exact hy
  · intro σ
    rw [smul_mul', mul_inv_rev, ← mul_assoc, mul_assoc h y]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hh (hrat σ))
      (Subgroup.inv_mem _ (stable_smul hm U hh σ))

include hG hp hr ht hw ha hm hy hn in
set_option maxHeartbeats 2200000 in
/-- Inner automorphisms at the conorm modulo the stable Weyl subgroup parametrize
the Galois-fixed components of the endoscopic centralizer. -/
theorem inner_components (U : AdmissibleTriple D) :
    Nonempty ((U.innerAt ⧸ U.centralAt.subgroupOf U.innerAt) ≃ U.A.Components U.point.val) := by
  have realize := ((hw U.A.I.T U.A.geometric U.A.orbits).2 U.A.D.κ U.A.system).2.2 U.A.H
  refine ComponentCount.quotientEquivClasses (U.centralAt.subgroupOf U.innerAt)
    (U.A.stableGroup U.point.val) (fun y => y⁻¹ * U.point.val * y = U.point.val ∧
      ∀ σ : Gal F, y * (σ • y)⁻¹ ∈ U.A.stableGroup U.point.val)
    (fun w x => U.A.H.Acts x w.val.val.val⁻¹) ?_ ?_ ?_
  · intro w
    obtain ⟨x,hx⟩ := (realize w.val.val.val⁻¹).mp (U.A.I.Weyl.inv_mem w.property)
    exact ⟨x, (rational_iff_fixes hm U (w := w.val.val⁻¹) hx).mpr
      (fixes_autAt hG hp hr ht ha hy hn U w.val⁻¹), hx⟩
  · rintro y ⟨hy,hrat⟩
    have hy' : y * U.point.val * y⁻¹ = U.point.val := by
      conv_lhs => rw [← hy]
      group
    obtain ⟨h,hh,r,hr'⟩ := (hm U.A).2.2.2.2.2 U.c U.c y hy'
    have hx := rational_mul hm U hh hy hrat
    have hrw : r ∈ U.A.I.Weyl := (realize r).mpr ⟨_,hr'⟩
    let v : U.A.Aut := ⟨r, U.A.weyl_le ht hrw⟩
    have hv := (rational_iff_fixes hm U (w := v) hr').mp hx
    let w : U.innerAt := ⟨⟨v, Subgroup.subset_closure hv⟩, hrw⟩
    refine ⟨w⁻¹, h * y, hx, ?_, ?_⟩
    · change U.A.H.Acts (h * y) (r⁻¹)⁻¹
      rw [inv_inv]
      exact hr'
    · rw [mul_inv_cancel_right]
      exact hh
  · intro w v x y _ hx _ hy'
    have hxy := acts_div U.A hx hy'
    rw [inv_inv] at hxy
    exact stable_iff_weyl hm U hxy

end AdmissibleTriple

/-- Reduction of the component identifications to the transport and normalizer results. -/
theorem endoscopicIndex_of_inputs (hp : SpecialPairsStatement.{u})
    (hi : SpecialIndexStatement.{u}) (hr : EndoscopicRestrictionStatement.{u})
    (ht : EndoscopicTransportStatement.{u}) (hw : EndoscopicWeylStatement.{u})
    (hc : PreCharacterStatement.{u}) (ha : AmbientToriStatement.{u})
    (hm : AdmissibleTriple.MarkedTorusStatement.{u}) (hy : AdmissibleTriple.WeylComparisonStatement.{u})
    (hn : TransportNaturalityStatement.{u}) (hk : AdmissibleTriple.CentralWeylCriterionStatement.{u}) :
    EndoscopicIndexStatement.{u} := by
  intro F _ _ G hG θ L D
  refine ⟨fun U => ⟨U.centralAt_le hw, U.pair_components hG hp hi hr ht hw hc ha hy hn hk,
    U.inner_components hG hp hr ht hw ha hm hy hn⟩, fun A p => ?_⟩
  exact ⟨fun _ h => A.components_stable h, fun B e => A.components_iso B e p.val⟩

end Langlands.Stabilization.TwistedElliptic
