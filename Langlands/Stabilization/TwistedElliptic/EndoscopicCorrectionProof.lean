import Langlands.Stabilization.TwistedElliptic.EndoscopicCorrectionHelpers
import Langlands.Stabilization.TwistedElliptic.EndoscopicTransportReduction
import Langlands.Stabilization.TwistedElliptic.FixedTorusGenerationProof
import Langlands.Stabilization.TwistedElliptic.MarkedLattice
import Langlands.Stabilization.TwistedElliptic.FixedTateGeometry
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylProof
import Langlands.GroupScheme.Reductive.RootDatumWeylProof
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.Endoscopy.Data.CorootRestriction

/-! # Correcting the Galois discrepancy of an endoscopic lift -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot TorusResolution Adelic EndoscopicTorus
open FixedTate (at_comp at_add at_base conjugate conjugate_at step split)
open MarkedIndex

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {S U : CommGroupScheme (Spec (CommRingCat.of F))} {I J : PreIndex L}

namespace WeylCorrection

variable {T : EndoscopicTorus L}

omit [NumberField F] in
theorem at_zero (x : Geom S.toGrp) :
    atGeom (CommGroupScheme.groupHom (0 : geometric S ⟶ geometric U)) x = 1 := by
  rw [show (0 : geometric S ⟶ geometric U) = 0 - 0 from (sub_self _).symm,
    PreIndex.atGeom_groupHom_sub]
  exact div_self' _

/-- A displacement trivial on the inverse image of the ambient centre. -/
def CentralZero (T : EndoscopicTorus L) (D : geometric T.R.T ⟶ geometric S) : Prop :=
  ∀ x, IsCentralPoint (T.incl x) → atGeom (CommGroupScheme.groupHom D) x = 1

omit [NumberField F] in
theorem root_zero (a : T.Root) (y : X S) : CentralZero T (a.α ≫ y) := by
  intro x hx
  obtain ⟨p,rfl⟩ := (geomEquiv T.R.T.toGrp).surjective x
  have hp : GeometricRoot.value a.α (geomEquiv T.R.T.toGrp p) =
      GeometricRoot.value a.α (geomEquiv T.R.T.toGrp 1) := by
    rw [map_one, show GeometricRoot.value a.α 1 = 1 from map_one (evHom a.α)]
    exact (centralRootKernel L.quasiSplit.isConnectedReductive (S := T.R.T) T.R.t T.R.maxT
      (geomEquiv T.R.T.toGrp p)).mp hx (a.α, a.dual ≫ geomTorusMap T.R.r) a.actual
  unfold GeometricRoot.value at hp
  rw [symm_geomEquiv, symm_geomEquiv, Lie.characterValue_eq_globalUnits,
    Lie.characterValue_eq_globalUnits] at hp
  have h := (Gm.pointsEquiv _ _).injective (Units.map_injective
    (Scheme.ΓSpecIso (CommRingCat.of (AlgebraicClosure F))).commRingCatIsoToRingEquiv.injective hp)
  have hα : p ≫ (CommGroupScheme.groupHom a.α).hom.hom = 1 := by
    have he : p ≫ (CommGroupScheme.groupHom a.α).hom.hom =
        (1 : rationalPoints (overClosure T.R.T.toGrp)) ≫ (CommGroupScheme.groupHom a.α).hom.hom := by
      apply Over.OverMorphism.ext
      simpa only [Over.comp_left, GaloisPointComparison.rationalCoeffEquiv_left] using
        congrArg Over.Hom.left h
    rw [he, MonObj.one_comp]
  unfold atGeom
  rw [MulEquiv.symm_apply_apply, rationalPoints.map_apply]
  change geomEquiv _ (p ≫ (CommGroupScheme.groupHom a.α).hom.hom ≫
    (CommGroupScheme.groupHom y).hom.hom) = 1
  rw [← Category.assoc, hα, MonObj.one_comp, map_one]

open WeylPoints in
/-- Lift the displacement of an ambient Weyl element using the lifted absolute coroots. -/
theorem ambient_aux (g : T.Geom) {w : RootPairing.Aut g.P} (hw : w ∈ g.P.weylGroup) :
    ∃ (τ : geometric T.R.T ≅ geometric T.R.T) (D : geometric T.R.T ⟶ geometric T.R.Tsc),
      characterAut τ = RootPairing.Equiv.weightHom g.P w ∧
      CentralZero T D ∧ τ.hom - 𝟙 _ = D ≫ geomTorusMap T.R.r := by
  induction hw using RootPairing.weylGroup.induction with
  | mem j =>
    obtain ⟨a,rfl⟩ := g.exists_root j
    refine ⟨latticeReflectionIso _ _ (show latticePairing (geometric T.R.T)
      (g.P.root (g.idx a)) (g.P.coroot (g.idx a)) = 2 by
        rw [← g.toLinearMap_eq]; exact g.P.root_coroot_two _),
      a.α ≫ (-a.dual), ?_, root_zero _ _, ?_⟩
    · rw [characterAut_reflectionIso g.P g.toLinearMap_eq, RootPairing.Equiv.weightHom_apply,
        RootPairing.Equiv.reflection_weightEquiv]
    · rw [latticeReflectionIso_hom, g.root_idx, g.coroot_idx, Category.assoc,
        Preadditive.neg_comp, Preadditive.comp_neg]
      abel
  | one =>
    refine ⟨Iso.refl _, 0, ?_, fun x _ => at_zero x, ?_⟩
    · rw [characterAut_refl, map_one]
    · simp
  | mul x y _ _ hx hy =>
    obtain ⟨σ,D,hσ,hD,hd⟩ := hx
    obtain ⟨τ,E,hτ,hE,he⟩ := hy
    refine ⟨τ ≪≫ σ, E + τ.hom ≫ D, ?_, ?_, ?_⟩
    · rw [characterAut_trans, hσ, hτ, map_mul]
    · intro z hz
      have h := congrArg (fun f => atGeom (CommGroupScheme.groupHom f) z) he
      rw [PreIndex.atGeom_groupHom_sub, GeometricRoot.atGeom_id, at_comp, hE z hz, at_base, map_one,
        div_eq_one] at h
      rw [at_add, hE z hz, at_comp, h, hD z hz, one_mul]
    · rw [Iso.trans_hom, Preadditive.add_comp, Category.assoc, ← hd, ← he,
        Preadditive.comp_sub, Category.comp_id]
      abel

/-- An automorphism carried by ambient conjugation has a central-trivial displacement
through the simply connected cover. -/
theorem ambient (hT : T.Geometric) (t : geometric T.R.T ⟶ geometric T.R.T)
    {n : Geom L.group} {r : MulAut T.Target} (hc : T.Carries T n r)
    (ht : ∀ z, T.incl (atGeom (CommGroupScheme.groupHom t) z) = n * T.incl z * n⁻¹) :
    ∃ D : geometric T.R.T ⟶ geometric T.R.Tsc,
      CentralZero T D ∧ t - 𝟙 _ = D ≫ geomTorusMap T.R.r := by
  have hG := L.quasiSplit.isConnectedReductive.baseChange_toAlgebraicClosure
  have := hG.isAffineHom
  have := hG.smooth
  have : IsClosedImmersion T.geomT.hom.hom.left := T.geom_maximal.2.1
  obtain ⟨g⟩ := T.nonempty_geom
  let := g.fintype
  have hW := (Langlands.GroupScheme.weylGroup (AlgebraicClosure F) _ hG
    (geometric T.R.T) T.geom_split T.geomT T.geom_maximal g.J g.P g.isRootDatum).1
  let p : normalizerPoints T.geomT := ⟨_, hc.mem_normalizerPoints⟩
  have hp : weylAction T.geomT p ∈ weylImage T.geomT := ⟨p,rfl⟩
  rw [hW] at hp
  obtain ⟨w,hw,hwp⟩ := hp
  obtain ⟨τ,D,hτ,hD,hd⟩ := ambient_aux g hw
  have hτp : τ = normalizingAut T.geomT p :=
    WeylPoints.characterAut_injective T.geom_split (hτ.trans hwp)
  have he : t = τ.hom := by
    rw [hτp]
    apply WeylPoints.hom_ext_atGeom T.geom_split T.geom_split
    intro z
    apply hT.1
    rw [ht]
    have h := WeylPoints.conj_onPoints_of_isNormalizingPoint T.R.t
      ((geomEquiv L.group).symm n) _ (isNormalizingPoint_normalizingAut T.geomT p) z
    rw [MulEquiv.apply_symm_apply] at h
    exact h
  exact ⟨D,hD,he.symm ▸ hd⟩

omit [NumberField F] in
/-- For a long restricted root, use a root with half its restriction and the doubled
norm coroot. This keeps the product unchanged on the fixed cocharacters. -/
theorem pre_lift (a : I.T.OrbitRoot) (ha : a.value I.κ = a.toRoot.sign) :
    ∃ (b : I.T.Root) (y : X I.P.A), ∀ ν : X I.T.Usc,
      latticePairing (geometric I.T.Usc) b.restricted ν • (y ≫ geomTorusMap I.P.i) =
      latticePairing (geometric I.T.Usc) a.toRoot.restricted ν • a.normCoroot := by
  classical
  unfold Root.sign at ha
  split at ha
  · rename_i hl
    have h : a.normCoroot + a.normCoroot ∈ I.T.preLattice I.κ :=
      Submodule.subset_span (s := I.T.preCoroots I.κ) ⟨a, Or.inr ⟨ha, Or.inr hl,rfl⟩⟩
    obtain ⟨y,hy⟩ := (I.P.image _).mp h
    obtain ⟨b,hb⟩ := hl
    refine ⟨b,y,fun ν => ?_⟩
    rw [hy, ← hb, map_add, LinearMap.add_apply, add_smul, smul_add]
  · have h : a.normCoroot ∈ I.T.preLattice I.κ :=
      Submodule.subset_span (s := I.T.preCoroots I.κ) ⟨a, Or.inl ⟨ha,rfl⟩⟩
    obtain ⟨y,hy⟩ := (I.P.image _).mp h
    exact ⟨a.toRoot,y,fun ν => by rw [hy]⟩

/-- A simultaneous lift of the displacement on all fixed cocharacters. -/
def Realizes (I : PreIndex L) (e : geometric I.T.coinv ⟶ geometric I.T.coinv) : Prop :=
  ∃ Z : geometric I.T.R.T ⟶ geometric I.P.A, CentralZero I.T Z ∧ ∀ ν : X I.T.Usc,
    MarkedIndex.push I.T (ν + (toTorusX ν ≫ Z ≫ geomTorusMap I.P.i)) = MarkedIndex.push I.T ν ≫ e

omit [NumberField F] in
theorem realizes_reflection {p : Ch I.T.coinv × X I.T.coinv} (hp : p ∈ I.T.endoPairs I.κ) :
    Realizes I (PreIndex.reflHom p) := by
  obtain ⟨a,ha,rfl⟩ := hp
  obtain ⟨b,y,hy⟩ := pre_lift a ha
  refine ⟨b.α ≫ (-(a.toRoot.scale • y)), root_zero _ _, fun ν => ?_⟩
  let n := latticePairing (geometric I.T.Usc) a.toRoot.restricted ν
  have hb : toTorusX ν ≫ b.α =
      latticePairing (geometric I.T.Usc) b.restricted ν • 𝟙 _ := by
    rw [eq_gmEndEquiv_zsmul _ (toTorusX ν ≫ b.α)]
    change _ = latticePairing (geometric I.T.Usc) (resCh b.α) ν • 𝟙 _
    rw [pairing_resCh]
    rfl
  have he : toTorusX ν ≫ (b.α ≫ (-(a.toRoot.scale • y))) ≫ geomTorusMap I.P.i =
      -(a.toRoot.scale • n • a.normCoroot) := by
    rw [← Category.assoc, ← Category.assoc, hb, Preadditive.comp_neg,
      Preadditive.comp_nsmul, Preadditive.zsmul_comp, Category.id_comp, Preadditive.neg_comp,
      Preadditive.nsmul_comp, Preadditive.zsmul_comp, hy]
  rw [he, ← sub_eq_add_neg, PreIndex.cochar_comp_reflHom, map_sub, map_nsmul, map_zsmul,
    push_normCoroot]
  unfold OrbitRoot.endoPair
  dsimp only
  rw [map_nsmul, LinearMap.smul_apply, pairing_normRoot, nsmul_eq_mul, ← natCast_zsmul,
    ← natCast_zsmul, ← mul_smul, ← mul_smul]
  dsimp [n]
  rw [mul_assoc, mul_comm (latticePairing (geometric I.T.Usc) a.toRoot.restricted ν)]

omit [NumberField F] in
theorem Realizes.comp {e f : geometric I.T.coinv ⟶ geometric I.T.coinv}
    (he : Realizes I e) (hf : Realizes I f) : Realizes I (e ≫ f) := by
  obtain ⟨Z,hZ,h⟩ := he
  obtain ⟨Y,hY,k⟩ := hf
  let d := geomTorusMap I.T.j ≫ geomTorusMap I.T.R.r
  let t := 𝟙 _ + Z ≫ geomTorusMap I.P.i ≫ d
  refine ⟨Z + t ≫ Y, ?_, fun ν => ?_⟩
  · intro z hz
    have ht : atGeom (CommGroupScheme.groupHom t) z = z := by
      unfold t
      rw [at_add, GeometricRoot.atGeom_id, at_comp, hZ z hz]
      simp [atGeom]
    rw [at_add, hZ z hz, at_comp, ht, hY z hz, one_mul]
  · let ξ := ν + (toTorusX ν ≫ Z ≫ geomTorusMap I.P.i)
    have ht : toTorusX ξ = toTorusX ν ≫ t := by
      change (ν + _) ≫ d = _
      rw [Preadditive.add_comp, Preadditive.comp_add, Category.comp_id, Category.assoc,
        Category.assoc]
      rfl
    have hk := k ξ
    rw [ht, show MarkedIndex.push I.T ξ = _ from h ν, Category.assoc] at hk
    rw [Preadditive.add_comp, Preadditive.comp_add, ← add_assoc]
    simpa only [Category.assoc] using hk

def realizable (I : PreIndex L) : Subgroup (MulAut I.T.Target) where
  carrier := {w | ∃ e : geometric I.T.coinv ≅ geometric I.T.coinv,
    (∀ a, atGeom (CommGroupScheme.groupHom e.hom) a = w a) ∧ Realizes I e.hom ∧ Realizes I e.inv}
  one_mem' := by
    have h : Realizes I (𝟙 _) := ⟨0, fun x _ => at_zero x, fun ν => by simp⟩
    exact ⟨Iso.refl _, fun a => GeometricRoot.atGeom_id a, h, h⟩
  mul_mem' := by
    rintro a b ⟨e,he,he₁,he₂⟩ ⟨d,hd,hd₁,hd₂⟩
    refine ⟨d ≪≫ e,fun z => ?_,hd₁.comp he₁,he₂.comp hd₂⟩
    rw [Iso.trans_hom, at_comp, hd, he]
    rfl
  inv_mem' := by
    rintro a ⟨e,he,he₁,he₂⟩
    exact ⟨e.symm,PreIndex.atGeom_inv (I := I) (J := I) (w := a) (e := e) he,he₂,he₁⟩

omit [NumberField F] in
theorem weyl_realizable (hI : I.Good) : I.Weyl ≤ realizable I := by
  apply (Subgroup.closure_le _).mpr
  rintro w ⟨p,hp,hw⟩
  refine ⟨PreIndex.reflIso p (PreIndex.pairing_two hI.2.2.2.1 hp), fun a => ?_,
    realizes_reflection hp, realizes_reflection hp⟩
  rw [hw a]
  exact PreIndex.atGeom_reflHom p a

/-- A map trivial on the centre and on the fixed covering torus is trivial on the entire
geometric kernel of the quotient, including its component group. -/
theorem fixed_zero (hT : T.Geometric) {f : geometric T.R.T ⟶ geometric S}
    (hc : CentralZero T f) (hj : (geomTorusMap T.j ≫ geomTorusMap T.R.r) ≫ f = 0)
    (z : T.Points) (hz : onPoints T.R.v z = 1) : atGeom (CommGroupScheme.groupHom f) z = 1 := by
  have he := hT.2.2.2.2.2.2 z
  rw [hz, map_one, ← div_eq_mul_inv, eq_comm, div_eq_one] at he
  have hfix : (T.incl z) ≫ L.twist.hom.hom.hom = T.incl z := by
    change L.group.affinePointsTarget L.twist.hom _ (T.incl z) = T.incl z
    rw [← InnerFormTransport.geomAut_apply]
    rw [← hT.2.2.1, ← he]
  obtain ⟨x,hx⟩ := (T.fixed _ (T.incl z)).mpr ⟨⟨z,rfl⟩,hfix⟩
  change onPoints T.i x = T.incl z at hx
  obtain ⟨y,hy⟩ := fixedTorusGeneration T x
  rw [hx, StableIndexCount.onPoints_comp, StableIndexCount.onPoints_comp,
    EndoscopicTorus.incl, ← div_eq_mul_inv, ← map_div] at hy
  have hf := hc _ hy
  have h : atGeom (CommGroupScheme.groupHom f) (onPoints T.R.r (onPoints T.j y)) = 1 := by
    rw [← at_base, ← at_base, ← at_comp, ← at_comp, ← Category.assoc, hj, at_zero]
  unfold atGeom at hf h ⊢
  rwa [map_div, map_div, map_div, h, div_one] at hf

/-- The displacement obtained by lifting the ambient Weyl action and the one obtained
using the pre-endoscopic lattice coincide on the fixed covering torus. -/
theorem fixed_agreement {t : geometric I.T.R.T ⟶ geometric I.T.R.T}
    {e : geometric I.T.coinv ⟶ geometric I.T.coinv}
    {D : geometric I.T.R.T ⟶ geometric I.T.R.Tsc} {Z : geometric I.T.R.T ⟶ geometric I.P.A}
    (hd : t - 𝟙 _ = D ≫ geomTorusMap I.T.R.r)
    (ht : t ≫ geomTorusMap I.T.twistT.hom = geomTorusMap I.T.twistT.hom ≫ t)
    (hn : t ≫ geomTorusMap I.T.norm = geomTorusMap I.T.norm ≫ e)
    (hz : ∀ ν : X I.T.Usc, MarkedIndex.push I.T (ν + (toTorusX ν ≫ Z ≫ geomTorusMap I.P.i)) =
      MarkedIndex.push I.T ν ≫ e) :
    (geomTorusMap I.T.j ≫ geomTorusMap I.T.R.r) ≫ (D - Z ≫ step I) = 0 := by
  apply (split I.T.torusUsc).hom_ext_of_cocharacters_over_field
  intro ν
  have hdν : (toTorusX ν ≫ D) ≫ geomTorusMap I.T.R.r = toTorusX ν ≫ t - toTorusX ν := by
    rw [Category.assoc, ← hd, Preadditive.comp_sub, Category.comp_id]
  obtain ⟨ξ,hξ⟩ := I.T.exists_j_factor (toTorusX ν ≫ D) (by
    apply I.T.r_injective
    change (_ ≫ geomTorusMap I.T.twistSc.hom) ≫ geomTorusMap I.T.R.r =
      (toTorusX ν ≫ D) ≫ geomTorusMap I.T.R.r
    rw [Category.assoc, r_twist_geom, ← Category.assoc, hdν, Preadditive.sub_comp,
      Frame.fixed, Category.assoc, ht, ← Category.assoc, Frame.fixed])
  have hξ' : ξ = toTorusX ν ≫ Z ≫ geomTorusMap I.P.i := by
    apply add_left_cancel (a := ν)
    apply push_injective I.T
    rw [hz, map_add]
    change toTorusX ν ≫ geomTorusMap I.T.norm +
      (ξ ≫ geomTorusMap I.T.j ≫ geomTorusMap I.T.R.r) ≫ geomTorusMap I.T.norm =
      (toTorusX ν ≫ geomTorusMap I.T.norm) ≫ e
    rw [← Category.assoc ξ, hξ, hdν, Preadditive.sub_comp, Category.assoc, hn,
      Category.assoc]
    abel
  rw [hξ'] at hξ
  rw [← Category.assoc, Preadditive.comp_sub, Limits.comp_zero, sub_eq_zero]
  change toTorusX ν ≫ D = toTorusX ν ≫ Z ≫ step I
  rw [← hξ, step, geomTorusMap_comp, Category.assoc, Category.assoc]

/-- Decompose the displacement as a pre-endoscopic contribution and a contribution
factoring through the quotient by the fixed group. -/
theorem decompose (hI : I.Good) (t : geometric I.T.R.T ⟶ geometric I.T.R.T)
    (n : Geom L.group) (r : MulAut I.T.Target) (hr : r ∈ I.Weyl) (hc : I.T.Carries I.T n r)
    (ht : ∀ z, I.T.incl (atGeom (CommGroupScheme.groupHom t) z) = n * I.T.incl z * n⁻¹) :
    ∃ (H : geometric I.T.R.T ⟶ geometric I.P.A) (k : geometric I.T.R.V ⟶ geometric I.T.R.Tsc),
      (∀ z, IsCentralPoint (I.T.incl z) → atGeom (CommGroupScheme.groupHom H) z = 1) ∧
      t - 𝟙 _ = (H ≫ step I + geomTorusMap I.T.R.v ≫ k) ≫ geomTorusMap I.T.R.r := by
  obtain ⟨D,hD,hd⟩ := ambient hI.2.1 t hc ht
  obtain ⟨e,he,⟨Z,hZ,hz⟩,_⟩ := weyl_realizable hI hr
  have htw : t ≫ geomTorusMap I.T.twistT.hom = geomTorusMap I.T.twistT.hom ≫ t := by
    apply WeylPoints.hom_ext_atGeom I.T.geom_split I.T.geom_split
    intro z
    obtain ⟨b,hb,hb',_⟩ := hc.1 z
    rw [at_comp, at_comp]
    change I.T.twist (atGeom (CommGroupScheme.groupHom t) z) =
      atGeom (CommGroupScheme.groupHom t) (I.T.twist z)
    rw [hI.2.1.1 ((ht z).trans hb), hI.2.1.1 ((ht _).trans hb')]
  have hn : t ≫ geomTorusMap I.T.norm = geomTorusMap I.T.norm ≫ e.hom := by
    apply WeylPoints.hom_ext_atGeom I.T.geom_split I.T.isSplitTorus_coinv
    intro z
    obtain ⟨b,hb,_,hw⟩ := hc.1 z
    rw [at_comp, at_comp, at_base, at_base, he, hI.2.1.1 ((ht z).trans hb)]
    exact hw.symm
  have hC : CentralZero I.T (D - Z ≫ step I) := by
    intro z h
    rw [PreIndex.atGeom_groupHom_sub, hD z h, at_comp, hZ z h]
    simp [atGeom]
  obtain ⟨k,hk⟩ := factor_v I.T I.T.R.maxTsc.1 _
    (fixed_zero hI.2.1 hC (fixed_agreement hd htw hn hz))
  exact ⟨Z,k,hZ,by rw [hk, hd]; congr 1; abel⟩

omit [NumberField F] in
theorem moves_galois {R : EndoscopicTorus L} {x : Geom L.group} {w : T.Target ≃* R.Target}
    (h : T.Moves R x w) (σ : Gal F) :
    T.Moves R (σ • x) ((((T.gal σ)⁻¹).trans w).trans (R.gal σ)) := by
  intro z
  obtain ⟨a,rfl⟩ := MulAction.surjective σ z
  obtain ⟨b,hb,hb',hw⟩ := h a
  refine ⟨σ • b, ?_, ?_, ?_⟩
  · rw [incl_smul, incl_smul, ← hb, smul_mul', smul_mul', smul_inv']
  · have hT : T.twist (σ • a) = σ • T.twist a :=
      (InnerFormTransport.smul_geomAut T.twistT σ a).symm
    have hR : R.twist (σ • b) = σ • R.twist b :=
      (InnerFormTransport.smul_geomAut R.twistT σ b).symm
    rw [hT, hR, incl_smul, incl_smul, ← hb', smul_mul', smul_mul', smul_inv']
  · change σ • w (σ⁻¹ • T.conorm (σ • a)) = R.conorm (σ • b)
    rw [conorm_smul, inv_smul_smul, hw, conorm_smul]

variable {w : I.TorusMap J} (A : I.Lift J w)

abbrev full : geometric I.T.R.T ⟶ geometric J.T.R.T := Additive.ofMul A.t.hom

abbrev inverse : geometric J.T.R.T ⟶ geometric I.T.R.T := Additive.ofMul A.t.inv

abbrev quotient : geometric I.T.R.V ⟶ geometric J.T.R.V := Additive.ofMul A.c.hom

omit [NumberField F] in
/-- The inverse of the stated discrepancy is the action of the conjugated lift
composed with the inverse of the original lift. -/
theorem discrepancy_carries (σ : Gal F) :
    J.T.Carries J.T ((σ • A.x) * A.x⁻¹) (I.discrepancy J w σ)⁻¹ := by
  have h : I.T.Carries J.T (σ • A.x) ((((I.T.gal σ)⁻¹).trans w).trans (J.T.gal σ)) := by
    refine ⟨moves_galois A.carries.1 σ, ?_⟩
    rw [← smul_inv']
    exact moves_galois A.carries.2 σ
  exact A.carries.symm.trans h

omit [NumberField F] in
theorem discrepancy_action (σ : Gal F) (z : J.T.Points) :
    J.T.incl (atGeom (CommGroupScheme.groupHom (inverse A ≫ conjugate σ (full A))) z) =
      ((σ • A.x) * A.x⁻¹) * J.T.incl z * ((σ • A.x) * A.x⁻¹)⁻¹ := by
  obtain ⟨y,rfl⟩ := (geomIso A.t).surjective z
  obtain ⟨a,rfl⟩ := MulAction.surjective σ y
  rw [at_comp]
  change J.T.incl (atGeom (CommGroupScheme.groupHom (conjugate σ (full A)))
    (geomIso A.t.symm (geomIso A.t (σ • a)))) = _
  rw [geomIso_symm_apply, conjugate_at]
  change J.T.incl (σ • geomIso A.t a) = _
  rw [incl_smul, A.ambient, A.ambient, incl_smul, smul_mul', smul_mul', smul_inv']
  group

theorem displacement_maps (hJ : J.Good) (hw : I.Related J w) :
    ∃ (Z : Gal F → (geometric I.T.R.T ⟶ geometric J.P.A))
      (V : Gal F → (geometric I.T.R.V ⟶ geometric J.T.R.Tsc)),
      IsLocallyConstant Z ∧ IsLocallyConstant V ∧ (∀ σ, CentralZero I.T (Z σ)) ∧
      ∀ σ, conjugate σ (full A) - full A =
        (Z σ ≫ step J + geomTorusMap I.T.R.v ≫ V σ) ≫ geomTorusMap J.T.R.r := by
  let P := fun (t : geometric J.T.R.T ⟶ geometric J.T.R.T)
      (p : (geometric J.T.R.T ⟶ geometric J.P.A) × (geometric J.T.R.V ⟶ geometric J.T.R.Tsc)) =>
    CentralZero J.T p.1 ∧ t - 𝟙 _ = (p.1 ≫ step J + geomTorusMap J.T.R.v ≫ p.2) ≫
      geomTorusMap J.T.R.r
  have h := (lc_conjugate I.T.R.maxT.1 J.T.R.maxT.1 (full A)).comp (fun f => inverse A ≫ f)
  obtain ⟨p,hp,hp'⟩ := choose_lc h P (by
    intro σ
    obtain ⟨H,k,hH,hk⟩ := decompose hJ _ _ _ (J.Weyl.inv_mem (hw.2.2 σ))
      (discrepancy_carries A σ) (discrepancy_action A σ)
    exact ⟨(H,k),hH,hk⟩)
  refine ⟨fun σ => full A ≫ (p σ).1, fun σ => quotient A ≫ (p σ).2,
    hp.comp (fun q => full A ≫ q.1), hp.comp (fun q => quotient A ≫ q.2), ?_, ?_⟩
  · intro σ z hz
    rw [at_comp]
    apply (hp' σ).1
    change IsCentralPoint (J.T.incl (geomIso A.t z))
    rw [A.ambient, ← (InnerFormTransport.commute_of_isCentralPoint hz A.x).eq,
      mul_assoc, mul_inv_cancel, mul_one]
    exact hz
  · intro σ
    have he := (hp' σ).2
    change (inverse A ≫ conjugate σ (full A)) - 𝟙 _ = _ at he
    have ht : full A ≫ inverse A = 𝟙 _ := congrArg Additive.ofMul A.t.hom_inv_id
    have hv : full A ≫ geomTorusMap J.T.R.v = geomTorusMap I.T.R.v ≫ quotient A := by
      apply WeylPoints.hom_ext_atGeom I.T.geom_split (split J.T.R.torusV)
      intro z
      rw [at_comp, at_comp, at_base, at_base]
      exact A.quotient z
    have e := congrArg (fun f => full A ≫ f) he
    rw [Preadditive.comp_sub, ← Category.assoc, ht, Category.id_comp, Category.comp_id,
      ← Category.assoc (full A), Preadditive.comp_add, ← Category.assoc (full A)
        (geomTorusMap J.T.R.v), hv] at e
    simpa only [Category.assoc] using e

/-- Failure of the chosen pre-endoscopic component to be a cocycle. -/
def residual (Z : Gal F → (geometric S ⟶ geometric U)) (σ τ : Gal F) :
    geometric S ⟶ geometric U := Z (σ * τ) - (conjugate σ (Z τ) + Z σ)

theorem lc_residual (hS : IsTorus S.toGrp) (hU : IsTorus U.toGrp)
    {Z : Gal F → (geometric S ⟶ geometric U)} (hl : IsLocallyConstant Z) :
    IsLocallyConstant (fun p : Gal F × Gal F => residual Z p.1 p.2) := by
  have h : IsLocallyConstant (fun p : Gal F × Gal F => conjugate p.1 (Z p.2)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p
    have hx := (lc_conjugate hS hU (Z p.2)).comp_continuous
      (continuous_fst (X := Gal F) (Y := Gal F))
    have hy := hl.comp_continuous (continuous_snd (X := Gal F) (Y := Gal F))
    filter_upwards [hx.eventually_eq p, hy.eventually_eq p] with q hq hq'
    change Z q.2 = Z p.2 at hq'
    rw [hq']
    exact hq
  exact (hl.comp_continuous continuous_mul).comp₂
    (h.comp₂ (hl.comp_continuous continuous_fst) (· + ·)) (· - ·)

omit [NumberField F] in
theorem central_residual {Z : Gal F → (geometric T.R.T ⟶ geometric S)}
    (hZ : ∀ σ, CentralZero T (Z σ)) (σ τ : Gal F) : CentralZero T (residual Z σ τ) := by
  intro z hz
  have hh : IsCentralPoint (T.incl (σ⁻¹ • z)) := by
    rw [incl_smul]
    exact (center L.group).comp_mem
      ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (σ⁻¹).toAlgHom).op) hz
  have he := conjugate_at σ (Z τ) (σ⁻¹ • z)
  rw [smul_inv_smul, hZ τ _ hh, smul_one] at he
  rw [residual, PreIndex.atGeom_groupHom_sub, at_add, he, hZ _ _ hz, hZ _ _ hz, one_mul,
    div_one]

/-- Postcomposition by the covering map detects equality of maps out of tori. -/
theorem cancel_cover (T : EndoscopicTorus L) (hS : IsTorus S.toGrp)
    {f g : geometric S ⟶ geometric T.R.Tsc}
    (h : f ≫ geomTorusMap T.R.r = g ≫ geomTorusMap T.R.r) : f = g := by
  apply (split hS).hom_ext_of_cocharacters_over_field
  intro x
  apply T.r_injective
  change (x ≫ f) ≫ _ = (x ≫ g) ≫ _
  rw [Category.assoc, Category.assoc, h]

variable (Z : Gal F → (geometric I.T.R.T ⟶ geometric J.P.A))
  (V : Gal F → (geometric I.T.R.V ⟶ geometric J.T.R.Tsc))

/-- The residual of the pre-endoscopic part cancels that of the quotient part
because the full displacement is a coboundary. -/
theorem balance (h : ∀ σ, conjugate σ (full A) - full A =
      (Z σ ≫ step J + geomTorusMap I.T.R.v ≫ V σ) ≫ geomTorusMap J.T.R.r)
    (σ τ : Gal F) : residual Z σ τ ≫ step J = geomTorusMap I.T.R.v ≫
      ((conjugate σ (V τ) + V σ) - V (σ * τ)) := by
  let D := fun s => Z s ≫ step J + geomTorusMap I.T.R.v ≫ V s
  have hd : D (σ * τ) = conjugate σ (D τ) + D σ := by
    apply cancel_cover J.T I.T.R.maxT.1
    rw [← h (σ * τ), Preadditive.add_comp, ← h σ]
    apply WeylPoints.hom_ext_atGeom I.T.geom_split J.T.geom_split
    intro x
    obtain ⟨a,rfl⟩ := MulAction.surjective σ x
    obtain ⟨y,rfl⟩ := MulAction.surjective τ a
    have ht := congrArg (fun f => atGeom (CommGroupScheme.groupHom f) (τ • y)) (h τ)
    rw [PreIndex.atGeom_groupHom_sub, conjugate_at, at_comp, at_base] at ht
    dsimp only
    rw [PreIndex.atGeom_groupHom_sub, ← mul_smul σ τ y, conjugate_at, at_add, at_comp,
      at_base, mul_smul σ τ y, conjugate_at, onPoints_smul, PreIndex.atGeom_groupHom_sub,
      conjugate_at]
    change _ = σ • onPoints J.T.R.r (atGeom (CommGroupScheme.groupHom (D τ)) (τ • y)) * _
    rw [← ht, smul_div', mul_smul]
    exact (div_mul_div_cancel _ _ _).symm
  have he : conjugate σ (D τ) = conjugate σ (Z τ) ≫ step J +
      geomTorusMap I.T.R.v ≫ conjugate σ (V τ) := by
    apply WeylPoints.hom_ext_atGeom I.T.geom_split (split J.T.R.maxTsc.1)
    intro x
    obtain ⟨y,rfl⟩ := MulAction.surjective σ x
    rw [conjugate_at]
    unfold D step
    rw [at_add, at_comp, at_base, at_comp, at_base, smul_mul', at_add, at_comp, at_base,
      conjugate_at, onPoints_smul, at_comp, at_base, onPoints_smul, conjugate_at]
  rw [he] at hd
  unfold D at hd
  rw [residual, Preadditive.sub_comp, Preadditive.add_comp, Preadditive.comp_sub,
    Preadditive.comp_add, sub_eq_iff_eq_add]
  apply add_left_cancel (a := geomTorusMap I.T.R.v ≫ V (σ * τ))
  rw [add_comm (geomTorusMap I.T.R.v ≫ V (σ * τ))]
  rw [hd]
  abel

/-- Identify the quotient correction from its pullback to the full torus. -/
theorem second_maps (hI : I.Good) (hZ : ∀ σ, CentralZero I.T (Z σ))
    (hl : IsLocallyConstant Z)
    (h : ∀ σ, conjugate σ (full A) - full A =
      (Z σ ≫ step J + geomTorusMap I.T.R.v ≫ V σ) ≫ geomTorusMap J.T.R.r) :
    ∃ W : Gal F × Gal F → (geometric I.T.R.V ⟶ geometric J.P.A), IsLocallyConstant W ∧
      ∀ σ τ, W (σ,τ) ≫ step J = (conjugate σ (V τ) + V σ) - V (σ * τ) := by
  obtain ⟨W,hlW,hW⟩ := choose_lc (lc_residual I.T.R.maxT.1 J.P.torus hl)
    (fun f k => geomTorusMap I.T.R.v ≫ k = f) (by
      rintro ⟨σ,τ⟩
      apply factor_v I.T J.P.torus
      apply fixed_zero hI.2.1 (central_residual hZ σ τ)
      apply (split I.T.torusUsc).hom_ext_of_cocharacters_over_field
      intro ν
      apply FixedTate.step_injective J
      have h0 : (geomTorusMap I.T.j ≫ geomTorusMap I.T.R.r) ≫ geomTorusMap I.T.R.v = 0 := by
        apply WeylPoints.hom_ext_atGeom (split I.T.torusUsc) (split I.T.R.torusV)
        intro z
        rw [at_comp, at_comp, at_base, at_base, at_base, FixedTate.fixed_point, at_zero]
      change (ν ≫ _ ≫ residual Z σ τ) ≫ step J = (ν ≫ 0) ≫ step J
      rw [Category.assoc, Category.assoc, balance A Z V h, ← Category.assoc
        (geomTorusMap I.T.j ≫ geomTorusMap I.T.R.r), h0, Limits.zero_comp, Limits.comp_zero,
        Limits.comp_zero, Limits.zero_comp])
  refine ⟨W,hlW,fun σ τ => ?_⟩
  have he := balance A Z V h σ τ
  rw [← show geomTorusMap I.T.R.v ≫ W (σ,τ) = residual Z σ τ from hW (σ,τ),
    Category.assoc] at he
  apply WeylPoints.hom_ext_atGeom (split I.T.R.torusV) (split J.T.R.maxTsc.1)
  intro z
  obtain ⟨x,hx⟩ := (hI.2.1.2.2.2.1 (AlgebraicClosure F)).1 z
  change onPoints I.T.R.v x = z at hx
  rw [← hx, ← at_base, ← at_comp, ← at_comp, he]

end WeylCorrection

open WeylCorrection

/-- Every lift of a geometric comparison between good indices admits a correction. -/
theorem correction : CorrectionStatement.{u} := by
  intro F _ _ L I J hI hJ w hw A
  obtain ⟨Z,V,hlZ,hlV,hZ,h⟩ := displacement_maps A hJ hw
  obtain ⟨W,hlW,hW⟩ := second_maps A Z V hI hZ hlZ h
  refine ⟨{
    Z := fun σ => CommGroupScheme.groupHom (Z σ)
    V := fun σ => CommGroupScheme.groupHom (V σ)
    W := fun σ τ => CommGroupScheme.groupHom (W (σ,τ))
    lcZ := hlZ.comp CommGroupScheme.groupHom
    lcV := hlV.comp CommGroupScheme.groupHom
    lcW := hlW.comp CommGroupScheme.groupHom
    center := fun σ z _ hz => hZ σ z hz
    displacement := ?_
    second := ?_ }⟩
  · intro σ z
    have he := congrArg (fun f => atGeom (CommGroupScheme.groupHom f) (σ • z)) (h σ)
    unfold step at he
    rw [PreIndex.atGeom_groupHom_sub, conjugate_at, at_comp, at_base, at_add, at_comp,
      at_base, at_comp, at_base, onPoints_smul] at he
    exact he
  · intro σ τ z
    have he := congrArg (fun f => atGeom (CommGroupScheme.groupHom f) ((σ * τ) • z)) (hW σ τ)
    unfold step at he
    rw [at_comp, at_base, PreIndex.atGeom_groupHom_sub, at_add, mul_smul, conjugate_at] at he
    simpa only [mul_smul] using he

end Langlands.Stabilization.TwistedElliptic
