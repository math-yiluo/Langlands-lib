import Langlands.Stabilization.TwistedElliptic.SignedWeylSupportReduction
import Langlands.Stabilization.TwistedElliptic.SignedRootWeights
import Langlands.Stabilization.TwistedElliptic.EndoscopicSpaceReduction
import Langlands.GroupScheme.Lie.InnerAdjoint

/-! # Root return under the torus translate of the pinned automorphism -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot Centralizer EndoscopicTorus Endoscopy.SimultaneousTransfer

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000

open Classical in
/-- The pinned automorphism acts on each root line after one orbit by
the sign of the associated restricted root. -/
def PinnedReturnStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    (T : EndoscopicTorus L),
    letI := L.reductiveClosure.isAffineHom
    ∃ d : T.Geom, ∀ b : d.J, ∀ x : Additive (lieKernel (overClosure L.group) (AlgebraicClosure F)), x ∈ weightSpace T.geomT (d.P.root b) →
      (Lie.targetMapLinear L.twistClosure.hom (AlgebraicClosure F) ^ d.twist.per b) x =
        (if d.twist.long b then (-1 : AlgebraicClosure F) else 1) • x

namespace SignedRoot

open GaloisPointComparison

variable {F : Type u} [Field F] {L : QuasiSplitChart F} {T : EndoscopicTorus L}
  [IsAffineHom (overClosure L.group).X.hom]

local notation "K" => AlgebraicClosure F
local notation "V" => Additive (lieKernel (overClosure L.group) K)
local notation "θ" => Lie.targetMapLinear L.twistClosure.hom K

/-- Evaluate the inner factor on a weight vector with the coefficient
conventions of the endoscopic torus. -/
theorem inner_weight (t : T.Points) {χ : Ch T.R.T} {x : V} (hx : x ∈ weightSpace T.geomT χ) :
    Lie.targetMapLinear ((overClosure L.group).innerIso
      ((geomEquiv L.group).symm (T.incl t))).hom K x = (value χ t : K) • x := by
  obtain ⟨a, rfl⟩ := (geomEquiv T.R.T.toGrp).surjective t
  let u := rationalCoeffEquiv K (overClosure T.R.T.toGrp) a
  have hid : lieKernelMapLinear (overClosure L.group) (Algebra.ofId (CommRingCat.of K) K) x = x := by
    apply Additive.toMul.injective
    rw [lieKernelMapLinear_toMul]
    have h : Algebra.ofId (CommRingCat.of K) K = AlgHom.id (CommRingCat.of K) K := by ext
    rw [h, lieKernelMap_id]
  have hχ := hx K u
  rw [hid] at hχ
  have hc : (overClosure L.group).constantPoint (rationalPoints.map T.geomT a)
      ((algSpec (CommRingCat.of K)).obj (Opposite.op (CommAlgCat.of K K))) =
      u ≫ T.geomT.hom.hom := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, show u.left = a.left from rationalCoeffEquiv_left _ _ _]
    change Spec.map (CommRingCat.ofHom (algebraMap K K)) ≫ (a ≫ T.geomT.hom.hom).left = _
    simp
  rw [Lie.targetMapLinear_innerIso, incl, geomEquiv_symm_onPoints, MulEquiv.symm_apply_apply,
    value, symm_geomEquiv]
  rw [← hc] at hχ
  exact hχ

variable (d : T.Geom)

/-- The twist moves the weight space by the given permutation. -/
theorem twist_weight (b : d.J) (x : V) (hx : x ∈ weightSpace T.geomT (d.P.root b)) :
    θ x ∈ weightSpace T.geomT (d.P.root (d.σ b)) := by
  have h := targetMapLinear_mem_weightSpace_inv_comp T.geomT L.twistClosure.hom
    T.twistGeom.hom T.tbar_twist.symm hx
  have hi : inv T.twistGeom.hom = T.twistGeom.inv := by
    apply (cancel_mono T.twistGeom.hom).mp
    rw [IsIso.inv_hom_id, Iso.inv_hom_id]
  rw [hi, T.twistGeom_inv, ← d.root_σ] at h
  exact h

variable (t : T.Points)
local notation "D" => Lie.targetMapLinear (Iso.hom (L.actionAt (T.incl t))) K

theorem translated_weight (b : d.J) (x : V) (hx : x ∈ weightSpace T.geomT (d.P.root b)) :
    D x = (value (d.P.root (d.σ b)) t : K) • θ x := by
  rw [QuasiSplitChart.actionAt, adjointAt, Iso.trans_hom, Lie.targetMapLinear_comp,
    LinearMap.comp_apply, inner_weight t (twist_weight d b x hx)]

theorem translated_mem (b : d.J) (x : V) (hx : x ∈ weightSpace T.geomT (d.P.root b)) :
    D x ∈ weightSpace T.geomT (d.P.root (d.σ b)) := by
  rw [translated_weight d t b x hx]
  exact Submodule.smul_mem _ _ (twist_weight d b x hx)

/-- Each step contributes the character of the new weight. -/
theorem translated_pow (b : d.J) {x : V} (hx : x ∈ weightSpace T.geomT (d.P.root b)) (n : ℕ) :
    (D ^ n) x = (value (∑ m ∈ Finset.range n, d.P.root ((d.σ ^ (m + 1)) b)) t : K) •
      (θ ^ n) x := by
  induction n with
  | zero => simp [value_zero]
  | succ n ih =>
    have hm := pow_mem_root d.twist θ (twist_weight d) b hx n
    rw [pow_succ' D, Module.End.mul_apply, ih, map_smul,
      translated_weight d t _ _ hm, smul_smul, Finset.sum_range_succ, value_add, Units.val_mul,
      pow_succ' d.σ, Equiv.Perm.mul_apply, pow_succ' θ, Module.End.mul_apply]
    rfl

variable [NumberField F]

open Classical in
/-- The orbit character contributes the conorm evaluation, and the
pinned action contributes the sign. -/
theorem translated_return
    (hp : ∀ b : d.J, ∀ x : V, x ∈ weightSpace T.geomT (d.P.root b) → (θ ^ d.twist.per b) x =
      (if d.twist.long b then (-1 : K) else 1) • x)
    (b : d.J) (x : V) (hx : x ∈ weightSpace T.geomT (d.P.root b)) :
    (D ^ d.twist.per b) x = ((value (d.orbitOf b).normRoot (T.conorm t) : K) *
      (if d.twist.long b then (-1 : K) else 1)) • x := by
  have hN : ∑ m ∈ Finset.range (d.twist.per b), d.P.root ((d.σ ^ (m + 1)) b) =
      geomTorusMap T.norm ≫ (d.orbitOf b).normRoot :=
    (d.twist.sum_shift' d.P.root b 1).trans (d.norm_normsOf b).symm
  rw [translated_pow d t b hx, hN, value_comp, hp b x hx, smul_smul]
  rfl

open Classical in
omit [IsAffineHom (overClosure L.group).X.hom] in
theorem active_iff (b : d.J) : (d.orbitOf b).active (T.conorm t) ↔
    (value (d.orbitOf b).normRoot (T.conorm t) : K) *
      (if d.twist.long b then (-1 : K) else 1) = 1 := by
  have h := d.long_iff (d.orbitOf b).toRoot
  rw [d.idx_orbitOf] at h
  rw [OrbitRoot.active, h]
  by_cases hb : d.twist.long b
  · simp only [ite_eq_left hb, ← Units.val_inj, Units.val_neg, Units.val_one, mul_neg_one,
      neg_eq_iff_eq_neg]
  · simp only [ite_eq_right hb, ← Units.val_inj, Units.val_one, mul_one]

omit [IsAffineHom (overClosure L.group).X.hom] in
theorem restrict_ne_zero {S : CommGroupScheme (Spec (CommRingCat.of K))}
    (e : S ⟶ GeometricRoot.geometric T.R.T) (w : GeometricRoot.geometric T.Usc ⟶ S) (hw : w ≫ e = T.fixedMap)
    (a : T.OrbitRoot) : e ≫ a.α ≠ 0 := by
  intro h
  obtain ⟨g⟩ := T.nonempty_geom
  have h0 : a.prePair.1 = 0 := by
    change geomTorusMap T.j ≫ geomTorusMap T.R.r ≫ a.α = 0
    rw [← Category.assoc, ← show w ≫ e = geomTorusMap T.j ≫ geomTorusMap T.R.r from hw,
      Category.assoc, h, Limits.comp_zero]
  have h2 := (g.orbitProperties.2.2 a).1
  rw [h0, map_zero, LinearMap.zero_apply] at h2
  norm_num at h2

end SignedRoot

open SignedRoot

private theorem range_iso {k : Type u} [Field k]
    {C H G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom C.X.hom] [IsAffineHom H.X.hom] [IsAffineHom G.X.hom]
    (E : H ≅ C) (i : C ⟶ G) (j : H ⟶ G) (hE : E.hom ≫ i = j) :
    LinearMap.range (Lie.targetMapLinear i k) = LinearMap.range (Lie.targetMapLinear j k) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    refine ⟨Lie.targetMapLinear E.inv k x, ?_⟩
    rw [← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, ← hE, Iso.inv_hom_id_assoc]
  · rintro _ ⟨x, rfl⟩
    refine ⟨Lie.targetMapLinear E.hom k x, ?_⟩
    rw [← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, hE]

/-- The translated root test follows from the return signs before translation. -/
theorem signedSupport_of_return (h : PinnedReturnStatement.{u}) : SignedSupportStatement.{u} := by
  classical
  intro F _ _ L T q c hc H _ j hj E hE S i _ hS e w he hw
  obtain ⟨t, rfl, rfl⟩ := hc
  have := L.reductiveClosure.isAffineHom
  have := L.reductiveClosure.smooth
  have : Mono j.hom.hom := hj.mono_overHom
  let K := AlgebraicClosure F
  let a := L.actionAt (T.incl t)
  let C := full L.reductiveClosure L.twistClosure ((geomEquiv L.group).symm (T.incl t))
  have hrep : (endomorphismFixedSubgroup a.hom).IsRepresentedBy C.hom := C.represents
  have hfix : j ≫ a.hom = j := by
    have hc := (range_le_endomorphismFixedSubgroup_iff a.hom C.hom).mp hrep.2.le
    rw [← hE, Category.assoc, Category.assoc, hc]
  have hlie : (endomorphismFixedSubgroup a.hom).lie K =
      LinearMap.range (Lie.targetMapLinear j K) := by
    rw [hrep.lie_eq_range_identityComponent]
    exact range_iso E _ j hE
  obtain ⟨d, hd⟩ := h T
  have hr (b : d.J) : d.P.root b = (d.orbitOf b).α :=
    by simpa only [d.idx_orbitOf] using d.root_idx (d.orbitOf b).toRoot
  ext χ
  rw [mem_roots_fixed j i a.hom hlie, he]
  by_cases hχ : χ = 0
  · subst χ
    exact iff_of_false (fun h => h.1 rfl) (fun ⟨b, _, hb⟩ => restrict_ne_zero e w hw b hb)
  let f := Lie.targetMapLinear a.hom K
  have hstable : ∀ x ∈ weightSpace (CommGroupScheme.groupHom e ≫ T.geomT) χ,
      f x ∈ weightSpace (CommGroupScheme.groupHom e ≫ T.geomT) χ := by
    rw [← he]
    intro x hx
    have hm := lieKernelHomLinear_mem_weightSpace a.hom (i ≫ j) χ hx
    rw [Category.assoc, hfix] at hm
    exact hm
  let s (b : d.J) : K := (value (d.orbitOf b).normRoot (T.conorm t) : K) *
    (if d.twist.long b then -1 else 1)
  have hiff := exists_fixed_iff d.twist f (translated_mem d t) T.geom_split hS d.isRootDatum
    e χ hχ hstable s (translated_return d t hd)
  rw [and_iff_right hχ, hiff]
  constructor
  · rintro ⟨b, hb, heq⟩
    rw [hr b] at heq
    exact ⟨d.orbitOf b, (active_iff d t b).mpr hb, heq⟩
  · rintro ⟨b, hb, heq⟩
    refine ⟨d.idx b.toRoot, (active_iff d t _).mp ?_, ?_⟩
    · rw [d.orbitOf_idx]
      exact hb
    · rw [d.root_idx]
      exact heq

end Langlands.Stabilization.TwistedElliptic
