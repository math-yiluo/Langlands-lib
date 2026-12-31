import Langlands.Stabilization.TwistedElliptic.SignedRootBracket
import Langlands.Endoscopy.Cover.PinnedFixedBruhat
import Langlands.GroupScheme.Absolute.AveragedCocharacterWeights
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.Rational.RootKernelIdentityWeights

/-! # Return on the root lines of a split pinning -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Covering.BrylinskiDeligne.MatsumotoExtension
open Langlands.Geometry.Building.ChevalleyWeylAlignment

namespace Langlands.Stabilization.TwistedElliptic.SignedRoot

open GroupScheme

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G} (θ : p.Iso p)

local instance : Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono
local instance : p.rootDatum.IsReduced := p.isReduced
local instance : Module.IsTorsionFree ℤ (characterLattice p.torus) :=
  SplitExistence.ChevalleyData.isTorsionFree_weight p.rootDatum
local instance : Fintype p.rootIndex := Fintype.ofFinite _

local notation "V" => Additive (lieKernel G k)
local notation "δ" => Lie.targetMapLinear θ.groupIso.hom k

/-- A pinned automorphism gives a twist for the chamber of the pinning. -/
def pinnedTwist : RootOrbit.Twist p.rootDatum where
  σ := θ.indexEquiv
  θ := (characterLattice.congr θ.torusIso).toIntLinearEquiv
  θ' := (cocharacterLattice.congr θ.torusIso).toIntLinearEquiv
  root_σ i := (θ.root_eq i).symm
  coroot_σ i := (θ.coroot_eq i).symm
  pairing_θ x y := by
    rw [p.isRootDatum.1]
    exact latticePairing_congr θ.torusIso x y
  ν := p.positiveCorootSum
  ν_ne i := by
    rw [p.isRootDatum.1, p.latticePairing_positiveCorootSum]
    exact mul_ne_zero (by decide) (p.base.height_ne_zero i)
  ν_σ i := by
    have h := latticePairing_congr θ.torusIso (p.rootDatum.root i) p.positiveCorootSum
    rw [θ.root_eq, θ.positiveCorootSum_congr] at h
    rw [p.isRootDatum.1, h]

/-- Differentiating a commuting pair of automorphisms gives commutation for all powers. -/
theorem commute_pow (α β : G ⟶ G) (h : α ≫ β = β ≫ α) (n : ℕ) (x : V) :
    (Lie.targetMapLinear α k ^ n) (Lie.targetMapLinear β k x) =
      Lie.targetMapLinear β k ((Lie.targetMapLinear α k ^ n) x) := by
  have hc : Commute (Lie.targetMapLinear α k) (Lie.targetMapLinear β k) := by
    change (Lie.targetMapLinear α k).comp (Lie.targetMapLinear β k) =
      (Lie.targetMapLinear β k).comp (Lie.targetMapLinear α k)
    rw [← Lie.targetMapLinear_comp, ← Lie.targetMapLinear_comp, h]
  exact DFunLike.congr_fun (hc.pow_left n).eq x

private theorem simple_pow (a : p.base.support) (n : ℕ) :
    ∃ b : p.base.support, ((pinnedTwist θ).σ ^ n) a = b.val ∧
      (δ ^ n) (p.pinning.rootVector a) = p.pinning.rootVector b := by
  induction n with
  | zero => exact ⟨a, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨b, hb, he⟩ := ih
    refine ⟨⟨θ.indexEquiv b, (θ.simple_iff b).mp b.property⟩, ?_, ?_⟩
    · rw [pow_succ', Equiv.Perm.mul_apply, hb]
      rfl
    · rw [pow_succ', Module.End.mul_apply, he]
      exact θ.rootVector_eq b

private theorem simple_return (a : p.rootIndex) (ha : a ∈ p.base.support) :
    ∀ x ∈ weightSpace p.inclusion (p.rootDatum.root a), (δ ^ (pinnedTwist θ).per a) x = x := by
  obtain ⟨b, hb, he⟩ := simple_pow θ ⟨a, ha⟩ ((pinnedTwist θ).per a)
  have hba : b = ⟨a, ha⟩ := Subtype.ext (hb.symm.trans ((pinnedTwist θ).pow_per a))
  rw [hba] at he
  intro x hx
  have hr := SplitKillingForm.finrank_weightSpace_root p.isConnectedReductive p.isSplitTorus
    p.inclusion p.isMaximalTorus p.rootDatum p.isRootDatum a
  exact (scalar_on_line (c := (1 : k)) (f := δ ^ (pinnedTwist θ).per a) hr
    (p.pinning.rootVector_mem ⟨a, ha⟩) (p.pinning.rootVector_ne_zero ⟨a, ha⟩)
    (he.trans (one_smul _ _).symm) x hx).trans (one_smul _ _)

private theorem mem_weyl (a : p.rootIndex) (m : ℕ) :
    (pinnedTwist θ).wPerm a m ∈ weylPerms p.base := by
  induction m with
  | zero => exact Subgroup.one_mem _
  | succ m ih => exact Subgroup.mul_mem _ ih (p.reflectionPerm_mem_weylPerms _)

private theorem step_return (a : p.rootIndex) (ha : (pinnedTwist θ).S a = 2)
    (b : p.rootIndex) (h : ∀ x ∈ weightSpace p.inclusion (p.rootDatum.root ((pinnedTwist θ).W a b)),
      (δ ^ (pinnedTwist θ).per ((pinnedTwist θ).W a b)) x = x) :
    ∀ x ∈ weightSpace p.inclusion (p.rootDatum.root b), (δ ^ (pinnedTwist θ).per b) x = x := by
  let d := pinnedTwist θ
  let w : weylPerms p.base := ⟨d.W a, mem_weyl θ a _⟩
  let n := pinnedWeylRepresentative p w
  have hw : θ.indexEquiv * w.val * θ.indexEquiv⁻¹ = w.val := by
    rw [mul_inv_eq_iff_eq_mul]
    exact Equiv.ext (d.W_σ a ha)
  have hn : rationalPoints.map θ.groupIso.hom n.val = n.val := θ.pinnedWeylRepresentative_map w hw
  let β := G.innerIso n.val
  have hc : θ.groupIso.hom ≫ β.hom = β.hom ≫ θ.groupIso.hom := by
    unfold β
    rw [innerIso_hom_comp, ← rationalPoints.map_apply, hn]
  let σ := normalizingAut p.inclusion n
  have hs : CommGroupScheme.groupHom σ.hom ≫ p.inclusion = p.inclusion ≫ β.hom :=
    (isNormalizingPoint_normalizingAut p.inclusion n).symm
  intro x hx
  have hy := targetMapLinear_mem_weightSpace_inv_comp p.inclusion β.hom σ.hom hs hx
  have he : inv σ.hom ≫ p.rootDatum.root b = p.rootDatum.root (d.W a b) := by
    rw [show inv σ.hom = σ.inv by simp]
    exact pinnedWeylRepresentative_root p w b
  rw [he] at hy
  have hr := h _ hy
  rw [d.per_W a ha, commute_pow _ _ hc] at hr
  exact Lie.targetMapLinear_injective β.hom k hr

/-- The root vector returns without a sign on nonlong orbits. -/
theorem pinned_nonlong (b : p.rootIndex) (hb : ¬ (pinnedTwist θ).long b) :
    ∀ x ∈ weightSpace p.inclusion (p.rootDatum.root b), (δ ^ (pinnedTwist θ).per b) x = x := by
  refine (pinnedTwist θ).induction_nonlong p.base ?_ ?_ (Q := fun a =>
    ∀ x ∈ weightSpace p.inclusion (p.rootDatum.root a), (δ ^ (pinnedTwist θ).per a) x = x)
    (simple_return θ) (step_return θ) b hb
  · intro i
    change p.base.IsPos i ↔ 0 < p.rootDatum.toLinearMap (p.rootDatum.root i) p.positiveCorootSum
    rw [p.base.isPos_iff, p.isRootDatum.1, p.latticePairing_positiveCorootSum]
    omega
  · intro a ha n
    obtain ⟨c, hc, _⟩ := simple_pow θ ⟨a, ha⟩ n
    rw [hc]
    exact c.property

variable [CharZero k]

open Classical in
/-- First return on a pinned root line, including divisible restricted roots. -/
theorem pinned_sign (b : p.rootIndex) :
    ∀ x ∈ weightSpace p.inclusion (p.rootDatum.root b),
      (δ ^ (pinnedTwist θ).per b) x =
        (if (pinnedTwist θ).long b then (-1 : k) else 1) • x := by
  classical
  by_cases hb : (pinnedTwist θ).long b
  · rw [ite_eq_left hb]
    refine long_return p.isConnectedReductive p.isSplitTorus p.isMaximalTorus p.isRootDatum
      (pinnedTwist θ) θ.groupIso ?_ (pinned_nonlong θ) hb
    intro a x hx
    have h := targetMapLinear_mem_weightSpace_inv_comp p.inclusion θ.groupIso.hom
      θ.torusIso.hom θ.square.symm hx
    rw [show inv θ.torusIso.hom = θ.torusIso.inv by simp] at h
    rw [(pinnedTwist θ).root_σ]
    exact h
  · intro x hx
    rw [ite_eq_right hb, one_smul]
    exact pinned_nonlong θ b hb x hx

end Langlands.Stabilization.TwistedElliptic.SignedRoot
