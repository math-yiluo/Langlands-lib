import Langlands.Stabilization.TwistedElliptic.MarkedTorusSteps
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylRelated
import Langlands.Stabilization.TwistedElliptic.EndoscopicRootsProof

/-! # Endoscopic reflections on the fixed cocharacters -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.MarkedIndex

open GroupScheme GaloisH1 GeometricRoot TorusResolution Adelic EndoscopicTorus

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] {L : QuasiSplitChart F} {T : EndoscopicTorus L}

/-- Push fixed cocharacters down to the coinvariant torus. -/
def push (T : EndoscopicTorus L) : X T.Usc →ₗ[ℤ] X T.coinv := toCoinvX.comp toTorusX

theorem push_apply (ν : X T.Usc) :
    push T ν = ν ≫ geomTorusMap T.j ≫ geomTorusMap T.R.r ≫ geomTorusMap T.norm := by
  change (ν ≫ geomTorusMap T.j ≫ geomTorusMap T.R.r) ≫ geomTorusMap T.norm = _
  rw [Category.assoc, Category.assoc]

theorem push_normCoroot (a : T.OrbitRoot) :
    push T a.normCoroot = a.toRoot.period • a.toRoot.projected := by
  have he : ∀ n : ℕ, (fun x : X T.R.Tsc => x ≫ geomTorusMap T.twistSc.hom)^[n] a.dual ≫
      geomTorusMap T.R.r ≫ geomTorusMap T.norm = a.toRoot.projected := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Category.assoc, ← Category.assoc (geomTorusMap T.twistSc.hom),
        ← geomTorusMap_comp, ← T.r_twist, geomTorusMap_comp, Category.assoc,
        ← geomTorusMap_comp, T.twist_norm]
      exact ih
  have ha : a.normCoroot ≫ geomTorusMap T.j = a.toRoot.corootSum := a.norms.2
  rw [push_apply, ← Category.assoc, ha, Root.corootSum, Preadditive.sum_comp]
  simp only [he, Finset.sum_const, Finset.card_range]

theorem pairing_normRoot (a : T.OrbitRoot) (ν : X T.Usc) :
    latticePairing (geometric T.coinv) a.normRoot (push T ν) =
      (a.toRoot.period : ℤ) * latticePairing (geometric T.Usc) a.toRoot.restricted ν := by
  have he : ∀ n : ℕ, resCh ((fun x : Ch T.R.T => geomTorusMap T.twistT.inv ≫ x)^[n] a.α) =
      a.toRoot.restricted := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', resCh_twist, ih]
  have hs : resCh a.toRoot.rootSum = a.toRoot.period • a.toRoot.restricted := by
    change resChLin a.toRoot.rootSum = _
    unfold Root.rootSum
    rw [map_sum]
    change ∑ i ∈ Finset.range a.toRoot.period,
      resCh ((fun x : Ch T.R.T => geomTorusMap T.twistT.inv ≫ x)^[i] a.α) = _
    simp only [he, Finset.sum_const, Finset.card_range]
  have ha : geomTorusMap T.norm ≫ a.normRoot = a.toRoot.rootSum := a.norms.1
  calc
    _ = latticePairing (geometric T.Usc) (resCh a.toRoot.rootSum) ν := by
      rw [push_apply, latticePairing_apply, latticePairing_apply, resCh]
      simp only [Category.assoc, ha]
    _ = _ := by rw [hs, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]

theorem value_multiple {κ : T.DualPoint} (a : T.OrbitRoot) (ha : a.value κ = a.toRoot.sign)
    (ν : X T.Usc) :
    κ.val (ofAdd (latticePairing (geometric T.Usc) a.toRoot.restricted ν • a.normCoroot)) = 1 := by
  classical
  rw [ofAdd_zsmul, map_zpow]
  change a.value κ ^ _ = _
  rw [ha, Root.sign]
  split
  · rename_i hl
    obtain ⟨b,hb⟩ := hl
    rw [← hb, map_add, LinearMap.add_apply, zpow_add, ← mul_zpow, neg_mul_neg, one_mul, one_zpow]
  · rw [one_zpow]

variable {I : PreIndex L}

theorem reflection {p : Ch I.T.coinv × X I.T.coinv} (hp : p ∈ I.T.endoPairs I.κ)
    (ν : X I.T.Usc) : ∃ ν₁, push I.T ν₁ = push I.T ν ≫ PreIndex.reflHom p ∧
      I.κ.val (ofAdd ν₁) = I.κ.val (ofAdd ν) := by
  obtain ⟨a,ha,rfl⟩ := hp
  let n := latticePairing (geometric I.T.Usc) a.toRoot.restricted ν
  refine ⟨ν - a.toRoot.scale • n • a.normCoroot, ?_, ?_⟩
  · rw [PreIndex.cochar_comp_reflHom, map_sub, map_nsmul, map_zsmul, push_normCoroot]
    unfold OrbitRoot.endoPair
    dsimp only
    rw [map_nsmul, LinearMap.smul_apply, pairing_normRoot, nsmul_eq_mul, ← natCast_zsmul,
      ← natCast_zsmul, ← mul_smul, ← mul_smul]
    dsimp [n]
    rw [mul_assoc, mul_comm (latticePairing (geometric I.T.Usc) a.toRoot.restricted ν)]
  · rw [ofAdd_sub, map_div, ofAdd_nsmul, map_pow, value_multiple a ha, one_pow, div_one]

/-- A map of coinvariants admits lifts on fixed cocharacters preserving the dual point. -/
def Preserves (I : PreIndex L) (f : geometric I.T.coinv ⟶ geometric I.T.coinv) : Prop :=
  ∀ ν, ∃ ν₁, push I.T ν₁ = push I.T ν ≫ f ∧ I.κ.val (ofAdd ν₁) = I.κ.val (ofAdd ν)

theorem Preserves.comp {f g : geometric I.T.coinv ⟶ geometric I.T.coinv}
    (hf : Preserves I f) (hg : Preserves I g) : Preserves I (f ≫ g) := by
  intro ν
  obtain ⟨ν₁,hν₁,hν₁'⟩ := hf ν
  obtain ⟨u,hu,hu'⟩ := hg ν₁
  exact ⟨u, by rw [hu,hν₁,Category.assoc], hu'.trans hν₁'⟩

def stabilizer (I : PreIndex L) : Subgroup (MulAut I.T.Target) where
  carrier := {w | ∃ e : geometric I.T.coinv ≅ geometric I.T.coinv,
    (∀ a, atGeom (CommGroupScheme.groupHom e.hom) a = w a) ∧ Preserves I e.hom ∧ Preserves I e.inv}
  one_mem' := by
    have h : Preserves I (𝟙 _) := fun ν => ⟨ν, (Category.comp_id _).symm, rfl⟩
    exact ⟨Iso.refl _, fun a => atGeom_id a, h, h⟩
  mul_mem' := by
    rintro a b ⟨e,he,he₁,he₂⟩ ⟨d,hd,hd₁,hd₂⟩
    refine ⟨d ≪≫ e,fun z => ?_,hd₁.comp he₁,he₂.comp hd₂⟩
    change atGeom (CommGroupScheme.groupHom d.hom ≫ CommGroupScheme.groupHom e.hom) z = _
    rw [WeylPoints.atGeom_comp', hd, he]
    rfl
  inv_mem' := by
    rintro a ⟨e,he,he₁,he₂⟩
    exact ⟨e.symm,PreIndex.atGeom_inv (I := I) (J := I) (w := a) (e := e) he,he₂,he₁⟩

theorem weyl_le_stabilizer (hR : Reduced (I.T.endoPairs I.κ)) : I.Weyl ≤ stabilizer I := by
  apply (Subgroup.closure_le _).mpr
  rintro w ⟨p,hp,hw⟩
  refine ⟨PreIndex.reflIso p (PreIndex.pairing_two hR hp), fun a => ?_, reflection hp, reflection hp⟩
  rw [hw a]
  exact PreIndex.atGeom_reflHom p a

end Langlands.Stabilization.TwistedElliptic.MarkedIndex
