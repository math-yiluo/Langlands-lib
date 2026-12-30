import Langlands.GroupScheme.Rational.GaloisIdealDescent
import Langlands.Algebra.BrauerCorestriction.GaloisDescent
import Langlands.AlgebraicGeometry.EtaleEquivalenceRelationKernelPair
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Topology.LocallyConstant.Basic

/-! # Affine descent for a Galois action on a scalar extension -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Topology

universe u

namespace Langlands.Stabilization.TwistedElliptic.InnerDescent

open GroupScheme GaloisDescent

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Algebra

variable {F K A : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]
  [CommRing A] [Algebra K A] [Algebra F A] [IsScalarTower F K A]
  (ρ : SemilinearAlgAction F K A)

/-- The kernel is extended from its contraction, which vanishes. -/
theorem descent_injective : Function.Injective ρ.descentAlgHom := by
  let B := ρ.fixedSubalgebra
  let J : Ideal (K ⊗[F] B) := RingHom.ker ρ.descentAlgHom
  have hJ (σ : K ≃ₐ[F] K) (z : K ⊗[F] B) (hz : z ∈ J) :
      TensorGaloisPoint.coefficientConjugate F K B σ z ∈ J := by
    have he (x : K ⊗[F] B) :
        ρ.descentAlgHom (TensorGaloisPoint.coefficientConjugate F K B σ x) =
          ρ.act σ (ρ.descentAlgHom x) := by
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul k b =>
        rw [TensorGaloisPoint.coefficientConjugate_tmul, ρ.descentAlgHom_tmul,
          ρ.descentAlgHom_tmul, ρ.act_smul, show ρ.act σ b.val = b.val from b.property σ]
    change ρ.descentAlgHom z = 0 at hz
    change ρ.descentAlgHom _ = 0
    rw [he, hz, map_zero]
  have hg : GaloisIdealDescent.groundIdeal F K B J = ⊥ := by
    apply bot_unique
    intro b hb
    change ρ.descentAlgHom ((1 : K) ⊗ₜ[F] b) = 0 at hb
    rw [ρ.descentAlgHom_tmul, one_smul] at hb
    exact Ideal.mem_bot.mpr (Subtype.ext hb)
  apply (RingHom.injective_iff_ker_eq_bot ρ.descentAlgHom).2
  change J = ⊥
  rw [← GaloisIdealDescent.map_groundIdeal_eq F K B J hJ, hg, Ideal.map_bot]

/-- Expand a vector with open stabilizer in terms of invariant traces, using
only a finite Galois subextension. -/
theorem mem_range_of_open (x : A) (hx : {σ | ρ.act σ x = x} ∈ 𝓝 1) :
    x ∈ ρ.descentAlgHom.range := by
  classical
  obtain ⟨E, hE⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois
    (k := F) (K := K) _).mp hx
  let r : (K ≃ₐ[F] K) →* (E ≃ₐ[F] E) := AlgEquiv.restrictNormalHom E
  let s (g : E ≃ₐ[F] E) := g.liftNormal K
  have hs (g) : r (s g) = g := g.restrict_liftNormal K
  have he (σ τ : K ≃ₐ[F] K) (h : r σ = r τ) : ρ.act σ x = ρ.act τ x := by
    have hm : τ⁻¹ * σ ∈ E.toIntermediateField.fixingSubgroup := by
      rw [← IntermediateField.restrictNormalHom_ker E.toIntermediateField]
      change r (τ⁻¹ * σ) = 1
      rw [map_mul, map_inv, h, inv_mul_cancel]
    have hx' : ρ.act (τ⁻¹ * σ) x = x := hE hm
    rw [← mul_inv_cancel_left τ σ, ρ.mul_act, hx']
  let i := algebraMap (↥E) K
  let y (a : E) := ∑ g : E ≃ₐ[F] E, i (g a) • ρ.act (s g) x
  have hy (a : E) : y a ∈ ρ.fixedSubalgebra := by
    intro σ
    unfold y
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft (r σ)) _ _ fun g => ?_
    have hi (b : E) : σ (i b) = i (r σ b) := (σ.restrictNormal_commutes E b).symm
    rw [ρ.act_smul, hi, ← ρ.mul_act, he (σ * s g) (s (r σ * g)) (by rw [map_mul, hs, hs])]
    rfl
  have hsum : (∑ h, i (galCoeff F E h) • y (galBasis F E h)) = x := by
    simp only [y, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hcoeff (g : E ≃ₐ[F] E) :
        (∑ h, i (galCoeff F E h) * i (g (galBasis F E h))) = if g = 1 then 1 else 0 := by
      simp only [mul_comm (i (galCoeff F E _)), ← map_mul, ← map_sum,
        sum_galBasis_mul_galCoeff, apply_ite i, map_one, map_zero]
    simp only [← Finset.sum_smul, hcoeff, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [he (s 1) 1 (by rw [hs, map_one]), ρ.one_act]
  refine ⟨∑ h, i (galCoeff F E h) ⊗ₜ[F] (⟨_, hy (galBasis F E h)⟩ : ρ.fixedSubalgebra), ?_⟩
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun h _ => ?_) hsum
  exact ρ.descentAlgHom_tmul (i (galCoeff F E h)) ⟨_, hy (galBasis F E h)⟩

end Algebra

/-- The two pullback maps on functions generate the coordinate ring. -/
private theorem pushout_range {A B C D : CommRingCat.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {i : B ⟶ D} {j : C ⟶ D} (h : IsPushout f g i j) (R : Subring D)
    (hi : ∀ x, i.hom x ∈ R) (hj : ∀ y, j.hom y ∈ R) (d : D) : d ∈ R := by
  let incl := CommRingCat.ofHom R.subtype
  let a := CommRingCat.ofHom (i.hom.codRestrict R hi)
  let b := CommRingCat.ofHom (j.hom.codRestrict R hj)
  have hw : f ≫ a = g ≫ b := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact Subtype.ext (congrArg (fun e : A ⟶ D => e.hom x) h.w)
  have he : h.desc a b hw ≫ incl = 𝟙 D := by
    apply h.hom_ext
    · rw [← Category.assoc, h.inl_desc, Category.comp_id]
      rfl
    · rw [← Category.assoc, h.inr_desc, Category.comp_id]
      rfl
  have hd : ((h.desc a b hw).hom d).val = d := congrArg (fun e : D ⟶ D => e.hom d) he
  rw [← hd]
  exact ((h.desc a b hw).hom d).property

section Schemes

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]

local notation "S" => Spec (CommRingCat.of F)
local notation "V" => Spec (CommRingCat.of K)
local notation "baseMap" => Spec.map (CommRingCat.ofHom (algebraMap F K))

/-- A Galois invariant geometric point on an affine scheme descends. -/
theorem fixed_point {Y : Scheme.{u}} [IsAffine Y] (x : V ⟶ Y)
    (hx : ∀ σ : K ≃ₐ[F] K, Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫ x = x) :
    ∃ y : S ⟶ Y, baseMap ≫ y = x := by
  let a := Spec.preimage (x ≫ Y.isoSpec.hom)
  have ha (t : Γ(Y, ⊤)) : a.hom t ∈ Set.range (algebraMap F K) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    have he : a ≫ CommRingCat.ofHom σ.toRingEquiv.toRingHom = a := by
      apply Spec.map_injective
      rw [Spec.map_comp, show Spec.map a = _ from Spec.map_preimage _, ← Category.assoc, hx]
    exact congrArg (fun f => f.hom t) he
  choose d₀ hd₀ using ha
  let d : Γ(Y, ⊤) →+* F := {
    toFun := d₀
    map_one' := (algebraMap F K).injective (by rw [hd₀, map_one, map_one])
    map_mul' := fun u v => (algebraMap F K).injective (by rw [hd₀, map_mul, map_mul, hd₀, hd₀])
    map_zero' := (algebraMap F K).injective (by rw [hd₀, map_zero, map_zero])
    map_add' := fun u v => (algebraMap F K).injective (by rw [hd₀, map_add, map_add, hd₀, hd₀]) }
  refine ⟨Spec.map (CommRingCat.ofHom d) ≫ Y.isoSpec.inv, ?_⟩
  have hd : CommRingCat.ofHom d ≫ CommRingCat.ofHom (algebraMap F K) = a := by
    ext t
    exact hd₀ t
  rw [← Category.assoc, ← Spec.map_comp, hd, show Spec.map a = _ from Spec.map_preimage _,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

set_option maxHeartbeats 900000 in
/-- Descend an affine scalar extension with a semilinear action whose
projection to the original scheme depends locally constantly on the automorphism. -/
theorem descend {P X : Scheme.{u}} [IsAffine P] [IsAffine X]
    {p : P ⟶ V} {x : P ⟶ X} {f : X ⟶ S} (hp : IsPullback p x baseMap f)
    (α : (K ≃ₐ[F] K) → (P ⟶ P))
    (h₁ : α 1 = 𝟙 P) (hm : ∀ σ τ, α (σ * τ) = α σ ≫ α τ)
    (hc : ∀ σ, α σ ≫ p = p ≫ Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom))
    (hl : IsLocallyConstant (fun σ => α σ ≫ x)) :
    ∃ (Y : Scheme.{u}) (_ : IsAffine Y) (g : Y ⟶ S) (q : P ⟶ Y),
      IsPullback p q baseMap g ∧ (∀ σ, α σ ≫ q = q) ∧
      ∀ (Z : Scheme.{u}) [IsAffine Z] (u : P ⟶ Z),
        (∀ σ, α σ ≫ u = u) → ∃ v : Y ⟶ Z, q ≫ v = u := by
  let i := (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ p.appTop
  let : Algebra K Γ(P, ⊤) := i.hom.toAlgebra
  let : Algebra F Γ(P, ⊤) := (i.hom.comp (algebraMap F K)).toAlgebra
  let : IsScalarTower F K Γ(P, ⊤) := IsScalarTower.of_algebraMap_eq' rfl
  have hi (σ : K ≃ₐ[F] K) : i ≫ (α σ).appTop = CommRingCat.ofHom σ.toRingEquiv.toRingHom ≫ i := by
    dsimp only [i]
    rw [Category.assoc, ← Scheme.Hom.comp_appTop, hc, Scheme.Hom.comp_appTop,
      ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  let ρ : SemilinearAlgAction F K Γ(P, ⊤) := {
    act := fun σ => (α σ).appTop.hom.toAddMonoidHom
    one_act := by intro a; rw [h₁, Scheme.Hom.id_appTop]; rfl
    mul_act := by intro σ τ a; rw [hm, Scheme.Hom.comp_appTop]; rfl
    act_smul := by
      intro σ k a
      have he : (α σ).appTop.hom (algebraMap K Γ(P, ⊤) k) =
          algebraMap K Γ(P, ⊤) (σ k) := congrArg (fun e => e.hom k) (hi σ)
      change (α σ).appTop.hom (k • a) = σ k • (α σ).appTop.hom a
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, he]
    act_one := fun σ => map_one (α σ).appTop.hom
    act_mul := fun σ a c => map_mul (α σ).appTop.hom a c }
  have hsur : Function.Surjective ρ.descentAlgHom := by
    intro a
    apply pushout_range (isPushout_appTop_of_isPullback hp) ρ.descentAlgHom.range.toSubring _ _ a
    · intro k
      have he : p.appTop = (Scheme.ΓSpecIso (CommRingCat.of K)).hom ≫ i := by
        simp only [i, Iso.hom_inv_id_assoc]
      rw [he]
      exact ρ.descentAlgHom.range.algebraMap_mem _
    · intro c
      apply mem_range_of_open ρ
      apply Filter.mem_of_superset ((hl.isOpen_fiber x).mem_nhds (show α 1 ≫ x = x by rw [h₁, Category.id_comp]))
      intro σ hσ
      exact congrArg (fun e : P ⟶ X => e.appTop.hom c) hσ
  let R := ρ.fixedSubalgebra
  let j := CommRingCat.ofHom R.val.toRingHom
  let g := Spec.map (CommRingCat.ofHom (algebraMap F R))
  let q := P.isoSpec.hom ≫ Spec.map j
  have hpo := Langlands.AlgebraicGeometry.CommRingCat.isPushout_of_bijective i.hom
    R.val.toRingHom ρ.descentAlgHom.toRingHom
    (fun k y => (ρ.descentAlgHom_tmul k y).trans (Algebra.smul_def k y.val))
    ⟨descent_injective ρ, hsur⟩
  refine ⟨Spec (CommRingCat.of R), inferInstance, g, q, ?_, ?_, ?_⟩
  · have hpb := isPullback_SpecMap_of_isPushout _ _ _ _ hpo
    refine hpb.of_iso P.isoSpec.symm (.refl _) (.refl _) (.refl _) ?_ ?_ ?_ ?_
    · change Spec.map i ≫ 𝟙 _ = P.isoSpec.inv ≫ p
      rw [Category.comp_id, Iso.eq_inv_comp]
      dsimp only [i]
      rw [Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality,
        Category.assoc, Scheme.isoSpec_Spec_hom, ← Spec.map_comp, Iso.inv_hom_id,
        Spec.map_id, Category.comp_id]
    · simp only [Iso.refl_hom, Iso.symm_hom, q, j, Iso.inv_hom_id_assoc, Category.comp_id]
    · simp
    · simp [g]
  · intro σ
    have hj : j ≫ (α σ).appTop = j := by ext a; exact a.property σ
    unfold q
    rw [← Category.assoc, ← Scheme.isoSpec_hom_naturality, Category.assoc, ← Spec.map_comp, hj]
  · intro Z _ u hu
    have hu' (a : Γ(Z, ⊤)) : u.appTop.hom a ∈ R := fun σ =>
      congrArg (fun e : P ⟶ Z => e.appTop.hom a) (hu σ)
    let d := CommRingCat.ofHom (u.appTop.hom.codRestrict R hu')
    refine ⟨Spec.map d ≫ Z.isoSpec.inv, ?_⟩
    have hd : d ≫ j = u.appTop := rfl
    unfold q
    rw [Category.assoc, ← Category.assoc (Spec.map j), ← Spec.map_comp, hd,
      ← Category.assoc, Scheme.isoSpec_hom_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Schemes
end Langlands.Stabilization.TwistedElliptic.InnerDescent
