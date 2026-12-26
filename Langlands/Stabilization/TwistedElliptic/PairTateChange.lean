import Langlands.Stabilization.TwistedElliptic.PairTateRelations

/-! # Change of two-cocycle in the Tate construction for pairs -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField groupCohomology
open scoped MonoidalCategory TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.TorusClass

open GroupScheme Elliptic Elliptic.GlobalTateNakayama Elliptic.AdelicLocalization
open Endoscopy Endoscopy.LocalDuality ClassFieldTheory.Global
open _root_.Langlands.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

section Tensor

universe u

variable {R G : Type u} [CommRing R] [Group G] [Fintype G] (A D : Rep.{u} R G)

/-- The zero-cochain in the change of Tate representative. -/
def tateCorrection (b : G → A) (x : D) : A ⊗[R] D := ∑ t : G, b t ⊗ₜ[R] D.ρ t x

theorem tate_change (a a' : cocycles₂ A) (b : G → A)
    (hb : ∀ g h, a (g,h) + b (g * h) = b g + A.ρ g (b h) + a' (g,h))
    (x : D) (g : G) :
    Tate.normZeroCochain A D a x g + tateCorrection A D b x =
      b g ⊗ₜ[R] (∑ t : G, D.ρ t x) + (A ⊗ D).ρ g (tateCorrection A D b x) +
        Tate.normZeroCochain A D a' x g := by
  have shift (f : G → D) : (∑ t : G, f (g * t)) = ∑ t : G, f t :=
    Equiv.sum_comp (Equiv.mulLeft g) f
  have shift' (f : G → A ⊗[R] D) : (∑ t : G, f (g * t)) = ∑ t : G, f t :=
    Equiv.sum_comp (Equiv.mulLeft g) f
  unfold Tate.normZeroCochain tateCorrection
  rw [map_sum, ← shift' (fun t => b t ⊗ₜ[R] D.ρ t x),
    ← shift (fun t => D.ρ t x), TensorProduct.tmul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have he : (A ⊗ D).ρ g (b t ⊗ₜ[R] D.ρ t x) = A.ρ g (b t) ⊗ₜ[R] D.ρ (g * t) x := by
    rw [Rep.ρ_mul (A := D) g t, LinearMap.comp_apply]
    exact TensorProduct.map_tmul (A.ρ g) (D.ρ g) _ _
  rw [he, ← TensorProduct.add_tmul, ← TensorProduct.add_tmul, ← TensorProduct.add_tmul, hb]

end Tensor

namespace AtLevel

attribute [local instance] level_numberField levelFintype

variable {F : Type} [Field F] [NumberField F]
  {S T : CommGroupScheme (Spec (CommRingCat.of F))} (f : S.toGrp ⟶ T.toGrp)
  (E : Level F)
  (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj S).toGrp)
  (ht : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
  (a : cocycles₂ (classRep F E))

attribute [local instance] pairC

variable (a' : cocycles₂ (classRep F E)) (b : Gal(E/F) → classRep F E)
  (hb : ∀ g h, a (g,h) + b (g * h) = b g + (classRep F E).ρ g (b h) + a' (g,h))

/-- First entry of the total boundary witness. -/
def correction₁ (s : latRep F S E) (σ : Gal F) : TorusAdeleQuotient F S :=
  (evalTensor F S E hs (b (resE F E σ) ⊗ₜ s)).toMul

theorem correction₁_lc (s : latRep F S E) : IsLocallyConstant (correction₁ E hs b s) :=
  (resE_isLocallyConstant F E).comp fun g => (evalTensor F S E hs (b g ⊗ₜ s)).toMul

/-- Second entry of the total boundary witness. -/
def correction₀ (x : latRep F T E) : TorusAdeleQuotient F T :=
  (evalTensor F T E ht (tateCorrection (classRep F E) (latRep F T E) b x)).toMul

include hb in
theorem two_change (s : latRep F S E) (hi : ∀ g, (latRep F S E).ρ g s = s) (σ τ : Gal F) :
    σ • correction₁ E hs b s τ * correction₁ E hs b s σ / correction₁ E hs b s (σ * τ) =
      two E hs a s (σ,τ) / two E hs a' s (σ,τ) := by
  rw [div_eq_div_iff_mul_eq_mul, mul_comm (σ • _)]
  simp only [two, correction₁, map_mul]
  apply Additive.ofMul.injective
  rw [ofMul_mul, ofMul_mul, ofMul_mul, ← evalTensor_equivariant_tmul,
    tensorRep_ρ_tmul, hi, ofMul_toMul, ofMul_toMul, ofMul_toMul, ofMul_toMul,
    ← map_add, ← map_add, ← map_add, ← TensorProduct.add_tmul,
    ← TensorProduct.add_tmul, ← TensorProduct.add_tmul, hb]

include hb in
theorem one_change (s : latRep F S E) (x : latRep F T E)
    (hn : post f E s = norm E x) (σ : Gal F) :
    coeffMap f (correction₁ E hs b s σ) * σ • correction₀ E ht b x / correction₀ E ht b x =
      one E ht a x σ / one E ht a' x σ := by
  have he : coeffMap f (correction₁ E hs b s σ) = correction₁ E ht b (post f E s) σ :=
    congrArg Additive.toMul (TorusShaGaloisNatural.evalTensor_natural
      (T := S) (D := T) (Additive.ofMul f) E hs ht (b (resE F E σ) ⊗ₜ s)).symm
  rw [he, hn, div_eq_div_iff_mul_eq_mul]
  unfold correction₁ correction₀ one
  apply Additive.ofMul.injective
  rw [ofMul_mul, ofMul_mul, ofMul_mul, ← evalTensor_equivariant, ofMul_toMul, ofMul_toMul,
    ofMul_toMul, ofMul_toMul, ← map_add, ← map_add, ← map_add]
  exact congrArg (evalTensor F T E ht)
    (tate_change (classRep F E) (latRep F T E) a a' b hb x (resE F E σ)).symm

/-- Equality of the two-cocycle classes suffices for equality of the total classes. -/
theorem total_change (h : H2π (classRep F E) a = H2π (classRep F E) a')
    (s : latRep F S E) (x : latRep F T E)
    (hi : ∀ g, (latRep F S E).ρ g s = s) (hn : post f E s = norm E x) :
    (pair f).classOf (total f E hs ht a s x hi hn) =
      (pair f).classOf (total f E hs ht a' s x hi hn) := by
  obtain ⟨u, hu⟩ := (H2π_eq_H2π_iff a a').mp h
  apply QuotientGroup.eq_iff_div_mem.mpr
  refine ⟨(⟨correction₁ E hs u s, correction₁_lc E hs u s⟩, correction₀ E ht u x),
    Prod.ext ?_ (Prod.ext ?_ (Subsingleton.elim _ _))⟩
  · exact funext fun p => two_change E hs a a' u hu s hi p.1 p.2
  · exact funext fun σ => one_change f E hs ht a a' u hu s x hn σ

theorem compare_eq (hT : IsTorus T.toGrp) (c d : RelativeIdeleCocycle F E)
    (hc : c.cohomologyClass = arithmeticClasses F E)
    (hd : d.cohomologyClass = arithmeticClasses F E) :
    compare f E hs ht c hT hc = compare f E hs ht d hT hd := by
  apply MonoidHom.ext
  intro q
  obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective q
  exact total_change f E hs ht c.toCocycle₂ d.toCocycle₂ (hc.trans hd.symm)
    _ _ p.toAdd.property.1 p.toAdd.property.2

end AtLevel

end Langlands.Stabilization.TwistedElliptic.TorusClass
