import Langlands.Stabilization.TwistedElliptic.TorusClassTate

/-! # Finite-level Tate cocycles of the shifted pair -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField groupCohomology
open scoped MonoidalCategory TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.TorusClass

open GroupScheme Elliptic Elliptic.GlobalTateNakayama Elliptic.AdelicLocalization
open Endoscopy Endoscopy.LocalDuality ClassFieldTheory.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

section Tensor

universe u

variable {R G : Type u} [CommRing R] [Group G] [Fintype G] (A D : Rep.{u} R G)

/-- Retain the norm term in the degree minus one Tate calculation. -/
theorem tate_boundary (a : cocycles₂ A) (x : D) (g h : G) :
    (A ⊗ D).ρ g (Tate.normZeroCochain A D a x h) + Tate.normZeroCochain A D a x g =
      a (g,h) ⊗ₜ[R] (∑ t : G, D.ρ t x) + Tate.normZeroCochain A D a x (g * h) := by
  have had (t : G) : A.ρ g (a (h,t)) - a (g * h,t) + a (g,h * t) = a (g,h) :=
    sub_eq_zero.mp ((mem_cocycles₂_def (A := A) a).mp a.property g h t)
  have shift (k : G) (b : G → D) : (∑ t : G, b (k * t)) = ∑ t : G, b t :=
    Equiv.sum_comp (Equiv.mulLeft k) b
  have hs (b : G → A ⊗[R] D) : (∑ t : G, b (h * t)) = ∑ t : G, b t :=
    Equiv.sum_comp (Equiv.mulLeft h) b
  unfold Tate.normZeroCochain
  rw [map_sum, ← hs (fun t => a (g,t) ⊗ₜ[R] D.ρ (g * t) x),
    ← shift (g * h) (fun t => D.ρ t x), TensorProduct.tmul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have he : (A ⊗ D).ρ g (a (h,t) ⊗ₜ[R] D.ρ (h * t) x) =
      A.ρ g (a (h,t)) ⊗ₜ[R] D.ρ (g * (h * t)) x := by
    rw [Rep.ρ_mul (A := D) g (h * t), LinearMap.comp_apply]
    exact TensorProduct.map_tmul (A.ρ g) (D.ρ g) _ _
  rw [he, mul_assoc, ← TensorProduct.add_tmul, ← TensorProduct.add_tmul]
  have hh : A.ρ g (a (h,t)) + a (g,h * t) = a (g,h) + a (g * h,t) := by
    rw [← had t]
    abel
  rw [hh]

end Tensor

namespace AtLevel

attribute [local instance] level_numberField levelFintype

variable {F : Type} [Field F] [NumberField F]
  {S T : CommGroupScheme (Spec (CommRingCat.of F))} (f : S.toGrp ⟶ T.toGrp)
  (E : Level F)
  (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj S).toGrp)
  (ht : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
  (a : cocycles₂ (classRep F E))

local instance pairC : Subsingleton (pair f).C := inferInstanceAs (Subsingleton PUnit)

abbrev post := TorusShaLattice.postcomp S (D := T) (Additive.ofMul f) E

def norm (x : latRep F T E) : latRep F T E := ∑ g : Gal(E/F), (latRep F T E).ρ g x

omit [NumberField F] in
theorem norm_invariant (x : latRep F T E) (g : Gal(E/F)) :
    (latRep F T E).ρ g (norm E x) = norm E x := by
  unfold norm
  rw [map_sum, ← Equiv.sum_comp (Equiv.mulLeft g) (fun t => (latRep F T E).ρ t x)]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact (LinearMap.congr_fun (Rep.ρ_mul (A := latRep F T E) g t) x).symm

omit [NumberField F] in
theorem post_norm (s : latRep F S E) : post f E (norm E s) = norm E (post f E s) := by
  unfold norm
  rw [map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  exact (cocharacterLattice.galoisRepresentation_postcompose F E
    (G := S) (H := T) (Additive.ofMul f) g s).symm

/-- The two-cochain obtained by evaluating the tensor of the
fundamental cocycle with a cocharacter. -/
def two (s : latRep F S E) (p : Gal F × Gal F) : TorusAdeleQuotient F S :=
  (evalTensor F S E hs (a (resE F E p.1, resE F E p.2) ⊗ₜ s)).toMul

/-- The one-cochain of the Tate formula, without a norm-zero condition. -/
def one (x : latRep F T E) (σ : Gal F) : TorusAdeleQuotient F T :=
  (evalTensor F T E ht
    (Tate.normZeroCochain (classRep F E) (latRep F T E) a x (resE F E σ))).toMul

theorem two_lc (s : latRep F S E) : IsLocallyConstant (two E hs a s) := by
  have hr := resE_isLocallyConstant F E
  exact ((hr.comp_continuous (continuous_fst (Y := Gal F))).prodMk
    (hr.comp_continuous (continuous_snd (X := Gal F)))).comp
      (fun p => (evalTensor F S E hs (a p ⊗ₜ s)).toMul)

theorem one_lc (x : latRep F T E) : IsLocallyConstant (one E ht a x) :=
  (resE_isLocallyConstant F E).comp fun g => (evalTensor F T E ht
    (Tate.normZeroCochain (classRep F E) (latRep F T E) a x g)).toMul

theorem two_map (s : latRep F S E) (p : Gal F × Gal F) :
    coeffMap f (two E hs a s p) = two E ht a (post f E s) p := by
  exact congrArg Additive.toMul (TorusShaGaloisNatural.evalTensor_natural
    (T := S) (D := T) (Additive.ofMul f) E hs ht (a (resE F E p.1, resE F E p.2) ⊗ₜ s)).symm

theorem one_map (s : latRep F S E) (σ : Gal F) :
    coeffMap f (one E hs a s σ) = one E ht a (post f E s) σ := by
  let p : S ⟶ T := Additive.ofMul f
  have he : (𝟙 (classRep F E) ⊗ₘ TorusShaLattice.latticeMap S p E).hom
      (Tate.normZeroCochain (classRep F E) (latRep F S E) a s (resE F E σ)) =
      Tate.normZeroCochain (classRep F E) (latRep F T E) a (post f E s) (resE F E σ) := by
    unfold Tate.normZeroCochain
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    refine congrArg (fun x : latRep F T E => a (resE F E σ, t) ⊗ₜ x)
      (cocharacterLattice.galoisRepresentation_postcompose F E p (resE F E σ * t) s).symm
  unfold one
  rw [← he, TorusShaGaloisNatural.evalTensor_natural p E hs ht]
  rfl

theorem two_cocycle (s : latRep F S E) (hi : ∀ g, (latRep F S E).ρ g s = s)
    (σ τ υ : Gal F) :
    σ • two E hs a s (τ,υ) * two E hs a s (σ,τ * υ) =
      two E hs a s (σ * τ,υ) * two E hs a s (σ,τ) := by
  have ha (g h t : Gal(E/F)) :
      (classRep F E).ρ g (a (h,t)) + a (g,h * t) = a (g * h,t) + a (g,h) := by
    have hh := sub_eq_zero.mp ((mem_cocycles₂_def (A := classRep F E) a).mp a.property g h t)
    rw [← hh]
    abel
  simp only [two, map_mul]
  apply Additive.ofMul.injective
  rw [ofMul_mul, ofMul_mul, ← evalTensor_equivariant_tmul,
    tensorRep_ρ_tmul, hi, ofMul_toMul, ofMul_toMul,
    ofMul_toMul, ← map_add, ← map_add, ← TensorProduct.add_tmul,
    ← TensorProduct.add_tmul, ha]

theorem one_boundary (x : latRep F T E) (σ τ : Gal F) :
    σ • one E ht a x τ * one E ht a x σ =
      two E ht a (norm E x) (σ,τ) * one E ht a x (σ * τ) := by
  simp only [one, two, map_mul]
  apply Additive.ofMul.injective
  rw [ofMul_mul, ofMul_mul, ← evalTensor_equivariant,
    ofMul_toMul, ofMul_toMul, ofMul_toMul,
    ← map_add, ← map_add]
  exact congrArg (evalTensor F T E ht) (tate_boundary (classRep F E) (latRep F T E)
    a x (resE F E σ) (resE F E τ))

/-- The total cocycle attached to an invariant lift of the norm. -/
def total (s : latRep F S E) (x : latRep F T E)
    (hi : ∀ g, (latRep F S E).ρ g s = s) (hn : post f E s = norm E x) :
    (pair f).cycles :=
  ⟨(two E hs a s, one E ht a x, 1), two_lc E hs a s, one_lc E ht a x,
    two_cocycle E hs a s hi, fun σ τ => by
      change σ • one E ht a x τ * one E ht a x σ =
        coeffMap f (two E hs a s (σ,τ)) * one E ht a x (σ * τ)
      rw [two_map, hn, one_boundary], fun _ => Subsingleton.elim _ _⟩

/-- The norm relation is the boundary of the Tate one-cochain on the
source torus. -/
theorem total_norm (s : latRep F S E) :
    (pair f).classOf (total f E hs ht a (norm E s) (post f E s)
      (norm_invariant E s) (post_norm f E s)) = 1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  refine ⟨(⟨one E hs a s, one_lc E hs a s⟩, 1),
    Prod.ext ?_ (Prod.ext ?_ (Subsingleton.elim _ _))⟩
  · funext p
    exact div_eq_iff_eq_mul.mpr (one_boundary E hs a s p.1 p.2)
  · funext σ
    change coeffMap f (one E hs a s σ) * σ • (1 : TorusAdeleQuotient F T) / 1 =
      one E ht a (post f E s) σ
    rw [smul_one, mul_one, div_one, one_map]

end AtLevel

end Langlands.Stabilization.TwistedElliptic.TorusClass
