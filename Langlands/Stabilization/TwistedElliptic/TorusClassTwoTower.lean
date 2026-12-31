import Langlands.Stabilization.TwistedElliptic.TorusClassTwoLevel
import Langlands.GaloisCohomology.Global.BrauerSequence.HigherDegrees.DegreeThree

/-! # Change of splitting field for degree-two torus classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped MonoidalCategory TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.ClassTwo

open GroupScheme ClassFieldTheory.Global Global Adelic Adelic.ClassBounds

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

attribute [local instance] numberField finiteGroup relativeIdeleClassAction

variable {F : Type u} [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (E L : Level F)

/-- Rational character evaluation divided by the degree of the Galois field. -/
def character : Inv T E →+ DualChars T :=
  (value T E (Module.finrank F E)).comp (Inv T E).subtype.toAddMonoidHom

omit [NumberField F] in
theorem character_zero_iff (hT : IsTorus T.toGrp) (hs : IsSplitTorus (scalarExt T E).toGrp)
    (x : Inv T E) : character T E x = 0 ↔ ∃ y, (action T E).norm y = x.val := by
  have h := value_zero_iff T E hT hs (y := x.val) x.property
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank] at h
  exact h

section Tower

variable [Algebra E L] [IsScalarTower F E L] (hs : IsSplitTorus (scalarExt T E).toGrp)

/-- Extend an invariant cocharacter to a larger field. -/
def extend (hs : IsSplitTorus (scalarExt T E).toGrp) (x : Inv T E) : Inv T L :=
  ⟨cocharacterLattice.towerExtension F E L T x.val, fun g => by
    have he := cocharacterLattice.towerExtension_galois F E L T hs (g.restrictNormal E) g
      (fun a => (AlgEquiv.restrictNormal_commutes g E a).symm) x.val
    exact he.symm.trans (congrArg (cocharacterLattice.towerExtension F E L T)
      (x.property (g.restrictNormal E)))⟩

omit [NumberField F] in
theorem character_extend (x : Inv T E) :
    character T L (Module.finrank E L • extend T E L hs x) = character T E x := by
  change value T L (Module.finrank F L) _ = value T E (Module.finrank F E) _
  rw [← Module.finrank_mul_finrank F E L, mul_comm]
  have : FiniteDimensional E L := Module.Finite.of_restrictScalars_finite F E L
  exact value_tower T E L _ _ Module.finrank_pos x.val

variable [IsScalarTower E L (AlgebraicClosure F)]

theorem ev_extend (x : Inv T E) (σ τ : Gal F) :
    ev T E hs (tensor T E x (res E σ, res E τ)) =
      ev T L (isSplitTorus_tower T E L hs)
        (ideleClassInclusionLinear F E L (coc E
          (AlgEquiv.restrictNormalHom E (res L σ), AlgEquiv.restrictNormalHom E (res L τ)))
          ⊗ₜ[ULift.{u} ℤ] ((extend T E L hs x).val : D T L)) := by
  have hr (g : Gal F) : AlgEquiv.restrictNormalHom E (res L g) = res E g :=
    restrictNormal_restrictNormal_tower E L g
  rw [hr, hr]
  have h := tensorValue_tower T E L hs (tensor T E x (res E σ, res E τ))
  unfold tensor at h
  erw [TensorProduct.map_tmul] at h
  exact h.symm

/-- A primitive for the difference of the two fundamental tensors, with
values already in the representation over the larger field. -/
theorem correction (x : Inv T E) :
    ∃ b : (L ≃ₐ[F] L) → V T L, ∀ σ τ : Gal F,
      ev T L (isSplitTorus_tower T E L hs) ((V T L).ρ (res L σ) (b (res L τ)) -
        b (res L σ * res L τ) + b (res L σ)) =
      ev T E hs (tensor T E x (res E σ, res E τ)) -
        ev T L (isSplitTorus_tower T E L hs)
          (tensor T L (Module.finrank E L • extend T E L hs x) (res L σ, res L τ)) := by
  obtain ⟨b, hb⟩ := toCocycle₂_inflation E L (fundamental E) (fundamental L)
    (fundamental_spec E) (fundamental_spec L)
  let t := extend T E L hs x
  let ht := isSplitTorus_tower T E L hs
  let m := Module.finrank E L
  refine ⟨fun g => b g ⊗ₜ[ULift.{u} ℤ] (t.val : D T L), ?_⟩
  intro σ τ
  change _ = ev T E hs (tensor T E x (res E σ, res E τ)) -
    ev T L ht (tensor T L (m • t) (res L σ, res L τ))
  rw [ev_extend T E L hs, ← map_sub]
  apply congrArg (ev T L ht)
  rw [tensor_act]
  have e : ideleClassInclusionLinear F E L (coc E
      (AlgEquiv.restrictNormalHom E (res L σ), AlgEquiv.restrictNormalHom E (res L τ))) =
      m • coc L (res L σ, res L τ) + ((C L).ρ (res L σ) (b (res L τ)) -
        b (res L σ * res L τ) + b (res L σ)) := hb _ _
  rw [e, TensorProduct.add_tmul, TensorProduct.add_tmul, TensorProduct.sub_tmul,
    TensorProduct.smul_tmul]
  exact (add_sub_cancel_left _ _).symm

/-- Inflation multiplies the parameter by the relative degree. -/
theorem point_extend (x : Inv T E) :
    point T L (isSplitTorus_tower T E L hs) (Module.finrank E L • extend T E L hs x) =
      point T E hs x := by
  obtain ⟨b, hb⟩ := correction T E L hs x
  exact congrArg Additive.ofMul (class_eq T L (isSplitTorus_tower T E L hs)
    (cycle T E hs x) (cycle T L (isSplitTorus_tower T E L hs)
      (Module.finrank E L • extend T E L hs x)) b hb).symm

end Tower

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open GaloisCohomology AdelicFunctoriality CompletionPadic
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

/-- The degrees of finite Galois overfields can absorb any given denominator. -/
theorem larger (n : ℕ) (hn : 0 < n) :
    ∃ L : Level F, E ≤ L ∧ n ∣ Module.finrank F L := by
  obtain ⟨v⟩ := nonempty_heightOneSpectrum F
  obtain ⟨L, hL, hg, hEL, hdvd⟩ := exists_le_localDegreesDvd E.1 v n hn.ne'
  have : NumberField L := NumberField.of_module_finite F L
  have := (placeAbove L v).2
  exact ⟨.mk L, hEL, (hdvd (placeAbove L v).1).trans (localDegree_dvd v (placeAbove L v).1)⟩

theorem character_surjective (hT : IsTorus T.toGrp) (f : DualChars T) :
    ∃ (L : Level F), IsSplitTorus (scalarExt T L).toGrp ∧ ∃ x, character T L x = f := by
  obtain ⟨E, hE⟩ := exists_finiteGalois_isSplitTorus T hT
  obtain ⟨d, hd, y, hy, he⟩ := exists_value T E hT (hE E le_rfl) f
  obtain ⟨L, hEL, m, hm⟩ := larger E d hd
  let : Algebra E L := (IntermediateField.inclusion (show E.1 ≤ L.1 from hEL)).toAlgebra
  have : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hm' : 0 < m := Nat.pos_of_ne_zero (by
    intro h
    have hp : 0 < Module.finrank F L := Module.finrank_pos
    simp [hm, h] at hp)
  refine ⟨L, hE L hEL, m • extend T E L (hE E le_rfl) ⟨y, hy⟩, ?_⟩
  change value T L (Module.finrank F L) _ = _
  rw [hm, mul_comm]
  exact (value_tower T E L d m hm' y).trans he

end Langlands.Stabilization.TwistedElliptic.ClassTwo
