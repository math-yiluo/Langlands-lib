import Langlands.Stabilization.TwistedElliptic.TorusClassTwoTower

/-! # Finite lifts of degree-two cocycles and primitives -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField groupCohomology

namespace Langlands.Stabilization.TwistedElliptic.ClassTwo

open GroupScheme Adelic Adelic.ClassBounds

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

attribute [local instance] numberField finiteGroup

variable {F : Type u} [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (hT : IsTorus T.toGrp) (E : Level F)

include hT

/-- Lift a locally constant one-cochain to some level containing `E`.
The bound on the level controls both its arguments and its values. -/
theorem lift_one (u : Gal F → Classes T) (hu : IsLocallyConstant u) :
    ∃ L : Level F, E ≤ L ∧ ∀ hs : IsSplitTorus (scalarExt T L).toGrp,
      ∃ w : (L ≃ₐ[F] L) → V T L, ∀ σ, ev T L hs (w (res L σ)) = Additive.ofMul (u σ) := by
  classical
  have := SplittingAssembly.isAffine_of_isTorus _ hT
  have := locallyOfFiniteType_of_isTorus hT
  obtain ⟨A, hA⟩ := GaloisCohomology.Local.exists_finiteGalois_rightInvariant F
    (AlgebraicClosure F) hu
  obtain ⟨L, hL, h⟩ := exists_levelClass_finset T (E ⊔ A) hu.range_finite.toFinset
  refine ⟨L, le_trans le_sup_left hL, fun hs => ?_⟩
  choose s hs' using res_surjective L
  have hv (g : L ≃ₐ[F] L) : Additive.ofMul (u (s g)) ∈ (ev T L hs).range := by
    obtain ⟨p, hp⟩ := h _ (hu.range_finite.mem_toFinset.mpr ⟨s g, rfl⟩)
    rw [← hp]
    exact levelClass_mem_range_tensorValue T L.1 hs p
  choose w hw using hv
  refine ⟨w, fun σ => (hw _).trans (congrArg Additive.ofMul ?_)⟩
  have hAL : A ≤ L := le_trans le_sup_right hL
  exact eq_of_restrictNormalHom_eq A.1 L.1 hAL hA (hs' _)

/-- Lift a locally constant cocycle to a tensor cocycle over a splitting field. -/
theorem lift_two (z : (Complex T).cycles) :
    ∃ (L : Level F) (hs : IsSplitTorus (scalarExt T L).toGrp) (w : cocycles₂ (V T L)),
      ∀ σ τ : Gal F, ev T L hs (w (res L σ, res L τ)) = Additive.ofMul (z.val.1 (σ, τ)) := by
  classical
  have := SplittingAssembly.isAffine_of_isTorus _ hT
  have := locallyOfFiniteType_of_isTorus hT
  let u : Gal F × Gal F → Classes T := z.val.1
  have hu : IsLocallyConstant u := z.property.1
  obtain ⟨A, hA⟩ := Endoscopy.Rigid.AnisotropicTorusH2.exists_finiteGalois_rightInvariant₂ F
    (AlgebraicClosure F) hu
  obtain ⟨B, hB⟩ := exists_finiteGalois_isSplitTorus T hT
  obtain ⟨L, hL, h⟩ := exists_levelClass_finset T (A ⊔ B) hu.range_finite.toFinset
  have hs := hB L (le_trans le_sup_right hL)
  choose s hs' using res_surjective L
  have hv (p : (L ≃ₐ[F] L) × (L ≃ₐ[F] L)) :
      Additive.ofMul (u (s p.1, s p.2)) ∈ (ev T L hs).range := by
    obtain ⟨q, hq⟩ := h _ (hu.range_finite.mem_toFinset.mpr ⟨(s p.1, s p.2), rfl⟩)
    rw [← hq]
    exact levelClass_mem_range_tensorValue T L.1 hs q
  choose w hw using hv
  have he (σ τ : Gal F) : ev T L hs (w (res L σ, res L τ)) = Additive.ofMul (u (σ,τ)) := by
    refine (hw _).trans (congrArg Additive.ofMul ?_)
    have hAL : A.1 ≤ L.1 := show A ≤ L from le_trans le_sup_left hL
    exact GaloisCohomology.Local.eq_of_restrictNormal_eq hA L.1
      (IntermediateField.fixingSubgroup_le hAL) (hs' _) (hs' _)
  refine ⟨L, hs, ⟨w, ?_⟩, he⟩
  rw [mem_cocycles₂_iff]
  intro g k j
  obtain ⟨σ, rfl⟩ := res_surjective L g
  obtain ⟨τ, rfl⟩ := res_surjective L k
  obtain ⟨υ, rfl⟩ := res_surjective L j
  apply ev_inj T L hs hT
  rw [← map_mul, ← map_mul, map_add, map_add, equivariance, he, he, he, he, toMul_ofMul,
    ← ofMul_mul, ← ofMul_mul]
  exact congrArg Additive.ofMul (z.property.2.2.1 σ τ υ).symm

theorem point_surjective (z : Second T) :
    ∃ (L : Level F) (hs : IsSplitTorus (scalarExt T L).toGrp) (x : Inv T L), point T L hs x = z := by
  obtain ⟨v, hv⟩ := QuotientGroup.mk_surjective z.toMul
  obtain ⟨L, hs, w, hw⟩ := lift_two T hT v
  obtain ⟨x, hx⟩ := point_of_tensor T L hs v w hw
  exact ⟨L, hs, x, hx.trans (congrArg Additive.ofMul hv)⟩

theorem character_eq_zero (hs : IsSplitTorus (scalarExt T E).toGrp) (x : Inv T E)
    (hx : point T E hs x = 0) : character T E x = 0 := by
  change (QuotientGroup.mk (cycle T E hs x) : (Complex T).H0) = 1 at hx
  obtain ⟨⟨u, _⟩, hu⟩ := (QuotientGroup.eq_one_iff _).mp hx
  obtain ⟨L, hEL, hw⟩ := lift_one T hT E u u.isLocallyConstant
  let : Algebra E L := (IntermediateField.inclusion (show E.1 ≤ L.1 from hEL)).toAlgebra
  have : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E L (AlgebraicClosure F) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ht := isSplitTorus_tower T E L hs
  obtain ⟨w, hw⟩ := hw ht
  obtain ⟨b, hb⟩ := correction T E L hs x
  rw [← character_extend T E L hs x, character_zero_iff T L hT ht]
  apply norm_of_primitive T L ht hT _ (w - b)
  intro σ τ
  have hu' : classAction T σ (u τ) * u σ / u (σ * τ) =
      (ev T E hs (tensor T E x (res E σ, res E τ))).toMul :=
    congrFun (congrArg Prod.fst hu) (σ, τ)
  have hd : ev T L ht ((V T L).ρ (res L σ) (w (res L τ)) -
      w (res L σ * res L τ) + w (res L σ)) = ev T E hs (tensor T E x (res E σ, res E τ)) := by
    rw [← map_mul, sub_add_eq_add_sub, map_sub, map_add, equivariance, hw, hw, hw,
      toMul_ofMul, ← ofMul_mul, ← ofMul_div, hu', ofMul_toMul]
  simp only [Pi.sub_apply, map_sub (V T L |>.ρ _)]
  rw [sub_sub_sub_comm, sub_add_sub_comm, map_sub, hd, hb, sub_sub_cancel]

theorem point_zero_iff (hs : IsSplitTorus (scalarExt T E).toGrp) (x : Inv T E) :
    point T E hs x = 0 ↔ character T E x = 0 :=
  ⟨character_eq_zero T hT E hs x,
    fun h => point_of_norm T E hs x ((character_zero_iff T E hT hs x).mp h)⟩

end Langlands.Stabilization.TwistedElliptic.ClassTwo
