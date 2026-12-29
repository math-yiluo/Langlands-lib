import Langlands.Stabilization.TwistedElliptic.ClassicalHasse
import Langlands.Stabilization.TwistedElliptic.CocenterOrder
import Langlands.GroupScheme.AlgebraicFundamentalGroupComparisonProof
import Langlands.GroupScheme.Torus.CocharacterFieldTransport

/-! The action on the algebraic fundamental group from a splitting field of any maximal torus. -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GroupScheme.Quaternionic AlgebraicFundamentalGroup Singular Elliptic Coefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {F : Type} [Field F] [NumberField F]
  {G D I : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  (hG : IsConnectedReductive G) (hi : IsMaximalTorus i)

local notation "K" => AlgebraicClosure F

omit [NumberField F] in
/-- Projection to the chosen fundamental group from an arbitrary maximal torus. -/
def torusProjection :
    cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T) →ₗ[ℤ]
      fundamentalGroup F G K hG :=
  let b := chosenChoice F G hG
  let a : Choice F G := { b with torus := T, inclusion := i, isMaximal := hi }
  (a.comparison K b).comp (a.projection K)

theorem torusProjection_surjective : Function.Surjective (torusProjection hG hi) := by
  let b := chosenChoice F G hG
  let a : Choice F G := { b with torus := T, inclusion := i, isMaximal := hi }
  exact ((algebraicFundamentalGroupComparison F K G hG).1 a b).2.2.1.surjective.comp
    (a.corootImage K).mkQ_surjective

theorem torusProjection_galois (σ : K ≃ₐ[F] K)
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) :
    torusProjection hG hi (cocharacterLattice.galoisRepresentation F K T σ x) =
      fundamentalGroupGalois F G K hG σ (torusProjection hG hi x) := by
  let b := chosenChoice F G hG
  let a : Choice F G := { b with torus := T, inclusion := i, isMaximal := hi }
  exact ((algebraicFundamentalGroupComparison F K G hG).1 a b).2.2.2.1 σ (a.projection K x)

section Extension

variable (E : Type) [Field E] [Algebra F E] [Algebra E (AlgebraicClosure F)]
  [IsScalarTower F E (AlgebraicClosure F)] [Normal F E]
  (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)

include hi hs in
theorem restriction_ker_le_fundamental :
    (AlgEquiv.restrictNormalHom (F := F) (K₁ := K) E).ker ≤
      (fundamentalGroupGalois F G K hG).ker := by
  intro σ hσ
  change σ.restrictNormal E = 1 at hσ
  apply MonoidHom.mem_ker.mpr
  apply LinearMap.ext
  intro x
  obtain ⟨ν, rfl⟩ := torusProjection_surjective hG hi x
  obtain ⟨μ, rfl⟩ := (cocharacterLattice.towerExtension_bijective F E K T hs).surjective ν
  have he := cocharacterLattice.towerExtension_galois F E K T hs (σ.restrictNormal E) σ
    (fun y => (σ.restrictNormal_commutes E y).symm) μ
  rw [hσ, map_one, Module.End.one_apply] at he
  rw [← torusProjection_galois, ← he, Module.End.one_apply]

include hi hs in
theorem cyclic_of_torus_splitting [IsCyclic (E ≃ₐ[F] E)] :
    IsCyclic (Gal F ⧸ (fundamentalGroupGalois F G K hG).ker) := by
  let r := AlgEquiv.restrictNormalHom (F := F) (K₁ := K) E
  let N := (fundamentalGroupGalois F G K hG).ker
  let e := QuotientGroup.quotientKerEquivRange r
  have : IsCyclic (Gal F ⧸ r.ker) := isCyclic_of_surjective e.symm e.symm.surjective
  have h : r.ker ≤ N.comap (MonoidHom.id (Gal F)) :=
    restriction_ker_le_fundamental hG hi E hs
  exact isCyclic_of_surjective _ (QuotientGroup.map_surjective_of_surjective r.ker N
    (MonoidHom.id (Gal F)) QuotientGroup.mk_surjective h)

include hi hs in
theorem shaOrder_iff_hasse_of_torus_splitting [IsCyclic (E ≃ₐ[F] E)] :
    HasShaOrder hG ↔ Subsingleton (NumberFieldHasseKernel F G) :=
  shaOrder_iff_hasse_of_cyclic hG (cyclic_of_torus_splitting hG hi E hs)

include hi hs in
theorem shaOrder_of_derived_of_torus_splitting [IsCyclic (E ≃ₐ[F] E)]
    {d : D ⟶ G} (hd : IsDerivedSubgroup d) (hsc : IsSimplyConnected D) :
    HasShaOrder hG := by
  let a := chosenChoice F G hG
  exact shaOrder_of_cyclic hG (IsSimplyConnected.of_iso (a.isCover.isDerivedSubgroup.iso hd) hsc)
    (cyclic_of_torus_splitting hG hi E hs)

include hi hs in
theorem shaOrder_of_adjoint_of_torus_splitting [IsCyclic (E ≃ₐ[F] E)]
    (h : IsAdjoint G) : HasShaOrder hG :=
  (shaOrder_iff_hasse_of_torus_splitting hG hi E hs).mpr (hasse_of_adjoint h)

include hi hs in
theorem shaOrder_of_specialOrthogonal_of_torus_splitting [IsCyclic (E ≃ₐ[F] E)]
    {n : ℕ} [NeZero n] {q : (FirstKindInvolution.scalar F).QuadraticForms (Fin n)}
    (hq : (FirstKindInvolution.scalar F).IsNondegenerateQuadratic q)
    (e : G ≅ (FirstKindInvolution.scalar F).normOneIsometryGroup q) :
    HasShaOrder hG :=
  (shaOrder_iff_hasse_of_torus_splitting hG hi E hs).mpr (hasse_of_specialOrthogonal hq e)

end Extension

include hi in
theorem cyclic_of_split_maximal_torus (hs : IsSplitTorus T.toGrp) :
    IsCyclic (Gal F ⧸ (fundamentalGroupGalois F G K hG).ker) := by
  have : Subsingleton (F ≃ₐ[F] F) := ⟨fun a b => AlgEquiv.ext fun x =>
    (a.commutes x).trans (b.commutes x).symm⟩
  exact cyclic_of_torus_splitting hG hi F (hs.baseChange (algebraBaseMap F F))

end Langlands.Stabilization.TwistedElliptic
