import Langlands.Stabilization.TwistedElliptic.CocenterOrder
import Langlands.Stabilization.Singular.InnerFundamentalProof
import Langlands.GroupScheme.Derived.AnnihilationCommutativeProof
import Langlands.GroupScheme.Derived.IsomorphismFunctoriality
import Langlands.GroupScheme.Reductive.GeometricSimplyConnected

/-! # Localization orders for forms with infinite cyclic fundamental group -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme AlgebraicFundamentalGroup Singular Elliptic Coefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

section Line

variable {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℤ M]
  (ρ : Representation ℤ Γ M) (e : M ≃ₗ[ℤ] ℤ)

private def lineScalar : Module.End ℤ M ≃* ℤ :=
  e.conjRingEquiv.toMulEquiv.trans
    ((RingEquiv.moduleEndSelf ℤ).symm.toMulEquiv.trans MulOpposite.opMulEquiv.symm)

/-- The sign by which the group acts on a free integral line. -/
def lineSign : Γ →* ℤˣ :=
  ((lineScalar e).toMonoidHom.comp ρ).toHomUnits

theorem lineSign_ker : (lineSign ρ e).ker = ρ.ker := by
  unfold lineSign
  rw [MonoidHom.ker_toHomUnits]
  ext σ
  change lineScalar e (ρ σ) = 1 ↔ ρ σ = 1
  rw [← map_one (lineScalar e), (lineScalar e).injective.eq_iff]

include e in
theorem cyclic_of_line : IsCyclic (Γ ⧸ ρ.ker) := by
  have : IsCyclic ℤˣ := isCyclic_of_prime_card (p := 2)
    (by rw [Nat.card_eq_fintype_card, Fintype.card_units_int])
  let u := (QuotientGroup.quotientKerEquivRange (lineSign ρ e)).symm.trans
    (QuotientGroup.quotientMulEquivOfEq (lineSign_ker ρ e))
  exact isCyclic_of_surjective u u.surjective

end Line

variable {F : Type} [Field F] [NumberField F]
  {G H D : GroupScheme (Spec (CommRingCat.of F))}
  (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
  (φ : overClosure G ≅ overClosure H)

local notation "K" => AlgebraicClosure F

/-- The underlying integral modules agree even when the geometric isomorphism
does not induce an equivariant comparison. -/
def geometricFundamentalEquiv :
    fundamentalGroup F G K hG ≃ₗ[ℤ] fundamentalGroup F H K hH := by
  let a := chosenChoice F G hG
  let b := chosenChoice F H hH
  have h := exists_matchesTori a b φ
  let t := h.choose
  have ht : MatchesTori K a b φ t := h.choose_spec
  let e : a.lattice K ≃ₗ[ℤ] b.lattice K :=
    LinearEquiv.ofLinearMap (a.torusLatticeMap b K t.hom) (b.torusLatticeMap a K t.inv)
      (LinearMap.ext fun ν => by
        change (ν ≫ t.inv) ≫ t.hom = ν
        simp)
      (LinearMap.ext fun ν => by
        change (ν ≫ t.hom) ≫ t.inv = ν
        simp)
  refine Submodule.Quotient.equiv (a.corootImage K) (b.corootImage K) e ?_
  apply le_antisymm
  · exact Submodule.map_le_iff_le_comap.mpr (fun _ hν => ht.mem_corootImage hν)
  · intro ν hν
    exact ⟨e.symm ν, ht.symm.mem_corootImage hν, e.apply_symm_apply ν⟩

include hH φ in
omit [NumberField F] in
theorem simplyConnectedDerived_of_geometricIso {d : D ⟶ H}
    (hd : IsDerivedSubgroup d) (hsc : IsSimplyConnected D) :
    IsSimplyConnected (chosenChoice F G hG).derived := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffineHom H.X.hom := hH.isAffineHom
  let a := chosenChoice F G hG
  let u := (a.isCover.isDerivedSubgroup.baseChange_algebra K).mapIso
    (hd.baseChange_algebra K) φ
  apply (isSimplyConnected_fieldExtension_iff («K» := K) _).mp
  exact IsSimplyConnected.of_iso u ((isSimplyConnected_fieldExtension_iff D).mpr hsc)

include φ in
theorem shaOrder_of_geometricLine {d : D ⟶ H} (hd : IsDerivedSubgroup d)
    (hsc : IsSimplyConnected D) (e : fundamentalGroup F H K hH ≃ₗ[ℤ] ℤ) :
    HasShaOrder hG ∧ Subsingleton (NumberFieldHasseKernel F G) := by
  have hc := cyclic_of_line (fundamentalGroupGalois F G K hG)
    ((geometricFundamentalEquiv hG hH φ).trans e)
  have hs := shaOrder_of_cyclic hG
    (simplyConnectedDerived_of_geometricIso hG hH φ hd hsc) hc
  exact ⟨hs, (shaOrder_iff_hasse_of_cyclic hG hc).mp hs⟩

end Langlands.Stabilization.TwistedElliptic
