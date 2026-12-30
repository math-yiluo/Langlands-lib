import Langlands.Stabilization.TwistedElliptic.GeometricOrder
import Langlands.Stabilization.TwistedElliptic.ClassicalHasse
import Langlands.GroupScheme.AlgebraicFundamentalGroupWeyl

/-! # A geometric coroot quotient mapping onto the fundamental group -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme AlgebraicFundamentalGroup Elliptic Coefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {F : Type} [Field F]
  {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)

local notation "K" => AlgebraicClosure F
local notation "A" => chosenChoice F G hG
local notation "U" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F)))
  (Choice.torus (chosenChoice F G hG))

variable {H : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure F)))} (hH : IsConnectedReductive H)
  {T : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure F)))} {i : T.toGrp ⟶ H}
  {J : Type} (P : RootDatum J (characterLattice T) (cocharacterLattice T))

/-- After matching the geometric tori, send a cocharacter class to its
class modulo the image of the torus of the simply connected cover. -/
def geometricCorootMap (t : T ≅ U)
    (ht : ∀ j, P.coroot j ≫ t.hom ∈ (A).corootImage K) :
    (cocharacterLattice T ⧸ P.corootSpan ℤ) →ₗ[ℤ] fundamentalGroup F G K hG := by
  let f := ((A).projection K).comp (RealTorusSpace.cocharacterMapInt t.hom)
  refine (P.corootSpan ℤ).liftQ f ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  exact (Submodule.Quotient.mk_eq_zero _).mpr (ht j)

theorem geometricCorootMap_surjective (t : T ≅ U)
    (ht : ∀ j, P.coroot j ≫ t.hom ∈ (A).corootImage K) :
    Function.Surjective (geometricCorootMap hG P t ht) := by
  intro x
  obtain ⟨ν, rfl⟩ := ((A).corootImage K).mkQ_surjective x
  refine ⟨(P.corootSpan ℤ).mkQ (ν ≫ t.inv), ?_⟩
  change (A).projection K ((ν ≫ t.inv) ≫ t.hom) = (A).projection K ν
  simp

variable [CharZero F]

/-- Only a geometric isomorphism with the model is required. There is no
assertion of equivariance for the resulting surjection. -/
theorem exists_geometricCorootMap (φ : H ≅ overClosure G)
    (hT : IsSplitTorus T.toGrp) (hi : IsMaximalTorus i)
    (hP : haveI := hH.isAffineHom; IsRootDatumOf i P) :
    ∃ f : (cocharacterLattice T ⧸ P.corootSpan ℤ) →ₗ[ℤ] fundamentalGroup F G K hG,
      Function.Surjective f := by
  have hK := connectedReductiveFieldExtensionStatement F K G hG
  have := hK.smooth
  have := hK.isAffineHom
  have := hK.connectedSpace
  let u := (GroupScheme.baseChange (algebraBaseMap F K)).map (A).inclusion
  have hu := Choice.isMaximalSplitTorus_baseChange (E := K) hG A
  have hu' := hu.isMaximalTorus (toriAreSplit_of_isSepClosed K)
  obtain ⟨g, e, he⟩ := smoothMaximalSplitTorusConjugacy K _ T U _ u
    ((hi.isMaximalSplitTorus hT).comp_iso φ) hu
  let t := CommGroupScheme.isoOfGroupIso e
  let ψ := φ ≪≫ (overClosure G).innerIso g
  have hs : i ≫ ψ.hom = CommGroupScheme.groupHom t.hom ≫ u := by
    rw [show ψ.hom = φ.hom ≫ ((overClosure G).innerIso g).hom from rfl, ← Category.assoc]
    exact he
  obtain ⟨L, _, Q, hQ, -⟩ := rootDatumExistence K _ hK U hu.1.1 u hu'
  obtain ⟨d, -, hd, -⟩ := centralIsogenyRootDatumHom K _ _ hH hK T U hT hu.1.1 i u hi hu'
    ψ.hom t.hom (isCentralIsogeny_of_isIso _) hs J L P Q hP hQ
  have ht : ∀ j, P.coroot j ≫ t.hom ∈ (A).corootImage K := by
    intro j
    rw [← hd, RootPairing.Hom.coroot_coweightMap_apply]
    apply Choice.corootSpan_le_corootImage hG A hQ
    exact Submodule.subset_span (Set.mem_range_self _)
  exact ⟨_, geometricCorootMap_surjective hG P t ht⟩

section Two

variable {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℤ M]

/-- Every action on a quotient of the additive group of order two is trivial. -/
theorem trivial_of_two_surjection (ρ : Representation ℤ Γ M)
    (f : ZMod 2 →ₗ[ℤ] M) (hf : Function.Surjective f) : ρ.ker = ⊤ := by
  have unique : ∀ x y : M, x ≠ 0 → y ≠ 0 → x = y := by
    intro x y hx hy
    obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    have ha : a ≠ 0 := fun e => hx ((congrArg f e).trans (map_zero f))
    have hb : b ≠ 0 := fun e => hy ((congrArg f e).trans (map_zero f))
    exact congrArg f ((show ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b by decide) a b ha hb)
  apply eq_top_iff.mpr
  intro σ _
  apply LinearMap.ext
  intro x
  change ρ σ x = x
  by_cases h : x = 0
  · rw [h, map_zero]
  apply unique _ _ _ h
  intro he
  apply h
  have e := congrArg (ρ σ⁻¹) he
  rw [map_zero, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one] at e
  exact e

end Two

theorem trivial_of_geometricCoroot (φ : H ≅ overClosure G)
    (hT : IsSplitTorus T.toGrp) (hi : IsMaximalTorus i)
    (hP : haveI := hH.isAffineHom; IsRootDatumOf i P)
    (e : (cocharacterLattice T ⧸ P.corootSpan ℤ) ≃ₗ[ℤ] ZMod 2) :
    (fundamentalGroupGalois F G K hG).ker = ⊤ := by
  obtain ⟨f, hf⟩ := exists_geometricCorootMap hG hH P φ hT hi hP
  exact trivial_of_two_surjection _ (f.comp e.symm.toLinearMap) (hf.comp e.symm.surjective)

omit [CharZero F] in
theorem shaOrder_iff_hasse_of_trivial [NumberField F]
    (h : (fundamentalGroupGalois F G K hG).ker = ⊤) :
    HasShaOrder hG ↔ Subsingleton (NumberFieldHasseKernel F G) := by
  apply shaOrder_iff_hasse_of_cyclic hG
  have : Subsingleton (Gal F ⧸ (fundamentalGroupGalois F G K hG).ker) := by
    rw [h]
    exact QuotientGroup.subsingleton_quotient_top
  infer_instance

end Langlands.Stabilization.TwistedElliptic
