import Langlands.Stabilization.TwistedElliptic.OddOrder
import Langlands.GroupScheme.Rational.SplitCentralEmbedding

/-! # The localization order for orthogonal groups of absolute rank at most one -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Quaternionic FirstKindInvolution AlgebraicFundamentalGroup
open Elliptic Coefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

/-- A nonzero subgroup of the additive integers is infinite cyclic. -/
def lineOfInjection {M : Type} [AddCommGroup M] [Module ℤ M] [Nontrivial M]
    (f : M →ₗ[ℤ] ℤ) (hf : Function.Injective f) : M ≃ₗ[ℤ] ℤ := by
  have : IsAddCyclic M := isAddCyclic_of_injective f.toAddMonoidHom hf
  have : Infinite M := by
    obtain ⟨x, hx⟩ := exists_ne (0 : M)
    have hfx : f x ≠ 0 := fun h => hx (hf (h.trans (map_zero f).symm))
    apply Infinite.of_injective (fun a : ℤ => a • x)
    intro a b hab
    have h := congrArg f hab
    rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul] at h
    simp only [Int.cast_id] at h
    exact mul_right_cancel₀ hfx h
  exact (addEquivOfAddCyclicCardEq (G := M) (G' := ℤ) (by
    rw [Nat.card_eq_zero_of_infinite, Nat.card_eq_zero_of_infinite])).toIntLinearEquiv

theorem cyclic_of_injection {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℤ M]
    (ρ : Representation ℤ Γ M) (f : M →ₗ[ℤ] ℤ) (hf : Function.Injective f) :
    IsCyclic (Γ ⧸ ρ.ker) := by
  rcases subsingleton_or_nontrivial M with h | h
  · have he : ρ.ker = ⊤ := eq_top_iff.mpr fun _ _ =>
      MonoidHom.mem_ker.mpr (LinearMap.ext fun _ => Subsingleton.elim _ _)
    have : Subsingleton (Γ ⧸ ρ.ker) := by
      rw [he]
      exact QuotientGroup.subsingleton_quotient_top
    infer_instance
  · exact cyclic_of_line ρ (lineOfInjection f hf)

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
  {l : Type} [Fintype l] [DecidableEq l] [Subsingleton l]

local notation "K" => AlgebraicClosure F
local notation "A" => chosenChoice F G hG
local notation "T" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F)))
  (Choice.torus (chosenChoice F G hG))

omit [NumberField F] [DecidableEq l] in
/-- A geometric embedding of the chosen maximal torus in a split torus
of rank at most one suffices for cyclicity on the fundamental group. -/
theorem cyclic_of_smallTorus
    (j : (T).toGrp ⟶ splitTorus (Spec (CommRingCat.of K)) (ULift l))
    (hj : IsClosedSubgroup j) : IsCyclic (Gal F ⧸ (fundamentalGroupGalois F G K hG).ker) := by
  let u : T ⟶ splitTorus.commGroupScheme (Spec (CommRingCat.of K)) (ULift l) := Additive.ofMul j
  have : Mono (CommGroupScheme.groupHom u).hom.hom.left := hj.mono
  let f := (GeneralLinear.cocharacterCoordEquiv l K).toLinearMap.comp
    (RealTorusSpace.cocharacterMapInt u)
  have hf : Function.Injective f := (GeneralLinear.cocharacterCoordEquiv l K).injective.comp
    (RealTorusSpace.cocharacterMapInt_injective u)
  let s : (l → ℤ) →ₗ[ℤ] ℤ := ∑ a, LinearMap.proj a
  have hs : Function.Injective s := by
    intro x y h
    funext a
    have : Unique l := ⟨⟨a⟩, fun _ => Subsingleton.elim _ _⟩
    simp only [s, Fintype.sum_unique, LinearMap.proj_apply] at h
    rwa [Subsingleton.elim a (default : l)]
  let ρ := cocharacterLattice.galoisRepresentation F K (A).torus
  have : IsCyclic (Gal F ⧸ ρ.ker) := cyclic_of_injection ρ (s.comp f) (hs.comp hf)
  let N := (fundamentalGroupGalois F G K hG).ker
  have hN : ρ.ker ≤ N.comap (MonoidHom.id (Gal F)) := by
    intro σ hσ
    change ρ σ = 1 at hσ
    change (A).galoisRepresentation K σ = 1
    apply LinearMap.ext
    intro x
    obtain ⟨ν, rfl⟩ := ((A).corootImage K).mkQ_surjective x
    change (A).projection K (ρ σ ν) = (A).projection K ν
    rw [hσ, Module.End.one_apply]
  exact isCyclic_of_surjective _ (QuotientGroup.map_surjective_of_surjective ρ.ker N
    (MonoidHom.id (Gal F)) QuotientGroup.mk_surjective hN)

open OddOrthogonalMatrix in
theorem cyclic_of_smallOddOrthogonal (φ : overClosure G ≅ groupScheme l K) :
    IsCyclic (Gal F ⧸ (fundamentalGroupGalois F G K hG).ker) := by
  have := connectedSpace_charZero l K
  have hu := Choice.isMaximalSplitTorus_baseChange (E := K) hG A
  obtain ⟨_, e, -⟩ := smoothMaximalSplitTorusConjugacy K _ T
    (splitTorus.commGroupScheme (Spec (CommRingCat.of K)) (ULift l)) _ _
    (hu.comp_iso φ) ((isMaximalTorus_diagonalTorus_charZero l K).isMaximalSplitTorus
      (isSplitSubtorus_diagonalTorus l K).1)
  exact cyclic_of_smallTorus hG e.hom (IsClosedSubgroup.of_iso e)

open OrthogonalMatrix in
theorem cyclic_of_binary {q : (scalar F).QuadraticForms (Fin 2)}
    (hq : (scalar F).IsNondegenerateQuadratic q)
    (e : G ≅ (scalar F).normOneIsometryGroup q) :
    IsCyclic (Gal F ⧸ (fundamentalGroupGalois F G K hG).ker) := by
  obtain ⟨Q, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [isNondegenerateQuadratic_scalar_mk_iff] at hq
  obtain ⟨φ⟩ := nonempty_splittingIso (L := K) (m := 1) (Fintype.card_fin _) Q hq
  have hu := Choice.isMaximalSplitTorus_baseChange (E := K) hG A
  have hj := ((scalar F).isClosedSubgroup_normOneIsometryGroupι
    (Submodule.Quotient.mk Q)).iso_comp e
  have hi := (hu.1.2.comp (hj.baseChange (toAlgebraicClosure F))).comp_iso φ
  have ht := IdentityComponent.isClosedSubgroup_torusHom _ hu.1.1 hi
  have := isIso_identityTorus_of_subsingleton (Fin 1) K
  exact cyclic_of_smallTorus hG _ (ht.comp_iso (asIso (identityTorus (Fin 1) K)).symm)

theorem shaOrder_of_smallSpecialOrthogonal {n : ℕ} [NeZero n] (hn : n ≤ 3)
    {q : (scalar F).QuadraticForms (Fin n)} (hq : (scalar F).IsNondegenerateQuadratic q)
    (e : G ≅ (scalar F).normOneIsometryGroup q) : HasShaOrder hG := by
  apply shaOrder_of_specialOrthogonal_of_cyclic hG hq e
  have hn' : n = 1 ∨ n = 2 ∨ n = 3 := by have := NeZero.ne n; omega
  rcases hn' with h | h | h <;> subst n
  · exact cyclic_of_smallOddOrthogonal hG
      ((GroupScheme.baseChange (toAlgebraicClosure F)).mapIso e ≪≫ oddOrthogonalIso (m := 0) hq)
  · exact cyclic_of_binary hG hq e
  · exact cyclic_of_smallOddOrthogonal hG
      ((GroupScheme.baseChange (toAlgebraicClosure F)).mapIso e ≪≫ oddOrthogonalIso (m := 1) hq)

end Langlands.Stabilization.TwistedElliptic
