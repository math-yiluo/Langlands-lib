import Langlands.Stabilization.TwistedElliptic.MarkedCoroot
import Langlands.GroupScheme.Torus.GaloisInvariantLatticesProof
import Langlands.GroupScheme.Derived.KernelAnnihilation
import Langlands.GroupScheme.Absolute.CocharacterAveraging
import Langlands.GroupScheme.AlgebraicFundamentalGroupMapCoroots

/-! # Rational characters paired with the algebraic fundamental group -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.FundamentalPairing

open GroupScheme AlgebraicFundamentalGroup GeometricRoot MarkedCharacters

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (a : Choice F G)

local notation "K" => AlgebraicClosure F

/-- Restriction to a maximal torus followed by geometric evaluation. -/
def onTorus : rationalCharacters G →ₗ[ℤ] Module.Dual ℤ (a.lattice K) :=
  (latticePairing (geometric a.torus)).comp
    ((absolute a.torus).comp (characterRestrict a.inclusion)).toIntLinearMap

theorem onTorus_apply (χ : rationalCharacters G) (ν : a.lattice K) :
    onTorus a χ ν = latticePairing (geometric a.torus)
      (absolute a.torus (characterRestrict a.inclusion χ)) ν := rfl

theorem onTorus_sc (χ : rationalCharacters G) : a.corootImage K ≤ (onTorus a χ).ker := by
  rintro _ ⟨ν,rfl⟩
  have hz : characterRestrict (CommGroupScheme.groupHom a.scToTorus)
      (characterRestrict a.inclusion χ) = 0 := by
    change characterRestrict (CommGroupScheme.groupHom a.scToTorus ≫ a.inclusion) χ = 0
    rw [← a.scInclusion_comp, characterRestrict_comp, characterRestrict_comp,
      AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      a.isCover.isDerivedSubgroup.characterRestrict_eq_zero, map_zero, map_zero]
  rw [LinearMap.mem_ker, onTorus_apply, latticePairing_apply]
  change gmEndEquiv K ((ν ≫ geomTorusMap (CommGroupScheme.groupHom a.scToTorus)) ≫ _) = 0
  rw [Category.assoc, ← absolute_restrict, hz, map_zero, Limits.comp_zero, AddEquiv.map_zero]

/-- The integral pairing on the quotient by the image of the simply connected torus. -/
def pair : rationalCharacters G →ₗ[ℤ] Module.Dual ℤ (a.atChoice K) where
  toFun χ := (a.corootImage K).liftQ (onTorus a χ) (onTorus_sc a χ)
  map_add' χ ψ := by
    apply LinearMap.ext
    intro x
    obtain ⟨ν,rfl⟩ := (a.corootImage K).mkQ_surjective x
    exact DFunLike.congr_fun (map_add (onTorus a) χ ψ) ν
  map_smul' n χ := by
    apply LinearMap.ext
    intro x
    obtain ⟨ν,rfl⟩ := (a.corootImage K).mkQ_surjective x
    exact DFunLike.congr_fun (map_smul (onTorus a) n χ) ν

theorem pair_projection (χ : rationalCharacters G) (ν : a.lattice K) :
    pair a χ (a.projection K ν) = onTorus a χ ν := rfl

variable [CharZero F]

theorem perfect : Function.Bijective (latticePairing (geometric a.torus)) := by
  let : (latticePairing (geometric a.torus)).IsPerfPair :=
    CocharacterUniformizer.latticePairing_isPerfPair K _
      (isSplitTorus_baseChange_of_isSepClosure a.torus a.isMaximal.1)
  exact LinearMap.IsPerfPair.bijective_left _

theorem injective : Function.Injective (pair a) := by
  intro χ ψ h
  have hG := a.isCover.isConnectedReductive
  apply injective_of_center hG a.inclusion (by
    rw [← maximalTorusCentralizer _ _ hG _ a.inclusion a.isMaximal]
    exact center_le_torusCentralizer _)
  apply rationalCharacters.algebraBaseChange_injective F K _
  apply (rationalCharacters.equivCharacterLattice (geometric a.torus)).injective
  apply (perfect a).injective
  apply LinearMap.ext
  intro ν
  exact DFunLike.congr_fun h (a.projection K ν)

omit [CharZero F] in
theorem invariant (χ : rationalCharacters G) (σ : K ≃ₐ[F] K) (x : a.atChoice K) :
    pair a χ (a.galoisRepresentation K σ x) = pair a χ x := by
  obtain ⟨ν,rfl⟩ := (a.corootImage K).mkQ_surjective x
  rw [show (a.corootImage K).mkQ ν = a.projection K ν from rfl,
    Choice.galoisRepresentation_projection, pair_projection, pair_projection,
    onTorus_apply, onTorus_apply, latticePairing_galoisRepresentation_right]
  have hf := characterLattice.galoisRepresentation_baseChange F K a.torus σ⁻¹
    ((rationalCharacters.equivCharacterLattice a.torus) (characterRestrict a.inclusion χ))
  exact congrArg (fun c => latticePairing (geometric a.torus) c ν) hf

theorem torus_descent (f : Module.Dual ℤ (a.atChoice K))
    (hf : ∀ σ x, f (a.galoisRepresentation K σ x) = f x) :
    ∃ χ : rationalCharacters a.torus.toGrp,
      latticePairing (geometric a.torus) (absolute a.torus χ) = f.comp (a.projection K) := by
  obtain ⟨c,hc⟩ := (perfect a).surjective (f.comp (a.projection K))
  have hi : c ∈ (characterLattice.galoisRepresentation F K a.torus).invariants := by
    intro σ
    apply (perfect a).injective
    apply LinearMap.ext
    intro ν
    have h := latticePairing_galoisRepresentation_right F K a.torus σ⁻¹ c ν
    rw [inv_inv] at h
    rw [← h, hc, LinearMap.comp_apply, LinearMap.comp_apply,
      ← Choice.galoisRepresentation_projection, hf]
  have : IsAffineHom G.X.hom := a.isCover.isConnectedReductive.isAffineHom
  have : IsClosedImmersion a.inclusion.hom.hom.left := a.isMaximal.2.1
  have : IsAffineHom a.torus.X.hom := by
    rw [← Over.w a.inclusion.hom.hom]
    infer_instance
  obtain ⟨χ,hχ⟩ := (galoisInvariantLattices F K a.torus).1.surjective ⟨c,hi⟩
  refine ⟨(rationalCharacters.equivCharacterLattice a.torus).symm χ, ?_⟩
  exact (congrArg (latticePairing (geometric a.torus)) (congrArg Subtype.val hχ)).trans hc

theorem mem_annihilator (χ : rationalCharacters a.torus.toGrp)
    (f : Module.Dual ℤ (a.atChoice K))
    (he : latticePairing (geometric a.torus) (absolute a.torus χ) = f.comp (a.projection K)) :
    χ ∈ annihilator a.isCover.isConnectedReductive a.inclusion := by
  rintro _ ⟨J,_,P,hP,j,rfl⟩
  have hm : P.coroot j ∈ a.corootImage K := by
    rw [a.corootImage_eq_corootSpan a.isCover.isConnectedReductive hP]
    exact Submodule.subset_span (Set.mem_range_self j)
  have hz : a.projection K (P.coroot j) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hm
  change latticePairing _ _ (P.coroot j) = 0
  rw [he, LinearMap.comp_apply, hz, map_zero]

theorem mem_range_iff (hx : Extends a.isCover.isConnectedReductive a.inclusion)
    (f : Module.Dual ℤ (a.atChoice K)) : f ∈ (pair a).range ↔
    ∀ σ x, f (a.galoisRepresentation K σ x) = f x := by
  constructor
  · rintro ⟨χ,rfl⟩
    exact invariant a χ
  intro hf
  obtain ⟨χ,hχ⟩ := torus_descent a f hf
  obtain ⟨ψ,rfl⟩ := hx (mem_annihilator a χ f hχ)
  refine ⟨ψ, LinearMap.ext fun x => ?_⟩
  obtain ⟨ν,rfl⟩ := (a.corootImage K).mkQ_surjective x
  exact DFunLike.congr_fun hχ ν

omit [CharZero F] in
theorem adjoint (θ : G ≅ G) (t : a.torus.toGrp ≅ a.torus.toGrp)
    (ht : t.hom ≫ a.inclusion = a.inclusion ≫ θ.hom)
    (χ : rationalCharacters G) (ν : a.lattice K) :
    pair a (characterRestrict θ.hom χ) (a.projection K ν) =
      pair a χ (a.projection K (ν ≫ geomTorusMap t.hom)) := by
  have h : characterRestrict a.inclusion (characterRestrict θ.hom χ) =
      characterRestrict t.hom (characterRestrict a.inclusion χ) := by
    rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← characterRestrict_comp,
      ← characterRestrict_comp, ht]
  rw [pair_projection, pair_projection, onTorus_apply, onTorus_apply, h,
    absolute_restrict, latticePairing_apply, latticePairing_apply, Category.assoc]

end Langlands.Stabilization.TwistedElliptic.FundamentalPairing
