import Langlands.Stabilization.TwistedElliptic.MarkedCoroot
import Langlands.GroupScheme.Rational.LeviCocenterRootModelAssembly
import Langlands.GroupScheme.Derived.CocenterQuotientProof
import Langlands.GroupScheme.Derived.SemisimpleProof
import Langlands.GroupScheme.Reductive.RootDatumExistenceIndependent
import Langlands.GroupScheme.Torus.RelativeCentralizerReductiveProof

/-! # Integral comparison of the two marked character ranges -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GeometricRoot

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MarkedCharacters

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {S : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "b" => toAlgebraicClosure F

/-- Over an algebraically closed field, a character orthogonal to each coroot
is the restriction of a character pulled back from the cocenter. -/
theorem geometric_extension [IsAlgClosed F] (hG : IsConnectedReductive G)
    (i : S.toGrp ⟶ G) (hi : IsMaximalTorus i) (χ : characterLattice S)
    (hχ : letI := hG.isAffineHom
          ∀ (J : Type u) [Finite J] (P : RootDatum J (characterLattice S) (cocharacterLattice S)),
            IsRootDatumOf i P → ∀ j, latticePairing S χ (P.coroot j) = 0) :
    ∃ ψ : rationalCharacters G, characterRestrict i ψ = χ := by
  let _ := hG.isAffineHom
  let _ := hG.smooth
  have hs := hi.1.isRelativeTorus.isSplitTorus_of_isAlgClosed
  obtain ⟨J, hJ, P, hP, _⟩ := rootDatumExistenceIndependent F G hG S hs i hi
  obtain ⟨_, D, _, d, _, _, _, _, _, hd, _⟩ := reductiveCentralDerivedProduct F G hG
  obtain ⟨Q, q, _, hq, hQ, _⟩ := cocenterQuotientExistence F G D d hG hd
  have h := characterLattice.cocenter_coweight_comparison_of_structuralInputs
    rootDatumExistenceIndependent derivedSubgroupSemisimple
    derivedMaximalTorusProductSurjectivity derivedMaximalTorusIntersection
    hP hP (𝟙 G) (Category.comp_id i) hG d hd hi hi.2.1 q hq hs
    hQ.isRelativeTorus.isSplitTorus_of_isAlgClosed 0 (by ext; simp)
  obtain ⟨ξ, he⟩ := (h.2 χ).mpr (by
    intro j _
    rw [hP.1]
    exact hχ J P hP j)
  refine ⟨characterRestrict q ξ, ?_⟩
  rw [← AddMonoidHom.comp_apply, ← characterRestrict_comp]
  exact he

variable [CharZero F]

/-- A geometric extension is unique on the reductive group, hence is
Galois invariant when the restricted character is defined over the base. -/
theorem descend_extension (hG : IsConnectedReductive G) (i : S.toGrp ⟶ G)
    (hi : IsMaximalTorus i) (χ : rationalCharacters S.toGrp)
    (ψ : rationalCharacters (overClosure G))
    (he : characterRestrict ((GroupScheme.baseChange b).map i) ψ =
      rationalCharacters.baseChange b χ) : χ ∈ (characterRestrict i).range := by
  let f := ψ.toMul ≫ (Gm.baseChangeIso b).inv
  have hr : (GroupScheme.baseChange b).map i ≫ f = (GroupScheme.baseChange b).map χ.toMul := by
    rw [← Additive.toMul.injective.eq_iff, characterRestrict_apply,
      rationalCharacters.baseChange_toMul] at he
    unfold f
    rw [← Category.assoc, he, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let _ := hG.isAffineHom
  let _ := hG.smooth
  have hK : IsConnectedReductive (overClosure G) := connectedReductiveFieldExtensionStatement F (AlgebraicClosure F) G hG
  have hm := (maximalTorusBaseChange F (AlgebraicClosure F) G S i hi.1 hi.2.1).mp hi
  have hinj := injective_of_center hK ((GroupScheme.baseChange b).map i) (by
    rw [← maximalTorusCentralizer _ _ hK (geometric S) _ hm]
    exact center_le_torusCentralizer _)
  obtain ⟨φ, hφ⟩ := (descends_iff hG f).mpr (by
    intro σ
    have hfix : (GroupScheme.baseChange b).map i ≫ conjugate σ f =
        (GroupScheme.baseChange b).map i ≫ f := by
      have h := congrArg (fun g => conjugate σ g) hr
      simp only [conjugate, descentConjugate_comp, descentConjugate_baseChange] at h
      exact h.trans hr.symm
    apply (cancel_mono (Gm.baseChangeIso b).hom).mp
    change (Additive.ofMul (conjugate σ f ≫ (Gm.baseChangeIso b).hom) :
      rationalCharacters (overClosure G)) = Additive.ofMul (f ≫ (Gm.baseChangeIso b).hom)
    apply hinj
    apply Additive.toMul.injective
    change (GroupScheme.baseChange b).map i ≫ conjugate σ f ≫ (Gm.baseChangeIso b).hom =
      (GroupScheme.baseChange b).map i ≫ f ≫ (Gm.baseChangeIso b).hom
    rw [← Category.assoc, hfix, Category.assoc])
  refine ⟨φ, Additive.toMul.injective ?_⟩
  apply (GroupScheme.baseChange b).map_injective
  rw [characterRestrict_apply, Functor.map_comp, hφ, hr]

theorem extends_of_maximalTorus (hG : IsConnectedReductive G) (i : S.toGrp ⟶ G)
    (hi : IsMaximalTorus i) : Extends hG i := by
  intro χ hχ
  let _ := hG.isAffineHom
  let _ := hG.smooth
  have hK : IsConnectedReductive (overClosure G) := connectedReductiveFieldExtensionStatement F (AlgebraicClosure F) G hG
  have hm := (maximalTorusBaseChange F (AlgebraicClosure F) G S i hi.1 hi.2.1).mp hi
  obtain ⟨ψ, hψ⟩ := geometric_extension (S := geometric S) hK _ hm (absolute S χ) (by
    intro J hJ P hP j
    exact hχ (P.root j, P.coroot j) ⟨J, hJ, P, hP, j, rfl⟩)
  exact descend_extension hG i hi χ ψ hψ

end MarkedCharacters

theorem markedRangeStatement : MarkedRangeStatement.{u} := by
  intro F _ _ G hG θ L D A
  exact MarkedCharacters.ranges_of_annihilators A D hG
    (MarkedCharacters.extends_of_maximalTorus _ _ A.E.torus.R.maxT)
    (MarkedCharacters.extends_of_maximalTorus _ _ A.H.maximal)

end Langlands.Stabilization.TwistedElliptic
