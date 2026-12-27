import Langlands.Stabilization.TwistedElliptic.AdelicEnlargementReduction
import Langlands.Stabilization.TwistedElliptic.CentralEnlargement
import Langlands.Stabilization.TwistedElliptic.StableModelGenerationProof

/-! # Central enlargement for the rational stable centralizer -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Centralizer

universe u

variable {F : Type u} [Field F] {G I : GroupScheme (Spec (CommRingCat.of F))}

/-- The overlap of the stable centralizer with the centre of `G` is the twisted centre. -/
theorem Centralizer.center_inf_stable [CharZero F] (hG : IsConnectedReductive G) (θ : G ≅ G)
    (p : rationalPoints G) :
    center G ⊓ SubgroupFunctor.range (stableι hG θ p) = twistedCenter θ := by
  refine le_antisymm ?_ (fun U _ hx => ⟨hx.1, twistedCenter_le_stable hG θ p U hx⟩)
  intro U x hx
  exact ⟨hx.1, (mem_fixed_iff_of_mem_center θ p hx.1).mpr (stable_le_full hG θ p U hx.2)⟩

/-- The construction of `enlargement_nonempty` for a closed subgroup over `F` generated
by its reductive identity component and the twisted centre, with this centre as overlap. -/
theorem AdelicPair.nonempty_of_generation (hG : IsConnectedReductive G) (θ : G ≅ G)
    [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} (hi : IsClosedSubgroup i)
    (R : TorusResolution i) (hI : IsConnectedReductive (identityComponent I))
    (hover : twistedCenter θ = center G ⊓ SubgroupFunctor.range i)
    (hgen : ∀ (K : GroupScheme (Spec (CommRingCat.of F))) (c : K ⟶ G),
      IsClosedSubgroup c →
      SubgroupFunctor.range (identityComponentι I ≫ i) ≤ SubgroupFunctor.range c →
      twistedCenter θ ≤ SubgroupFunctor.range c →
      SubgroupFunctor.range i ≤ SubgroupFunctor.range c) : Nonempty (AdelicPair R) := by
  have hZL : twistedCenter θ ≤ SubgroupFunctor.range i :=
    fun U _ hx => (hover.le U hx).2
  obtain ⟨S₀, s₁, f₀, hs₁, hf₀⟩ := exists_maximalTorus_identityComponent_le R
  obtain ⟨X⟩ := CentralTorusQuotient.nonempty hG θ
  have : Mono i.hom.hom := hi.mono_overHom
  have : Mono (identityComponentι I).hom.hom :=
    (IdentityComponent.isClosedSubgroup_identityComponentι I).mono_overHom
  have : Mono (identityComponentι I ≫ i).hom.hom := by
    rw [Grp.comp_hom_hom]
    infer_instance
  have hz : SubgroupFunctor.range X.zl ≤ SubgroupFunctor.range i := by
    rw [X.rangeι]
    exact hZL
  have ha : SubgroupFunctor.range (identityComponentι I ≫ i) ≤ SubgroupFunctor.range i := by
    intro U x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    exact SubgroupFunctor.mem_range.mpr ⟨y ≫ (identityComponentι I).hom.hom, by
      rw [Category.assoc]
      rfl⟩
  have gen : SubgroupFunctor.range i ≤
      (SubgroupFunctor.range (X.subImageι (identityComponentι I ≫ i) hI)).comap X.j := by
    have hc := SubgroupPreimage.isClosedSubgroup X.j
      (X.subImageι (identityComponentι I ≫ i) hI)
      (X.subImageι_closed (identityComponentι I ≫ i) hI)
    rw [← SubgroupPreimage.range_inclusion]
    refine hgen _ _ hc ?_ ?_
    · rw [SubgroupPreimage.range_inclusion]
      exact X.range_le_comap_j _ _ _ (X.subImageπ_ι (identityComponentι I ≫ i) hI)
    · rw [SubgroupPreimage.range_inclusion]
      exact X.twistedCenter_le_comap_j _ _ _ (X.subImageπ_ι (identityComponentι I ≫ i) hI)
  have hwker : SubgroupFunctor.range (kernelι R.v) = (SubgroupFunctor.range i).comap R.t :=
    R.quotient.2.2.2.trans (CentralTorusQuotient.comap_toralCentralizer_eq i _ R.t R.centralizes)
  have hk := X.kernel_torusImageπ_comp R.t R.maxT.1 i R.v hwker hz
  have : Surjective R.v.hom.hom.left := R.quotient.2.1
  have hfl := X.torusV_flat_lfp R.t R.maxT.1 R.v hk R.torusV
  exact ⟨{
    H := X.H
    reductive := X.reductive
    Z := X.Z
    torus := X.torus
    j := X.j
    z := X.z
    closedJ := X.closedJ
    closedZ := X.closedZ
    central := X.central
    overlap := X.overlap.trans hover
    flat := inferInstance
    surjective := inferInstance
    presentation := inferInstance
    A := X.subImage (identityComponentι I ≫ i) hI
    connected := X.subImage_reductive (identityComponentι I ≫ i) hI
    a := X.subImageι (identityComponentι I ≫ i) hI
    closedA := X.subImageι_closed (identityComponentι I ≫ i) hI
    contains := X.range_z_le _ _ _ (X.subImageπ_ι (identityComponentι I ≫ i) hI)
    restrict := X.comap_j_eq _ _ _ (X.subImageπ_ι (identityComponentι I ≫ i) hI) i ha hz gen
    T := X.torusImage R.t R.maxT.1
    t := X.torusImageι R.t R.maxT.1
    maxT := X.torusImage_isMaximalTorus R.t R.maxT.1 R.maxT
    incl := X.torusIncl R.t R.maxT.1
    incl_spec := X.torusIncl_spec R.t R.maxT.1
    restrictT := X.torusImage_comap_j R.t R.maxT.1 R.maxT
    S := X.sImage R.t R.maxT.1 hs₁.1 f₀
    s := X.sImageι R.t R.maxT.1 hs₁.1 f₀
    torusS := X.sImage_isTorus R.t R.maxT.1 hs₁.1 f₀
    closedS := X.sImageι_closed R.t R.maxT.1 hs₁.1 f₀
    intersection := X.range_sImageι R.t R.maxT.1 hs₁.1 f₀ _ hI s₁ hf₀ hs₁
    v := X.torusV R.t R.maxT.1 R.v hk
    quotient := ⟨hfl.1, X.torusV_surjective R.t R.maxT.1 R.v hk, hfl.2,
      X.range_kernel_torusV R.t R.maxT.1 hs₁.1 f₀ _ hI s₁ hf₀ hs₁ i R.v hk hwker ha hz gen⟩
    v_spec := X.torusIncl_torusV R.t R.maxT.1 R.v hk }⟩

/-- The rational stable centralizer satisfies both conditions of the construction. -/
theorem adelicEnlargementReduction : AdelicEnlargementReductionStatement.{u} := by
  intro hred F _ _ G hG θ p hqs R
  refine AdelicPair.nonempty_of_generation hG θ (StableIndexCount.stableι_closed hG θ p)
    R (hred hG θ p hqs) (center_inf_stable hG θ p).symm ?_
  intro K c hc hI hZ
  exact range_stableι_le hG θ p c hc hZ ((range_identityComponent_full_le hG θ p).trans hI)

end Langlands.Stabilization.TwistedElliptic
