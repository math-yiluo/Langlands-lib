import Langlands.Stabilization.TwistedElliptic.StableCovolumeProof
import Langlands.Stabilization.TwistedElliptic.StableIdentityReductiveProof
import Langlands.GroupScheme.IdentityComponentPowerLift
import Langlands.GroupScheme.Absolute.BorelExistenceCoordinates
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Finiteness.Finsupp

/-! # Characters of the stable centralizer and its split component -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Centralizer

universe u

namespace ComponentCharacters

/-- On a reduced Noetherian ring, the finitely many minimal prime
quotients detect the roots of unity killed by a fixed positive power. -/
private theorem finite_roots (R : Type u) [CommRing R] [IsReduced R] [IsNoetherianRing R]
    (n : ℕ) [NeZero n] : Finite (rootsOfUnity n R) := by
  have : Finite (minimalPrimes R) := (minimalPrimes.finite_of_isNoetherianRing R).to_subtype
  have (p : minimalPrimes R) : p.val.IsPrime := Ideal.IsMinimalPrime.isPrime p.property
  let f : rootsOfUnity n R → ∀ p : minimalPrimes R, rootsOfUnity n (R ⧸ p.val) :=
    fun x p => ⟨Units.map (Ideal.Quotient.mk p.val).toMonoidHom x.val, by
      rw [mem_rootsOfUnity, ← map_pow, (mem_rootsOfUnity _ _).mp x.property, map_one]⟩
  refine Finite.of_injective f ?_
  intro x y h
  apply Subtype.ext
  apply Units.ext
  apply sub_eq_zero.mp
  apply Ideal.mem_bot.mp
  rw [← nilradical_eq_bot_iff.mpr (inferInstance : IsReduced R)]
  change _ ∈ (⊥ : Ideal R).radical
  rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
  intro p hp
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  rw [map_sub, sub_eq_zero]
  exact congrArg (fun t : rootsOfUnity n (R ⧸ p) => t.val.val) (congrFun h ⟨p, hp⟩)

variable {F : Type u} [Field F] (I : GroupScheme (Spec (CommRingCat.of F)))
  [Smooth I.X.hom] [IsAffineHom I.X.hom]

/-- A character trivial on the identity component is a root of unity at
the universal point, with exponent independent of the character. -/
theorem finite_ker_identityComponent :
    Finite (characterRestrict (identityComponentι I)).ker := by
  obtain ⟨P⟩ := IdentityComponent.exists_powerLift I
  have : NeZero P.exponent := ⟨P.pos.ne'⟩
  have : IsReduced I.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field F _ I.X.hom
  have := BorelExistence.isNoetherianRing_globalSections I
  have := finite_roots Γ(I.X.left, ⊤) P.exponent
  let f : (characterRestrict (identityComponentι I)).ker →
      rootsOfUnity P.exponent Γ(I.X.left, ⊤) :=
    fun χ => ⟨characterEval χ.val I.X (𝟙 I.X), by
      have hχ : characterRestrict (identityComponentι I) χ.val = 0 := χ.property
      rw [mem_rootsOfUnity, ← map_pow, ← P.fac, ← characterEval_characterRestrict, hχ,
        characterEval_zero]⟩
  refine Finite.of_injective f ?_
  intro χ ψ he
  have h : characterEval χ.val I.X (𝟙 I.X) = characterEval ψ.val I.X (𝟙 I.X) :=
    congrArg Subtype.val he
  apply Subtype.ext
  apply rationalCharacters.ext_characterEval
  intro T x
  rw [← Category.comp_id x, characterEval_naturality, characterEval_naturality, h]

/-- Finite generation passes from the identity component to the full group. -/
theorem finite_of_identityComponent (hI : IsConnectedReductive (identityComponent I)) :
    Module.Finite ℤ (rationalCharacters I) := by
  obtain ⟨_, hfin⟩ := rationalCharacterLattice F _ hI
  let f := (characterRestrict (identityComponentι I)).toIntLinearMap
  have : Finite (LinearMap.ker f) := finite_ker_identityComponent I
  refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker f ?_ ?_⟩
  · exact IsNoetherian.noetherian _
  · rw [top_inf_eq]
    exact Submodule.FG.of_finite

/-- If every central split torus of the identity component stays central,
a split component of the group lifts to a split component of the identity component. -/
theorem lift_splitComponent
    (hc : ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ identityComponent I),
      IsCentralSplitTorus t → IsCentral (t ≫ identityComponentι I))
    {A : CommGroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ I}
    (ha : IsSplitComponent a) :
    ∃ b : A.toGrp ⟶ identityComponent I, b ≫ identityComponentι I = a ∧ IsSplitComponent b := by
  have hj := IdentityComponent.isClosedSubgroup_identityComponentι I
  have hm : Mono (identityComponentι I).hom.hom := Over.mono_of_mono_left _
  obtain ⟨b, hb, _⟩ := IdentityComponent.existsUnique_factor_of_isSplitTorus I ha.1.1.1 a
  rw [← hb] at ha
  refine ⟨b, hb, ⟨IsSplitSubtorus.of_comp hj ha.1.1, IsCentral.of_comp hm ha.1.2⟩, ?_⟩
  intro T t ht f hf
  apply ha.2 T (t ≫ identityComponentι I) ⟨ht.1.comp hj, hc T t ht⟩ f
  rw [← Category.assoc, hf]

/-- The kernel on the split component lies in the finite kernel of
restriction to the identity component. -/
theorem ker_le_torsion (hI : IsConnectedReductive (identityComponent I))
    {A : CommGroupScheme (Spec (CommRingCat.of F))} {b : A.toGrp ⟶ identityComponent I}
    (hb : IsSplitComponent b) :
    (characterRestrict (b ≫ identityComponentι I)).ker ≤
      AddCommGroup.torsion (rationalCharacters I) := by
  have hinj := characterRestrict_injective_of_centralSplitTorusCharacter
    centralSplitTorusCharacter hI hb
  have := finite_ker_identityComponent I
  intro χ hχ
  have hk : χ ∈ (characterRestrict (identityComponentι I)).ker := by
    rw [AddMonoidHom.mem_ker, characterRestrict_comp, AddMonoidHom.comp_apply] at hχ
    exact hinj (hχ.trans (map_zero _).symm)
  let x : (characterRestrict (identityComponentι I)).ker := ⟨χ, hk⟩
  obtain ⟨n, hn, he⟩ := (isOfFinAddOrder_of_finite x).exists_nsmul_eq_zero
  exact (AddCommGroup.mem_torsion χ).mpr
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, congrArg Subtype.val he⟩)

end ComponentCharacters

/-- Rational characters of a stable centralizer are finitely generated,
and restriction to a split component has torsion kernel and finite-index image. -/
theorem stableSplitComponent : StableSplitComponentStatement.{u} := by
  intro F _ _ G hG θ p hp
  have hI := stableIdentityReductive hG θ p hp
  refine ⟨ComponentCharacters.finite_of_identityComponent _ hI, ?_⟩
  intro A a ha
  refine ⟨?_, CharacterRestrictionFiniteIndex.finiteIndex_range_characterRestrict a ha.1⟩
  obtain ⟨b, hb, hsplit⟩ := ComponentCharacters.lift_splitComponent _ (by
    intro T t ht
    have : IsAffineHom T.toGrp.X.hom := ht.1.1.isAffineHom
    exact isCentral_stable_of_identityComponent hG θ p t ht.2) ha
  rw [← hb]
  exact ComponentCharacters.ker_le_torsion _ hI hsplit

end Langlands.Stabilization.TwistedElliptic
