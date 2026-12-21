import Langlands.TraceFormula.TwistedParabolic.RationalStatement
import Langlands.TraceFormula.TwistedParabolic.BasedProof
import Langlands.GroupScheme.Rational.RankOneParabolicConjugacy
import Langlands.GroupScheme.Rational.ParabolicFunctorCocharacter
import Langlands.GroupScheme.Rational.StandardLeviLiftIndependence
import Langlands.GroupScheme.Rational.StandardParabolicOrderProof
import Langlands.GroupScheme.Rational.StandardCocharacterProof
import Langlands.GroupScheme.Rational.RootReflectionExistenceProof
import Langlands.GroupScheme.Rational.RelativeWeylCoxeterAssembly
import Langlands.GroupScheme.Rational.NormalizerParabolicPoints

/-! # Inclusion of rational twisted parabolic subsets -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedParabolic

open GroupScheme RationalSpace

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T} {X : Type v} {B : RationalSpace G X}

/-- Evaluation of the algebraic adjoint at a section is the bitorsor adjoint. -/
theorem RationalSpace.adjoint_sections (B : RationalSpace G X) (d : X) (g : Sections G) :
    B.toTwistedSpace.ad d g = g ≫ (B.adjoint d).hom.hom.hom := by
  obtain ⟨x, rfl⟩ := (B.toTwistedSpace.chart B.base).surjective d
  rw [adjoint, Equiv.symm_apply_apply, Iso.trans_hom, Grp.comp_hom_hom, ← Category.assoc,
    comp_innerIso_hom, constantPoint_rationalPoint]
  change B.toTwistedSpace.ad (B.toTwistedSpace.left x B.base) g = _
  rw [B.toTwistedSpace.ad_left, MulEquiv.trans_apply, B.compatible, MulAut.conj_apply]

variable [IsAffineHom G.X.hom]

/-- A rational normalizing point has its chart coordinate in the parabolic. -/
theorem RationalSpace.chart_mem_normalizer_iff (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν) (hB : FixesPair i ν B.theta)
    {P : SubgroupFunctor G} (hP : StandardAt i ν P) (g : Sections G) :
    B.toTwistedSpace.chart B.base g ∈ B.normalizer P ↔
      g ∈ P.carrier (Over.mk (𝟙 _)) ∧ Preserves B.theta P := by
  change P = P.comap (B.adjoint _).hom ↔ _
  rw [adjoint, Equiv.symm_apply_apply, Iso.trans_hom, SubgroupFunctor.comap_comp]
  constructor
  · intro he
    have hmin := hB.1
    unfold Preserves at hmin
    rw [(standardParabolicEndpoints F G hG T i hi ν hν).1] at hmin
    have hle : Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ i) ≤
        P.comap (G.innerIso g).hom := by
      apply (SubgroupFunctor.comap_iso_le_comap_iso_iff B.theta).mp
      rw [← he, ← hmin]
      exact hP.2
    have hg : g ∈ P.carrier (Over.mk (𝟙 _)) := by
      obtain ⟨⟨χ, rfl⟩, h0⟩ := hP
      obtain ⟨Q, j, hj, hjP⟩ := isParabolicFunctor_dynamic_of_parabolicDynamic parabolicDynamic hG χ
      rw [← hjP] at hle h0 ⊢
      exact mem_rationalPoints_of_minimalParabolic_le_comap hG i hi ν hν j hj h0 g hle
    rw [P.comap_innerIso_hom_eq_of_mem hg] at he
    exact ⟨hg, he⟩
  · rintro ⟨hg, hθ⟩
    rw [P.comap_innerIso_hom_eq_of_mem hg]
    exact hθ

/-- The rational normalizer is nonempty exactly in the stable case, when it is a translate. -/
theorem RationalSpace.normalizer_of_standard (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν) (hB : FixesPair i ν B.theta)
    (P : SubgroupFunctor G) (hP : StandardAt i ν P) :
    ((B.normalizer P).Nonempty ↔ Preserves B.theta P) ∧
      (Preserves B.theta P → B.normalizer P = B.translate (P.carrier (Over.mk (𝟙 _)))) := by
  have h := chart_mem_normalizer_iff hG hi hν hB hP
  refine ⟨⟨?_, fun hp => ⟨_, (h 1).mpr ⟨(P.carrier _).one_mem, hp⟩⟩⟩, ?_⟩
  · rintro ⟨d, hd⟩
    obtain ⟨g, rfl⟩ := (B.toTwistedSpace.chart B.base).surjective d
    exact ((h g).mp hd).2
  · intro hp
    ext d
    obtain ⟨g, rfl⟩ := (B.toTwistedSpace.chart B.base).surjective d
    rw [h, and_iff_left hp, translate, Equiv.image_eq_preimage_symm,
      Set.mem_preimage, Equiv.symm_apply_apply]
    rfl

/-- Rational points suffice to detect inclusion of the standard indices. -/
theorem subset_of_standardParabolicPoints_le (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    {J K : Set (characterLattice T)} (hJ : J ⊆ simpleRelativeRoots i ν)
    (hK : K ⊆ simpleRelativeRoots i ν)
    (hle : standardParabolicPoints i ν J ≤ standardParabolicPoints i ν K) : J ⊆ K := by
  have := hi.isSplitSubtorus.mono
  obtain ⟨D, hker⟩ := relativeRootReflectionExistence F G hG T i hi
  obtain ⟨ζ, hζ⟩ := (standardCocharacter F G hG T i hi ν hν K hK).1
  intro a ha
  let α : relativeRoots i := ⟨a, (hJ ha).1.1⟩
  have hn := D.representative_mem_standardLeviPoints hker ν (α := α) (J := J) ha
  have hm := hi.isSplitSubtorus.normalizerPoints_inf_standardParabolicPoints_le ν K
    (show (D.representative α).val ∈ normalizerPoints i ⊓ standardParabolicPoints i ν K from
      ⟨(D.representative α).property, hle (standardLevi_le_standardParabolic i ν J _ hn)⟩)
  have he := latticePairing_weylAction_of_mem_dynamicCentralizer i (D.representative α)
    (standardLevi_le_dynamicCentralizer i ν hζ _ hm) α.val
  rw [D.action, D.pair_self, two_zsmul, sub_add_cancel_left, map_neg, LinearMap.neg_apply] at he
  by_contra hnot
  have hp : 0 < latticePairing T α.val ζ := hζ.2.2 a (hJ ha) hnot
  omega

section Orbits

variable {A : Type*} {Δ : Set A} (σ : Equiv.Perm Δ)

/-- Pulling back along the orbit map preserves and reflects inclusion. -/
theorem roots_subset_roots_iff (I L : Index σ) : roots σ I ⊆ roots σ L ↔ I ⊆ L := by
  constructor
  · intro h o
    obtain ⟨a, rfl⟩ := Quotient.exists_rep o
    exact fun ha => (mem_roots σ L a).mp (h ((mem_roots σ I a).mpr ha))
  · rintro h a ⟨ha, hI⟩
    exact ⟨ha, h hI⟩

theorem roots_injective : Function.Injective (roots σ) := by
  intro I L h
  exact Set.Subset.antisymm ((roots_subset_roots_iff σ I L).mp h.subset)
    ((roots_subset_roots_iff σ L I).mp h.symm.subset)

/-- Membership invariant under the generator descends to the orbit quotient. -/
theorem existsUnique_roots_iff {J : Set A} (hJ : J ⊆ Δ) :
    (∃! I : Index σ, roots σ I = J) ↔ ∀ a : Δ, (σ a).val ∈ J ↔ a.val ∈ J := by
  constructor
  · rintro ⟨I, rfl, -⟩ a
    have he : orbit σ (σ a) = orbit σ a :=
      Quotient.sound ((Equiv.Perm.SameCycle.refl σ a).apply_left)
    rw [mem_roots, mem_roots, he]
  · intro h
    have hc : ∀ a b : Δ, σ.SameCycle a b → (a.val ∈ J) = (b.val ∈ J) := by
      rintro a _ ⟨z, rfl⟩
      apply propext
      induction z using Int.induction_on generalizing a with
      | zero => rfl
      | succ n ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ← ih, h]
      | pred n ih =>
        rw [zpow_sub_one, Equiv.Perm.mul_apply, ← ih, ← h (σ⁻¹ a), Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    let I : Index σ := Quotient.lift (fun a : Δ => a.val ∈ J) hc
    have hI : roots σ I = J := by
      ext x
      exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨hJ hx, hx⟩⟩
    exact ⟨I, hI, fun _ hL => roots_injective σ (hL.trans hI.symm)⟩

end Orbits

/-- An invariant set of simple roots comes from a unique set of orbits, and conversely. -/
theorem BasedAction.image_eq_iff {θ : G ≅ G} (b : BasedAction i ν θ)
    {J : Set (characterLattice T)} (hJ : J ⊆ simpleRelativeRoots i ν) :
    b.image J = J ↔ ∃! I : Index b.perm, roots b.perm I = J := by
  rw [existsUnique_roots_iff b.perm hJ]
  constructor
  · intro he a
    constructor
    · intro ha
      rw [← he] at ha
      obtain ⟨x, hx, hxa⟩ := ha
      exact (characterLattice.congr b.torus).injective hxa ▸ hx
    · exact fun ha => he ▸ (show (b.perm a).val ∈ b.image J from ⟨_, ha, rfl⟩)
  · intro h
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact (h ⟨x, hJ hx⟩).mpr hx
    · intro x hx
      obtain ⟨a, ha⟩ := b.perm.surjective ⟨x, hJ hx⟩
      have he : (b.perm a).val = x := congrArg Subtype.val ha
      exact ⟨a.val, (h a).mp (he.symm ▸ hx), he⟩

private theorem exists_standard_index (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    {P : SubgroupFunctor G} (hP : StandardAt i ν P) :
    ∃ J, J ⊆ simpleRelativeRoots i ν ∧ P = standardParabolic i ν J := by
  obtain ⟨⟨χ, rfl⟩, hle⟩ := hP
  exact (standardParabolicClassification F G hG T i hi ν hν).1 χ hle

private theorem standardAt_of_subset (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    {J : Set (characterLattice T)} (hJ : J ⊆ simpleRelativeRoots i ν) :
    StandardAt i ν (standardParabolic i ν J) := by
  obtain ⟨⟨ζ, hζ⟩, h⟩ := standardCocharacter F G hG T i hi ν hν J hJ
  refine ⟨⟨_, (h ζ hζ).1⟩, ?_⟩
  rw [← (standardParabolicEndpoints F G hG T i hi ν hν).1]
  exact ((standardParabolicOrder F G hG T i hi ν hν).1 ∅ J (Set.empty_subset _) hJ).1.mp
    (Set.empty_subset _)

/-- Transport and injectivity detect stability on the simple roots of the Levi. -/
theorem BasedAction.preserves_iff_image_eq (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν) {θ : G ≅ G}
    (b : BasedAction i ν θ) (hb : b.Transports)
    {J : Set (characterLattice T)} (hJ : J ⊆ simpleRelativeRoots i ν) :
    Preserves θ (standardParabolic i ν J) ↔ b.image J = J := by
  have ht := (hb J hJ).1
  constructor
  · intro hp
    have he := ((SubgroupFunctor.eq_comap_iso_iff θ).mp ht).symm.trans
      ((SubgroupFunctor.eq_comap_iso_iff θ).mp hp)
    exact congrArg Subtype.val ((standardParabolicOrder F G hG T i hi ν hν).2
      (a₁ := ⟨_, b.image_subset hJ⟩) (a₂ := ⟨_, hJ⟩) he)
  · intro he
    rw [he] at ht
    exact ht

private theorem orbit_order_iso (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    (b : BasedAction i ν B.theta) (hb : b.Transports) :
    ∃ e : Index b.perm ≃o B.Stable i ν,
      ∀ I, (e I).val = standardParabolic i ν (roots b.perm I) := by
  have hstable (I : Index b.perm) : Preserves B.theta (standardParabolic i ν (roots b.perm I)) := by
    apply (b.preserves_iff_image_eq hG hi hν hb (roots_subset b.perm I)).mpr
    apply (b.image_eq_iff (roots_subset b.perm I)).mpr
    exact ⟨I, rfl, fun _ h => roots_injective b.perm h⟩
  let f : Index b.perm → B.Stable i ν := fun I =>
    ⟨standardParabolic i ν (roots b.perm I),
      standardAt_of_subset hG hi hν (roots_subset b.perm I), hstable I⟩
  have hle (I L : Index b.perm) : f I ≤ f L ↔ I ≤ L :=
    ((standardParabolicOrder F G hG T i hi ν hν).1 _ _
      (roots_subset b.perm I) (roots_subset b.perm L)).1.symm.trans
        (roots_subset_roots_iff b.perm I L)
  have hsurj : Function.Surjective f := by
    rintro ⟨P, hP, hp⟩
    obtain ⟨J, hJ, rfl⟩ := exists_standard_index hG hi hν hP
    have he := (b.preserves_iff_image_eq hG hi hν hb hJ).mp hp
    obtain ⟨I, hI, -⟩ := (b.image_eq_iff hJ).mp he
    exact ⟨I, Subtype.ext (congrArg (standardParabolic i ν) hI)⟩
  exact ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff f hle) hsurj, fun _ => rfl⟩

/-- For stable standard parabolics the rational normalizer map reflects inclusion. -/
theorem RationalSpace.normalizer_subset_iff (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν) (hB : FixesPair i ν B.theta)
    (P Q : B.Stable i ν) : B.normalizer P.val ⊆ B.normalizer Q.val ↔ P ≤ Q := by
  have hP := chart_mem_normalizer_iff hG hi hν hB P.property.1
  have hQ := chart_mem_normalizer_iff hG hi hν hB Q.property.1
  constructor
  · intro h
    have hpts : P.val.carrier (Over.mk (𝟙 _)) ≤ Q.val.carrier (Over.mk (𝟙 _)) := by
      intro g hg
      exact ((hQ g).mp (h ((hP g).mpr ⟨hg, P.property.2⟩))).1
    obtain ⟨J, hJ, eJ⟩ := exists_standard_index hG hi hν P.property.1
    obtain ⟨K, hK, eK⟩ := exists_standard_index hG hi hν Q.property.1
    change P.val ≤ Q.val
    rw [eJ, eK] at hpts ⊢
    exact ((standardParabolicOrder F G hG T i hi ν hν).1 J K hJ hK).1.mp
      (subset_of_standardParabolicPoints_le hG hi hν hJ hK hpts)
  · intro h d hd
    obtain ⟨g, rfl⟩ := (B.toTwistedSpace.chart B.base).surjective d
    exact (hQ g).mpr ⟨(show P.val ≤ Q.val from h) _ ((hP g).mp hd).1, Q.property.2⟩

private theorem normalizer_order_iso (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν) (hB : FixesPair i ν B.theta) :
    ∃ n : B.Stable i ν ≃o B.StandardSubsets i ν,
      ∀ P, (n P).val = B.normalizer P.val := by
  have h := RationalSpace.normalizer_of_standard hG hi hν hB
  let f : B.Stable i ν → B.StandardSubsets i ν := fun P =>
    ⟨B.normalizer P.val, (h _ P.property.1).1.mpr P.property.2, P.val, P.property.1, rfl⟩
  have hle (P Q : B.Stable i ν) : f P ≤ f Q ↔ P ≤ Q :=
    RationalSpace.normalizer_subset_iff hG hi hν hB P Q
  have hsurj : Function.Surjective f := by
    rintro ⟨_, hne, P, hP, rfl⟩
    exact ⟨⟨P, hP, (h P hP).1.mp hne⟩, rfl⟩
  exact ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff f hle) hsurj, fun _ => rfl⟩

/-- Rational standard parabolic subsets, ordered by inclusion, are indexed by
sets of orbits of simple relative roots under the based automorphism. -/
theorem rational : RationalStatement.{u, v} := by
  intro F _ _ G _ hG T i hi ν hν X B hB
  refine ⟨B.adjoint_sections, RationalSpace.normalizer_of_standard hG hi hν hB, ?_⟩
  intro b
  have hb := (based F G hG T i hi ν hν B.theta hB).2 b
  obtain ⟨e, he⟩ := orbit_order_iso (B := B) hG hi hν b hb
  obtain ⟨n, hn⟩ := normalizer_order_iso hG hi hν hB
  exact ⟨fun _ hJ => ⟨b.preserves_iff_image_eq hG hi hν hb hJ, b.image_eq_iff hJ⟩, e, n, he, hn⟩

end Langlands.TraceFormula.TwistedParabolic
