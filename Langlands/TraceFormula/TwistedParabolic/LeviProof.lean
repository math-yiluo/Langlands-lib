import Langlands.TraceFormula.TwistedParabolic.LeviStatement
import Langlands.TraceFormula.TwistedParabolic.RationalProof
import Langlands.GroupScheme.Dynamic.NormalizedLimits
import Langlands.GroupScheme.Rational.StandardCocharacterProof
import Langlands.GroupScheme.Rational.StandardParabolicOrderProof
import Langlands.GroupScheme.Rational.EndpointReductions

/-! # Twisted Levi decomposition on rational points -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedParabolic

open GroupScheme Global Global.AdelicGroupPoints Global.ArthurTruncation

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {X : Type v}

section Principal

variable [NumberField F] {H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine H.X.left]

/-- Comparison for any subgroup functor presented by a closed immersion. -/
theorem map_principal_of_represented {A : SubgroupFunctor G} (j : H ⟶ G)
    [IsClosedImmersion j.hom.hom.left] (hj : A.IsRepresentedBy j) :
    (A.carrier (Over.mk (𝟙 _))).map (principal F G) = parabolicRationalImage j := by
  have natural (x : Sections H) : principal F G (x ≫ j.hom.hom) =
      AdelicGroupPoints.map F H G j (principal F H x) := by
    change AdelicGroupPoints.rational F G (basePointEquiv (x ≫ j.hom.hom)) = _
    rw [basePointEquiv_comp]
    exact DFunLike.congr_fun (rational_naturality F H j) (basePointEquiv x)
  rw [← hj.2]
  apply Subgroup.ext
  intro y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨⟨_, ⟨basePointEquiv (x ≫ j.hom.hom), rfl⟩⟩,
      ⟨_, ⟨basePointEquiv x, rfl⟩, (natural x).symm⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hz
    obtain ⟨x, rfl⟩ := (basePointEquiv (G := H)).surjective q
    exact ⟨_, ⟨x, rfl⟩, (natural x).trans hq⟩

end Principal

namespace RationalSpace

variable (B : RationalSpace G X)

/-- When the base point preserves a subgroup, preservation at a translate
is exactly preservation by the corresponding inner automorphism. -/
private theorem preserves_chart_iff {A : SubgroupFunctor G} (h : Preserves B.theta A)
    (g : Sections G) : Preserves (B.adjoint (B.toTwistedSpace.chart B.base g)) A ↔
      Preserves (G.innerIso g) A := by
  unfold adjoint Preserves
  rw [Equiv.symm_apply_apply, Iso.trans_hom, SubgroupFunctor.comap_comp]
  rw [SubgroupFunctor.eq_comap_iso_iff B.theta, (SubgroupFunctor.eq_comap_iso_iff B.theta).mp h]

private theorem preserves_inner_of_normalized {A P : SubgroupFunctor G}
    (hn : A.IsNormalizedBy P) {g : Sections G} (hg : g ∈ P.carrier (Over.mk (𝟙 _))) :
    Preserves (G.innerIso g) A := by
  apply SubgroupFunctor.ext
  intro U
  apply Subgroup.ext
  intro x
  rw [SubgroupFunctor.mem_comap, comp_innerIso_hom]
  have hp : G.constantPoint g U ∈ P.carrier U := P.comp_mem _ hg
  refine ⟨hn U _ _ hp, fun hx => ?_⟩
  have h := hn U _ _ (inv_mem hp) hx
  simpa only [inv_inv, inv_mul_cancel_left, ← mul_assoc, inv_mul_cancel, one_mul,
    inv_mul_cancel_right] using h

open Dynamic

/-- In a dynamic parabolic a point normalizing the dynamic Levi centralizes
its defining cocharacter. Take limits of the conjugated cocharacter. -/
private theorem centralizes_of_preserves [IsSeparated G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) {g : Sections G}
    (hg : g ∈ (Dynamic.parabolic χ).carrier (Over.mk (𝟙 _)))
    (hn : Preserves (G.innerIso g) (centralizer χ)) :
    g ∈ (centralizer χ).carrier (Over.mk (𝟙 _)) := by
  obtain ⟨m, hm⟩ := exists_hasLimit χ hg
  have hmZ := hm.mem_centralizer χ
  rw [← torusCentralizer_gm_eq_dynamicCentralizer, mem_torusCentralizer] at hmZ
  rw [← torusCentralizer_gm_eq_dynamicCentralizer, mem_torusCentralizer_base_iff]
  apply hom_ext_points
  intro U t
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom]
  have ht := range_le_centralizer χ U (SubgroupFunctor.mem_range.mpr ⟨t, rfl⟩)
  have hc := (show centralizer χ ≤ (centralizer χ).comap (G.innerIso g).hom from
    le_of_eq hn) U ht
  rw [SubgroupFunctor.mem_comap, comp_innerIso_hom] at hc
  let a : U ⟶ Over.mk (𝟙 (Spec (CommRingCat.of F))) := Over.homMk U.hom (by simp)
  have hl := hm.comp χ a
  have h := (hasLimit_of_mem_centralizer χ hc).unique χ
    ((hl.mul χ (hasLimit_of_mem_centralizer χ ht)).mul χ hl.inv)
  rw [(hmZ U a t).eq, mul_inv_cancel_right] at h
  exact h

variable [IsSeparated G.X.hom] (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)

private theorem translate_inter_normalizer (hZ : Preserves B.theta (centralizer χ)) :
    B.translate ((Dynamic.parabolic χ).carrier (Over.mk (𝟙 _))) ∩
      B.normalizer (centralizer χ) = B.translate ((centralizer χ).carrier (Over.mk (𝟙 _))) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨g, hg, rfl⟩, hn⟩
    exact ⟨g, centralizes_of_preserves χ hg ((B.preserves_chart_iff hZ g).mp hn), rfl⟩
  · rintro _ ⟨g, hg, rfl⟩
    refine ⟨⟨g, centralizer_le_parabolic χ _ hg, rfl⟩, (B.preserves_chart_iff hZ g).mpr ?_⟩
    exact preserves_inner_of_normalized
      (P := centralizer χ) (fun _ _ _ ha hb => mul_mem (mul_mem ha hb) (inv_mem ha)) hg

omit [IsSeparated G.X.hom] in
/-- In left coordinates the right action passes its argument through the twist. -/
theorem right_chart (m n : Sections G) :
    B.right (B.toTwistedSpace.chart B.base m) n =
      B.toTwistedSpace.chart B.base (m * B.toTwistedSpace.ad B.base n) := by
  change B.right (B.left m B.base) n = B.left (m * B.toTwistedSpace.ad B.base n) B.base
  rw [B.commute, B.toTwistedSpace.right_eq_left_ad, B.mul_left]

private theorem bijOn_right_translate (hN : Preserves B.theta (unipotent χ)) :
    Set.BijOn (fun p : X × Sections G => B.right p.1 p.2)
      (B.translate ((centralizer χ).carrier (Over.mk (𝟙 _))) ×ˢ
        ((unipotent χ).carrier (Over.mk (𝟙 _)) : Set (Sections G)))
      (B.translate ((Dynamic.parabolic χ).carrier (Over.mk (𝟙 _)))) := by
  have had (n : Sections G) : n ∈ (unipotent χ).carrier (Over.mk (𝟙 _)) ↔
      B.toTwistedSpace.ad B.base n ∈ (unipotent χ).carrier (Over.mk (𝟙 _)) := by
    rw [B.compatible, ← SubgroupFunctor.mem_comap]
    exact Iff.of_eq (congrArg (fun A : SubgroupFunctor G =>
      n ∈ A.carrier (Over.mk (𝟙 _))) hN)
  have hlim {m n : Sections G} (hm : m ∈ (centralizer χ).carrier (Over.mk (𝟙 _)))
      (hn : n ∈ (unipotent χ).carrier (Over.mk (𝟙 _))) :
      HasLimit χ (m * B.toTwistedSpace.ad B.base n) m := by
    simpa only [mul_one] using
      (hasLimit_of_mem_centralizer χ hm).mul χ ((mem_unipotent χ).mp ((had n).mp hn))
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨d, n⟩ ⟨hd, hn⟩
    obtain ⟨m, hm, rfl⟩ := (show d ∈ B.translate _ from hd)
    exact ⟨_, (hlim hm hn).mem_parabolic χ, (B.right_chart m n).symm⟩
  · rintro ⟨d, n⟩ ⟨hd, hn⟩ ⟨d', n'⟩ ⟨hd', hn'⟩ he
    obtain ⟨m, hm, rfl⟩ := (show d ∈ B.translate _ from hd)
    obtain ⟨m', hm', rfl⟩ := (show d' ∈ B.translate _ from hd')
    have he' := (B.toTwistedSpace.chart B.base).injective
      ((B.right_chart m n).symm.trans (he.trans (B.right_chart m' n')))
    have hl := hlim hm hn
    rw [he'] at hl
    obtain rfl := hl.unique χ (hlim hm' hn')
    obtain rfl := (B.toTwistedSpace.ad B.base).injective (mul_left_cancel he')
    rfl
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨m, hm⟩ := exists_hasLimit χ hg
    have hz := hm.mem_centralizer χ
    obtain ⟨n, hn⟩ := (B.toTwistedSpace.ad B.base).surjective (m⁻¹ * g)
    refine ⟨(B.toTwistedSpace.chart B.base m, n), ⟨⟨m, hz, rfl⟩, (had n).mpr ?_⟩, ?_⟩
    · rw [hn, mem_unipotent]
      simpa only [inv_mul_cancel] using (hasLimit_of_mem_centralizer χ hz).inv.mul χ hm
    · exact (B.right_chart m n).trans (by rw [hn, mul_inv_cancel_left])

end RationalSpace

open RationalSpace

/-- The standard principal images, the simultaneous normalizer, the rational
right product decomposition and compatibility with parabolic inclusion. -/
theorem levi : LeviStatement.{u, v} := by
  intro F _ _ G _ hG T i _ hi ν hν J hJ
  let : IsClosedImmersion (Standard.leviHom i ν J).hom.hom.left :=
    Standard.isClosedSubgroup_leviHom i ν J
  let : IsAffine (Standard.leviScheme i ν J).X.left :=
    isAffine_of_isAffineHom (Standard.leviHom i ν J).hom.hom.left
  refine ⟨map_principal_of_represented _ (Standard.isRepresentedBy_parabolicHom i ν J),
    map_principal_of_represented _ (Standard.isRepresentedBy_leviHom i ν J),
    map_principal_of_represented _ (Standard.isRepresentedBy_unipotentHom i ν J), ?_⟩
  intro X B hθ hne
  obtain ⟨⟨b⟩, htrans⟩ := based F G hG T i hi ν hν B.theta hθ
  obtain ⟨-, hnorm, hclass⟩ := TwistedParabolic.rational F G hG T i hi ν hν X B hθ
  obtain ⟨hindex, _, n, -, hn⟩ := hclass b
  have hco := standardCocharacter F G hG T i hi ν hν
  have hord := (standardParabolicOrder F G hG T i hi ν hν).1
  have hstd (K : Set (characterLattice T)) (hK : K ⊆ simpleRelativeRoots i ν) :
      StandardAt i ν (standardParabolic i ν K) := by
    obtain ⟨⟨ζ, hζ⟩, he⟩ := hco K hK
    refine ⟨⟨_, (he ζ hζ).1⟩, ?_⟩
    rw [← ((hco ∅ (Set.empty_subset _)).2 ν (isStandardCocharacter_empty_self i ν)).1]
    exact (hord ∅ K (Set.empty_subset _) hK).1.mp (Set.empty_subset _)
  have hstable (K : Set (characterLattice T)) (hK : K ⊆ simpleRelativeRoots i ν)
      (hk : (B.parabolic i ν K).Nonempty) :
      Preserves B.theta (standardParabolic i ν K) ∧
      Preserves B.theta (standardLevi i ν K) ∧ Preserves B.theta (standardUnipotent i ν K) ∧
      B.parabolic i ν K = B.translate (standardParabolicPoints i ν K) ∧
      B.levi i ν K = B.translate (standardLeviPoints i ν K) := by
    obtain ⟨hs, ht⟩ := hnorm _ (hstd K hK)
    have hp := hs.mp hk
    have he := (htrans b K hK).2
    rw [(hindex K hK).1.mp hp] at he
    have hP : B.parabolic i ν K = B.translate (standardParabolicPoints i ν K) := ht hp
    refine ⟨hp, he.1, he.2, hP, ?_⟩
    obtain ⟨⟨ζ, hζ⟩, heq⟩ := hco K hK
    obtain ⟨eP, eM, -⟩ := heq ζ hζ
    have hm : Preserves B.theta (standardLevi i ν K) := he.1
    rw [eM] at hm
    rw [RationalSpace.levi, hP, standardParabolicPoints, standardLeviPoints, eP, eM]
    exact B.translate_inter_normalizer _ hm
  obtain ⟨hp, hm, hu, hP, hM⟩ := hstable J hJ hne
  obtain ⟨⟨ζ, hζ⟩, heq⟩ := hco J hJ
  obtain ⟨eP, eM, eN⟩ := heq ζ hζ
  refine ⟨hm, hu, ?_, hM, ?_, ?_⟩
  · rw [hP]
    rintro _ ⟨g, hg, rfl⟩
    apply (B.preserves_chart_iff hu g).mpr
    apply preserves_inner_of_normalized (P := standardParabolic i ν J) _ hg
    rw [eP, eN]
    exact Dynamic.unipotent_isNormalizedBy_parabolic _
  · rw [hM, hP, standardLeviPoints, standardParabolicPoints, standardUnipotentPoints, eP, eM, eN]
    rw [eN] at hu
    exact B.bijOn_right_translate _ hu
  · intro K hK hsub
    obtain ⟨hpK, -, -, -, hMK⟩ := hstable K hK (hne.mono hsub)
    let P : B.Stable i ν := ⟨_, hstd J hJ, hp⟩
    let Q : B.Stable i ν := ⟨_, hstd K hK, hpK⟩
    have hPQ : P ≤ Q := by
      apply n.le_iff_le.mp
      change (n P).val ⊆ (n Q).val
      rw [hn P, hn Q]
      exact hsub
    obtain ⟨hiff, hle⟩ := hord J K hJ hK
    obtain ⟨hlevi, hunip⟩ := hle (hiff.mpr hPQ)
    rw [hM, hMK]
    exact ⟨Set.image_mono (hlevi _), hunip⟩

end Langlands.TraceFormula.TwistedParabolic
