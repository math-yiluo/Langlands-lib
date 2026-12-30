import Langlands.Stabilization.TwistedElliptic.AnisotropicResolution
import Langlands.Stabilization.TwistedElliptic.TorusResolutionProof
import Langlands.Stabilization.TwistedElliptic.StableCovolumeProof
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.CentralIsogeny.TorusCentralizerReflection
import Langlands.GroupScheme.Rational.NumberFieldAnisotropicMaximalTorusProof
import Langlands.GroupScheme.SimplyConnected.CoverDynamicLift
import Langlands.GroupScheme.Rational.AnisotropicSplitTorusHom
import Langlands.GroupScheme.Rational.SplitTorusFactorization

/-! # Anisotropic resolutions and centrality via the derived cover -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy.SimultaneousTransfer Centralizer

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "𝔾ₘ" => Gm (Spec (CommRingCat.of F))

namespace TorusResolution

/-- In a connected reductive group, a cocharacter commuting with the image
of an anisotropic maximal torus in the derived cover is central. -/
theorem central_of_commuting_cover_torus
    {D C : GroupScheme (Spec (CommRingCat.of F))} {d : D ⟶ G} {π : C ⟶ D}
    (h : IsSimplyConnectedDerivedCover d π)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {s : S.toGrp ⟶ C}
    (hs : IsMaximalTorus s) (ha : IsAnisotropic S.toGrp)
    (χ : (𝔾ₘ).toGrp ⟶ G) (hχ : SubgroupFunctor.range χ ≤ torusCentralizer (s ≫ π ≫ d)) :
    IsCentral χ := by
  have hπ := h.isSimplyConnectedCover.isCentralIsogeny
  have : Mono d.hom.hom := h.isDerivedSubgroup.isRepresentedBy.1
  have : IsAffineHom S.toGrp.X.hom := hs.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  obtain ⟨ψ, he, -⟩ := CoverPreimage.exists_cover_cocharacter_dynamic_of_isConnectedReductive
    h.isConnectedReductive h.isDerivedSubgroup π hπ χ
  rw [← torusCentralizer_gm_eq_dynamicCentralizer,
    ← torusCentralizer_gm_eq_dynamicCentralizer] at he
  have hpre : (torusCentralizer (s ≫ π ≫ d)).comap (π ≫ d) = SubgroupFunctor.range s := by
    rw [← Category.assoc s π d, SubgroupFunctor.comap_comp π d,
      torusCentralizer_comp_comap_of_mono, hπ.torusCentralizer_comap hs.1]
    exact maximalTorusCentralizer F C
      h.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive S s hs
  have hψ : SubgroupFunctor.range ψ ≤ SubgroupFunctor.range s := by
    rw [← hpre]
    intro U x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    rw [SubgroupFunctor.mem_comap, Category.assoc, ← Grp.comp_hom_hom]
    intro V a t
    have ht : t ≫ (s ≫ π ≫ d).hom.hom ∈ (torusCentralizer (ψ ≫ π ≫ d)).carrier V := by
      rw [he]
      intro W b z
      have hz := hχ W (SubgroupFunctor.mem_range.mpr ⟨z, rfl⟩) W (𝟙 W) (b ≫ t)
      simpa only [Category.id_comp, Category.assoc] using hz.symm
    have hcomm := (ht V (𝟙 V) (a ≫ y)).symm
    simpa only [Category.id_comp, Category.assoc] using hcomm
  have hs' : (SubgroupFunctor.range s).IsRepresentedBy s := ⟨hs.2.1.mono_overHom, rfl⟩
  let f := hs'.liftOfLE ψ hψ
  have hf : f ≫ s = ψ := hs'.liftOfLE_comp _ _
  have hzero : ψ = 0 := by rw [← hf, ha.hom_eq_zero_of_isSplitTorus isSplitTorus_gm f,
    Limits.zero_comp]
  intro U x V a y
  have hy : y ∈ (torusCentralizer χ).carrier V := by
    rw [← he, hzero, Limits.zero_comp]
    intro W b z
    change Commute _ (z ≫ (1 : (𝔾ₘ).X ⟶ G.X))
    rw [MonObj.comp_one]
    exact Commute.one_right _
  have hc := (hy V (𝟙 V) (a ≫ x)).symm
  simpa only [Category.id_comp, Category.assoc] using hc

variable [NumberField F] (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G)

/-- Ellipticity carries the split directions of the stable centralizer's
centre into the ambient centre. -/
theorem central_of_anisotropic (hp : IsElliptic hG θ p)
    (R : TorusResolution (stableι hG θ p)) (ha : IsAnisotropic R.Ssc.toGrp)
    (χ : (𝔾ₘ).toGrp ⟶ G) (hχ : SubgroupFunctor.range χ ≤ R.S) : IsCentral χ := by
  let I := stable hG θ p
  let i := stableι hG θ p
  let j := identityComponentι I
  have hle : SubgroupFunctor.range χ ≤ SubgroupFunctor.range i := fun U _ hx => (hχ U hx).1
  have hi : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨R.closed.mono_overHom, rfl⟩
  let b := hi.liftOfLE χ hle
  have hb : b ≫ i = χ := hi.liftOfLE_comp _ _
  have hm : IsTorus (𝔾ₘ).toGrp := isSplitTorus_gm.isTorus
  have : ConnectedSpace (𝔾ₘ).toGrp.X.left := hm.connectedSpace
  have : IsAffineHom (𝔾ₘ).toGrp.X.hom := hm.isConnectedReductive_of_fieldSplitting.isAffineHom
  let c := IdentityComponent.factor I b
  have hc : c ≫ j ≫ i = χ := by
    rw [← Category.assoc, show c ≫ j = b from IdentityComponent.factor_identityComponentι I b, hb]
  have : Mono (j ≫ i).hom.hom :=
    ((IdentityComponent.isClosedSubgroup_identityComponentι I).comp R.closed).mono_overHom
  have hcent : IsCentral c := by
    apply central_of_commuting_cover_torus R.coverI R.maxSsc ha
    rw [← torusCentralizer_comp_comap_of_mono _ (j ≫ i)]
    intro U x hx
    obtain ⟨z, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    rw [SubgroupFunctor.mem_comap, Category.assoc z, ← Grp.comp_hom_hom, hc,
      torusCentralizer_eq_centralizer_range]
    simp only [Category.assoc, j, i, I]
    exact (hχ U (SubgroupFunctor.mem_range.mpr ⟨z, rfl⟩)).2
  obtain ⟨A, a, ha', ht⟩ := hp.2
  obtain ⟨f, hf⟩ := ha'.exists_factor isSplitTorus_gm
    (isCentral_stable_of_identityComponent hG θ p c hcent)
  have he : f ≫ a ≫ i = χ := by rw [← Category.assoc, hf, Category.assoc]; exact hc
  intro U x
  have hx := ht.2.1 U (SubgroupFunctor.mem_range.mpr ⟨x ≫ f.hom.hom, rfl⟩)
  rw [Category.assoc, ← Grp.comp_hom_hom, he] at hx
  exact hx.1

end TorusResolution

/-- Choose the cover torus anisotropic in the construction of `torusResolution_of_steps`.
The ambient torus retains its stability under the twisted adjoint action. -/
theorem exists_anisotropicResolution [NumberField F] (hG : IsConnectedReductive G)
    (θ : G ≅ G) (p : rationalPoints G) (hqs : IsQuasiSemisimple θ p) :
    ∃ R : TorusResolution (stableι hG θ p), IsAnisotropic R.Ssc.toGrp ∧
      SubgroupFunctor.range (R.t ≫ (adjointAt θ p).hom) = SubgroupFunctor.range R.t := by
  have hclosed : IsClosedSubgroup (stableι hG θ p) := (stableCentralizer hG θ p).1
  obtain ⟨DG, CG, dG, πG, coverG⟩ := simplyConnectedDerivedCoverExistence F G hG
  obtain ⟨DI, CI, dI, πI, coverI⟩ :=
    simplyConnectedDerivedCoverExistence F (identityComponent (stable hG θ p)) (stableIdentityReductive hG θ p hqs)
  obtain ⟨lift, hl⟩ := derivedCoverLift F _ G DI CI DG CG dI πI dG πG coverI coverG
    (identityComponentι (stable hG θ p) ≫ stableι hG θ p)
  obtain ⟨Ssc, s, hs, haS⟩ := numberFieldAnisotropicMaximalTorus F CI
    coverI.isSimplyConnectedCover.isSimplyConnected
  obtain ⟨hSclosed, T, t, ht, hcont, hcent, hstab⟩ := stableToralCentralizer hG θ p hqs DI CI dI πI coverI Ssc s hs
  obtain ⟨Tsc, tsc, htsc, hpre⟩ := derivedCoverMaximalTorusComap F G DG CG dG πG coverG T t ht
  set a := s ≫ πI ≫ dI ≫ identityComponentι (stable hG θ p) with ha
  set S := toralCentralizer (stableι hG θ p) a with hS
  have : IsClosedImmersion t.hom.hom.left := ht.2.1
  have : Mono t.hom.hom := Over.mono_of_mono_left _
  have : IsClosedImmersion tsc.hom.hom.left := htsc.2.1
  have : Mono tsc.hom.hom := Over.mono_of_mono_left _
  have htrep : (SubgroupFunctor.range t).IsRepresentedBy t := ⟨inferInstance, rfl⟩
  have htscrep : (SubgroupFunctor.range tsc).IsRepresentedBy tsc := ⟨inferInstance, rfl⟩
  -- the image of `Ssc` in `G` lies in `S`, hence in `T`
  have himage : ∀ (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ Ssc.toGrp.X),
      x ≫ (s ≫ lift ≫ πG ≫ dG).hom.hom ∈ S.carrier U := by
    intro U x
    have h1 : s ≫ lift ≫ πG ≫ dG = a ≫ stableι hG θ p := by
      rw [hl, ha]
      simp only [Category.assoc]
    rw [h1]
    exact range_comp_le_toralCentralizer _ a U (SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩)
  -- `f`
  have hfle : SubgroupFunctor.range (s ≫ lift) ≤ SubgroupFunctor.range tsc := by
    intro U x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    rw [hpre, SubgroupFunctor.mem_comap]
    apply hcont
    have := himage U y
    simpa only [Grp.comp_hom_hom, Category.assoc] using this
  let f := htscrep.liftOfLE (s ≫ lift) hfle
  have hf : f ≫ tsc = s ≫ lift := SubgroupFunctor.IsRepresentedBy.liftOfLE_comp _ _ _
  -- `r`
  have hrle : SubgroupFunctor.range (tsc ≫ πG ≫ dG) ≤ SubgroupFunctor.range t := by
    intro U x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    have hy : y ≫ tsc.hom.hom ∈ (SubgroupFunctor.range tsc).carrier U :=
      SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩
    rw [hpre, SubgroupFunctor.mem_comap] at hy
    simpa only [Grp.comp_hom_hom, Category.assoc] using hy
  let r := htrep.liftOfLE (tsc ≫ πG ≫ dG) hrle
  have hr : r ≫ t = tsc ≫ πG ≫ dG := SubgroupFunctor.IsRepresentedBy.liftOfLE_comp _ _ _
  -- `V`
  obtain ⟨V, v, hV, hv⟩ := torusClosedQuotient F T ht.1 (S.comap t)
    (isClosedRepresentable_comap_of_le ht.2.1 hSclosed hcont)
  have hcomplex : ∀ (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ Ssc.toGrp.X),
      x ≫ f.hom.hom ≫ (r ≫ v).hom.hom = 1 := by
    intro U x
    rw [Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc, ← mem_range_kernelι_iff,
      hv.2.2.2, SubgroupFunctor.mem_comap]
    have h2 : (x ≫ f.hom.hom) ≫ r.hom.hom ≫ t.hom.hom =
        x ≫ (s ≫ lift ≫ πG ≫ dG).hom.hom := by
      rw [← Grp.comp_hom_hom r t, hr, Category.assoc, ← Grp.comp_hom_hom f,
        ← Category.assoc f, hf]
      simp only [Category.assoc]
    rw [Category.assoc, h2]
    exact himage U x
  let R : TorusResolution (stableι hG θ p) :=
    { closed := hclosed
      DI := DI
      CI := CI
      DG := DG
      CG := CG
      dI := dI
      πI := πI
      dG := dG
      πG := πG
      coverI := coverI
      coverG := coverG
      lift := lift
      square := hl
      Ssc := Ssc
      s := s
      maxSsc := hs
      T := T
      t := t
      maxT := ht
      contains := hcont
      centralizes := hcent
      Tsc := Tsc
      tsc := tsc
      maxTsc := htsc
      preimage := hpre
      f := f
      f_spec := hf
      r := r
      r_spec := hr
      V := V
      torusV := hV
      v := v
      quotient := hv
      complex := hcomplex }
  exact ⟨R, haS, hstab⟩

/-- Anisotropic resolutions and the split directions of their toral subgroups. -/
theorem anisotropicResolution : AnisotropicResolutionStatement.{u} := by
  intro F _ _ G hG θ p hqs
  obtain ⟨R, ha, -⟩ := exists_anisotropicResolution hG θ p hqs
  exact ⟨⟨R, ha⟩, TorusResolution.central_of_anisotropic hG θ p⟩

end Langlands.Stabilization.TwistedElliptic
