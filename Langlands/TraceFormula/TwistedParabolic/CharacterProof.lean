import Langlands.TraceFormula.TwistedParabolic.CharacterStatement
import Langlands.Global.ArthurParabolicSpacesProof
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.Rational.ParabolicConjugacyRigidity
import Langlands.GroupScheme.Rational.RelativeTitsSystemProof
import Langlands.GroupScheme.Rational.RelativeWeylRootKernel
import Langlands.GroupScheme.Rational.StandardParabolicOrderProof

/-! # Independence of the fixed character space for a rational twisted parabolic -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedParabolic

open GroupScheme GroupScheme.RealTorusSpace Global.AdelicGroupPoints Global.ArthurParabolicSpaces

section Fixed

variable {E L : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup L] [Module ℝ L]

/-- An intertwiner bijective on an invariant subspace identifies the fixed spaces there. -/
private theorem bijOn_fixed (j : E →ₗ[ℝ] L) (W : Submodule ℝ E)
    (A : E →ₗ[ℝ] E) (B : L →ₗ[ℝ] L) (hA : ∀ x ∈ W, A x ∈ W)
    (hcomm : ∀ x, B (j x) = j (A x)) (hinj : Set.InjOn j W)
    (hsurj : ∀ y, ∃ x ∈ W, j x = y) :
    Set.BijOn j (W ⊓ LinearMap.ker (A - LinearMap.id) : Submodule ℝ E)
      (LinearMap.ker (B - LinearMap.id)) := by
  have hfix (x : E) (hx : x ∈ W) : j x ∈ LinearMap.ker (B - LinearMap.id) ↔
      x ∈ LinearMap.ker (A - LinearMap.id) := by
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, hcomm]
    exact ⟨fun h => hinj (hA x hx) hx h, congrArg j⟩
  refine ⟨fun x hx => (hfix x hx.1).mpr hx.2, fun _ hx _ hy => hinj hx.1 hy.1, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hsurj y
  exact ⟨x, ⟨hx, (hfix x hx).mp hy⟩, rfl⟩

end Fixed

variable {F : Type u} [Field F] {G P M : GroupScheme (Spec (CommRingCat.of F))}

private theorem comap_inv_eq {s : G ≅ G} {U V : SubgroupFunctor G}
    (h : U = V.comap s.hom) : U.comap s.inv = V := by
  rw [h, ← SubgroupFunctor.comap_comp, s.inv_hom_id, SubgroupFunctor.comap_id]

private theorem unique_restriction {U : SubgroupFunctor G} {p : P ⟶ G}
    (hp : U.IsRepresentedBy p) {s : G ≅ G} (hs : Preserves s U) :
    ∃! e : P ≅ P, Restricts s p e := by
  have hp' : U.IsRepresentedBy (p ≫ s.hom) := by
    have h := hp.comp_iso s
    rwa [comap_inv_eq hs] at h
  refine ⟨hp'.isoOfIsRepresentedBy hp, (hp'.isoOfIsRepresentedBy_hom_comp hp).symm, ?_⟩
  intro e he
  exact Iso.ext (hp.hom_ext (he.symm.trans (hp'.isoOfIsRepresentedBy_hom_comp hp).symm))

/-- The inner factor in the ambient adjoint lifts along the inclusion and disappears
on applying a rational character. -/
private theorem dual_eq_of_inner {U : SubgroupFunctor G} {p : P ⟶ G}
    (hp : U.IsRepresentedBy p) {s : G ≅ G} {a e : P ≅ P} (ha : Restricts s p a)
    {g : Sections G} (hg : g ∈ U.carrier (Over.mk (𝟙 _)))
    (he : Restricts (s ≪≫ G.innerIso g) p e) :
    realCharacterDualMap F P P e.hom = realCharacterDualMap F P P a.hom := by
  rw [← hp.2, SubgroupFunctor.mem_range] at hg
  obtain ⟨q, rfl⟩ := hg
  have h : e.hom = a.hom ≫ (P.innerIso q).hom := by
    apply hp.hom_ext
    unfold Restricts at he ha
    rw [← he, Iso.trans_hom, Category.assoc, innerIso_hom_comp, ← Category.assoc, ha,
      Category.assoc]
  apply LinearMap.ext
  intro x
  apply AddMonoidHom.ext
  intro χ
  change x (characterRestrict e.hom χ) = x (characterRestrict a.hom χ)
  apply congrArg x
  apply Additive.toMul.injective
  rw [characterRestrict_apply, characterRestrict_apply, h, Category.assoc, χ.comp_innerIso_hom]

private theorem levi_square {U : SubgroupFunctor G} {p : P ⟶ G}
    (hp : U.IsRepresentedBy p) {m : M ⟶ G} {l : M ⟶ P} (hl : l ≫ p = m)
    {s : G ≅ G} {e : P ≅ P} {f : M ≅ M} (he : Restricts s p e) (hf : Restricts s m f) :
    (realCharacterDualMap F M P l).comp (realCharacterDualMap F M M f.hom) =
      (realCharacterDualMap F P P e.hom).comp (realCharacterDualMap F M P l) := by
  have h : f.hom ≫ l = l ≫ e.hom := by
    apply hp.hom_ext
    unfold Restricts at he hf
    rw [Category.assoc, hl, ← hf, Category.assoc, ← he, ← Category.assoc, hl]
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, realCharacterDualMap_comp_apply,
    realCharacterDualMap_comp_apply, h]

private theorem dual_bijective {l : M ⟶ P}
    (h : Function.Bijective (characterRestrict l)) :
    Function.Bijective (realCharacterDualMap F M P l) := by
  let e := AddEquiv.ofBijective (characterRestrict l) h
  refine ⟨?_, ?_⟩
  · intro x y hxy
    apply AddMonoidHom.ext
    intro χ
    obtain ⟨ψ, rfl⟩ := h.2 χ
    exact congrArg (fun z : RealCharacterDual F P => z ψ) hxy
  · intro x
    refine ⟨x.comp e.symm.toAddMonoidHom, ?_⟩
    apply AddMonoidHom.ext
    intro χ
    exact congrArg x (e.symm_apply_apply χ)

variable [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T} {J : Set (characterLattice T)}
  {θ : G ≅ G}

/-- A rational conjugator between the parabolic and its translate by the based
isomorphism lies in the parabolic, since both contain the minimal parabolic. -/
private theorem chart_mem_and_preserves (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) (hJ : J ⊆ simpleRelativeRoots i ν)
    (hθ : FixesPair i ν θ) {g : Sections G}
    (hg : Preserves (θ ≪≫ G.innerIso g) (standardParabolic i ν J)) :
    g ∈ standardParabolicPoints i ν J ∧ Preserves θ (standardParabolic i ν J) := by
  let := hi.isSplitSubtorus.mono
  have hmin : standardParabolic i ν ∅ ≤ standardParabolic i ν J :=
    ((standardParabolicOrder F G hG T i hi ν hν).1 ∅ J (Set.empty_subset _) hJ).1.mp
      (Set.empty_subset _)
  have hmin' : standardParabolic i ν ∅ ≤ (standardParabolic i ν J).comap θ.inv := by
    exact (comap_inv_eq hθ.1).ge.trans (SubgroupFunctor.comap_mono hmin)
  unfold Preserves at hg
  rw [Iso.trans_hom, SubgroupFunctor.comap_comp] at hg
  have hmem := SubgroupFunctor.mem_of_eq_comap_innerIso_of_tits
    (relativeTitsSystem F G hG T i hi ν hν).isTitsSystem (hmin' _) (hmin _) g (comap_inv_eq hg)
  rw [SubgroupFunctor.comap_innerIso_hom_eq_of_mem _ hmem] at hg
  exact ⟨hmem, hg⟩

private theorem levi_bijective (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) (hJ : J ⊆ simpleRelativeRoots i ν) :
    Function.Bijective (realCharacterDualMap F _ _ (Standard.leviToParabolic i ν J)) := by
  obtain ⟨⟨ζ, hζ⟩, hall⟩ := standardCocharacter F G hG T i hi ν hν J hJ
  obtain ⟨hPζ, hMζ, -⟩ := hall ζ hζ
  have hp : (Dynamic.parabolic (CommGroupScheme.groupHom ζ ≫ i)).IsRepresentedBy
      (Standard.parabolicHom i ν J) := hPζ ▸ Standard.isRepresentedBy_parabolicHom i ν J
  have hm : (Dynamic.centralizer (CommGroupScheme.groupHom ζ ≫ i)).IsRepresentedBy
      (Standard.leviHom i ν J) := hMζ ▸ Standard.isRepresentedBy_leviHom i ν J
  have hl : Dynamic.centralizerToParabolic hp hm = Standard.leviToParabolic i ν J := by
    apply hp.hom_ext
    rw [Dynamic.centralizerToParabolic_comp, Standard.leviToParabolic_comp]
  rw [← hl]
  exact dual_bijective
    (Dynamic.parabolicCharacterEquiv hp (Standard.isClosedSubgroup_parabolicHom i ν J) hm).bijective

/-- Transport the defining standard cocharacter, then use uniqueness of the standard index. -/
private theorem image_eq_of_preserves (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) (hJ : J ⊆ simpleRelativeRoots i ν)
    (b : BasedAction i ν θ) (hθ : Preserves θ (standardParabolic i ν J)) : b.image J = J := by
  obtain ⟨⟨ζ, hζ⟩, hall⟩ := standardCocharacter F G hG T i hi ν hν J hJ
  have hζ' : IsStandardCocharacter i ν (b.image J) (cocharacterLattice.congr b.torus ζ) := by
    refine ⟨b.image_subset hJ, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      rw [latticePairing_congr, hζ.2.1 a ha]
    · intro a
      obtain ⟨c, rfl⟩ := (characterLattice.congr b.torus).surjective a
      intro hc hn
      rw [latticePairing_congr]
      exact hζ.2.2 c ((b.simple c).mp hc) fun h => hn ⟨c, h, rfl⟩
  have htrans : standardParabolic i ν J = (standardParabolic i ν (b.image J)).comap θ.hom := by
    rw [(hall ζ hζ).1, ((standardCocharacter F G hG T i hi ν hν _ hζ'.1).2 _ hζ').1,
      Dynamic.parabolic_eq_comap_of_iso _ θ, Category.assoc, b.square]
    rw [← Category.assoc]
    rfl
  have heq := (comap_inv_eq htrans).symm.trans (comap_inv_eq hθ)
  exact congrArg Subtype.val ((standardParabolicOrder F G hG T i hi ν hν).2
    (a₁ := ⟨b.image J, hζ'.1⟩) (a₂ := ⟨J, hJ⟩) heq)

private theorem stable_annihilator (b : BasedAction i ν θ) (h : b.image J = J)
    (v : V T) (hv : v ∈ rootAnnihilator T J) :
    cocharacterMapReal b.torus.hom v ∈ rootAnnihilator T J := by
  rw [mem_rootAnnihilator] at hv ⊢
  intro a ha
  rw [← h] at ha
  obtain ⟨c, hc, rfl⟩ := ha
  rw [eval_eq_pair]
  have hcv := hv c hc
  rw [eval_eq_pair] at hcv
  exact (pair_congr b.torus (1 ⊗ₜ[ℤ] c) v).trans hcv

private theorem torus_square (b : BasedAction i ν θ)
    {a : Standard.parabolicScheme i ν J ≅ Standard.parabolicScheme i ν J}
    (ha : Restricts θ (Standard.parabolicHom i ν J) a) (v : V T) :
    realCharacterDualMap F _ _ a.hom (toCharacterDual F i ν J v) =
      toCharacterDual F i ν J (cocharacterMapReal b.torus.hom v) := by
  have h : torusToParabolic F i ν J ≫ a.hom =
      CommGroupScheme.groupHom b.torus.hom ≫ torusToParabolic F i ν J := by
    apply (Standard.isRepresentedBy_parabolicHom i ν J).hom_ext
    unfold Restricts at ha
    rw [Category.assoc, ← ha, ← Category.assoc, torusToParabolic_comp, b.square,
      Category.assoc, torusToParabolic_comp]
  apply AddMonoidHom.ext
  intro χ
  change toCharacterDual F i ν J v (characterRestrict a.hom χ) =
    toCharacterDual F i ν J (cocharacterMapReal b.torus.hom v) χ
  rw [toCharacterDual_apply, toCharacterDual_apply, pair_cocharacterMapReal]
  have hχ := congrArg (fun f => characterRestrict f χ) h
  simp only [characterRestrict_comp, AddMonoidHom.comp_apply] at hχ
  exact congrArg (fun ψ : rationalCharacters T.toGrp => pair T ((1 : ℝ) ⊗ₜ[ℤ] ψ) v) hχ

private theorem levi_fixed (j : RealCharacterDual F M →ₗ[ℝ] RealCharacterDual F P)
    (hj : Function.Bijective j) {e : P ≅ P} {f : M ≅ M}
    (h : j.comp (realCharacterDualMap F M M f.hom) = (realCharacterDualMap F P P e.hom).comp j) :
    Set.BijOn j (fixedDual f) (fixedDual e) := by
  have htop := bijOn_fixed j ⊤ (realCharacterDualMap F M M f.hom)
    (realCharacterDualMap F P P e.hom) (fun _ _ => Submodule.mem_top)
    (fun x => DFunLike.congr_fun h.symm x) hj.1.injOn (fun y => by
      obtain ⟨x, rfl⟩ := hj.2 y
      exact ⟨x, Submodule.mem_top, rfl⟩)
  rw [top_inf_eq] at htop
  exact htop

private theorem torus_fixed [Mono i.hom.hom.left]
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    (hJ : J ⊆ simpleRelativeRoots i ν) (b : BasedAction i ν θ) (h : b.image J = J)
    {a : Standard.parabolicScheme i ν J ≅ Standard.parabolicScheme i ν J}
    (ha : Restricts θ (Standard.parabolicHom i ν J) a) :
    Set.BijOn (toCharacterDual F i ν J) (b.fixedA J) (fixedDual a) := by
  obtain ⟨D, -⟩ := relativeRootReflectionExistence F G hG T i hi
  have hj := (parabolicSpacesComparison F G hG T i hi ν hν D J hJ).2.2.2.2
  refine bijOn_fixed (toCharacterDual F i ν J) (rootAnnihilator T J)
    (cocharacterMapReal b.torus.hom) (realCharacterDualMap F _ _ a.hom)
    (stable_annihilator b h) (torus_square b ha) ?_ ?_
  · intro x hx y hy hxy
    exact congrArg Subtype.val (hj.1 (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  · intro y
    obtain ⟨x, hx⟩ := hj.2 y
    exact ⟨x.val, x.property, hx⟩

/-- All rational representatives act alike on the parabolic character dual. Restriction to
its Levi and projection from the minimal space give the two fixed-space comparisons. -/
theorem characterStatement : CharacterStatement.{u,v} := by
  intro F _ _ G _ hG T i _ hi ν hν X B hB J hJ P M p m j
  have hp := Standard.isRepresentedBy_parabolicHom i ν J
  have hm := Standard.isRepresentedBy_leviHom i ν J
  have hj : Function.Bijective j := levi_bijective hG hi hν hJ
  refine ⟨hj, fun _ hd => unique_restriction hp hd, fun _ hz => unique_restriction hm hz.2, ?_⟩
  intro d hd e he
  have hchart (z : X) (hz : z ∈ B.parabolic i ν J) :=
    chart_mem_and_preserves hG hi hν hJ hB (g := (B.toTwistedSpace.chart B.base).symm z) hz
  have hθ := (hchart d hd).2
  obtain ⟨a, ha, -⟩ := unique_restriction hp hθ
  have common (z : X) (hz : z ∈ B.parabolic i ν J) (c : P ≅ P)
      (hc : Restricts (B.adjoint z) p c) :
      realCharacterDualMap F P P c.hom = realCharacterDualMap F P P a.hom :=
    dual_eq_of_inner hp ha (hchart z hz).1 hc
  have heq := common d hd e he
  refine ⟨fun z hz c hc => heq.trans (common z hz c hc).symm, ?_, ?_⟩
  · intro z hz f hf
    obtain ⟨c, hc, -⟩ := unique_restriction hp hz.1
    have hs := levi_square hp (Standard.leviToParabolic_comp i ν J) hc hf
    have hcomm : j.comp (realCharacterDualMap F M M f.hom) =
        (realCharacterDualMap F P P e.hom).comp j := by
      rw [heq.trans (common z hz.1 c hc).symm]
      exact hs
    exact ⟨hcomm, levi_fixed j hj hcomm⟩
  · intro b
    have hfix : fixedDual e = fixedDual a := by
      unfold fixedDual
      rw [heq]
    rw [heq, hfix]
    exact ⟨torus_square b ha, torus_fixed hG hi hν hJ b (image_eq_of_preserves hG hi hν hJ b hθ) ha⟩

end Langlands.TraceFormula.TwistedParabolic
