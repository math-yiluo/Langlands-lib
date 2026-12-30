import Langlands.Stabilization.TwistedElliptic.GeometricAdelicEvaluation
import Langlands.Stabilization.TwistedElliptic.FixedTateGeometry
import Langlands.Stabilization.TwistedElliptic.EndoscopicRootsCover
import Langlands.Stabilization.TwistedElliptic.InnerFormCochain
import Langlands.Stabilization.Singular.InnerFundamentalProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof
import Langlands.GroupScheme.SubgroupIntersectionKernelComparison
import Langlands.GroupScheme.Torus.SplitSubtorusRetract
import Langlands.GroupScheme.Torus.LatticeGaloisContinuityProof

/-! # Comparing the two ambient tori and lifting the Galois discrepancy -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.AmbientComparison

open GroupScheme AlgebraicFundamentalGroup GeometricRoot Adelic

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 2000

variable {F : Type u} [Field F] [NumberField F]
  {T U V : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F
local notation "B" => CommGroupScheme.baseChange (toAlgebraicClosure F)

/-- Galois conjugation on a homomorphism between geometric tori. -/
def twist (σ : Gal F) (f : geometric T ⟶ geometric U) : geometric T ⟶ geometric U :=
  Additive.ofMul (GeometricEvaluation.conjugate σ (CommGroupScheme.groupHom f))

omit [NumberField F] in
private theorem twist_X (σ : Gal F) (f : geometric T ⟶ geometric U) (x : Adelic.X T) :
    latticeAction T σ x ≫ twist σ f = latticeAction U σ (x ≫ f) := by
  have hσ := galoisBaseMap_over F K σ
  symm
  apply Additive.toMul.injective
  change transportCocharacter _ _ hσ U.toGrp
      (CommGroupScheme.groupHom x ≫ CommGroupScheme.groupHom f) =
    transportCocharacter _ _ hσ T.toGrp (CommGroupScheme.groupHom x) ≫
      descentConjugate _ _ hσ (CommGroupScheme.groupHom f)
  simp only [transportCocharacter, descentConjugate, Functor.map_comp, Category.assoc,
    Iso.hom_inv_id_assoc]

private theorem test_twist (hT : IsTorus T.toGrp) (σ : Gal F)
    {f g : geometric T ⟶ geometric U}
    (h : ∀ x : Adelic.X T, latticeAction T σ x ≫ f = latticeAction T σ x ≫ g) : f = g := by
  have hs : IsSplitTorus (geometric T).toGrp := isSplitTorus_baseChange_of_isSepClosure (E := K) T hT
  apply hs.hom_ext_of_cocharacters_over_field
  intro x
  simpa only [(latticeAction T).self_inv_apply] using h (latticeAction T σ⁻¹ x)

/-- On tori the descent conjugate agrees with the pointwise characterization
used for Galois transport on adelic classes. -/
theorem twist_eq_conjugate (hT : IsTorus T.toGrp) (σ : Gal F) (f : geometric T ⟶ geometric U) :
    twist σ f = FixedTate.conjugate σ f := by
  apply test_twist hT σ
  intro x
  exact (twist_X σ f x).trans (FixedTate.action_comp σ x f)

private theorem twist_mul (hT : IsTorus T.toGrp) (σ τ : Gal F) (f : geometric T ⟶ geometric U) :
    twist (σ * τ) f = twist σ (twist τ f) := by
  apply test_twist hT (σ * τ)
  intro x
  rw [twist_X, map_mul, map_mul]
  change latticeAction U σ (latticeAction U τ (x ≫ f)) =
    latticeAction T σ (latticeAction T τ x) ≫ twist σ (twist τ f)
  rw [twist_X, twist_X]

private theorem twist_sub (hT : IsTorus T.toGrp) (σ : Gal F) (f g : geometric T ⟶ geometric U) :
    twist σ (f - g) = twist σ f - twist σ g := by
  apply test_twist hT σ
  intro x
  rw [twist_X, Preadditive.comp_sub, Preadditive.comp_sub, map_sub, twist_X, twist_X]

omit [NumberField F] in
private theorem twist_comp (σ : Gal F) (f : geometric T ⟶ geometric U) (g : geometric U ⟶ geometric V) :
    twist σ (f ≫ g) = twist σ f ≫ twist σ g :=
  congrArg Additive.ofMul (descentConjugate_comp (algebraBaseMap F K) (galoisBaseMap F K σ)
    (galoisBaseMap_over F K σ) (CommGroupScheme.groupHom f) (CommGroupScheme.groupHom g))

omit [NumberField F] in
private theorem twist_base (σ : Gal F) (f : T.toGrp ⟶ U.toGrp) :
    twist σ (geomTorusMap f) = geomTorusMap f :=
  congrArg Additive.ofMul (descentConjugate_baseChange (algebraBaseMap F K)
    (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) f)

private theorem lc_action (hT : IsTorus T.toGrp) :
    IsLocallyConstant fun σ : Gal F => latticeAction T σ := by
  obtain ⟨L, hL, h⟩ := torusLatticeGaloisContinuity F K T
    (isSplitTorus_baseChange_of_isSepClosure (E := K) T hT)
  apply InnerFormCochain.isLocallyConstant_of_fixing _ L
  intro σ τ hτ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hτ
  have ht : latticeAction T τ = 1 := (h τ hτ).2
  rw [map_mul, ht, mul_one]

private theorem lc_twist (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp)
    (f : geometric T ⟶ geometric U) : IsLocallyConstant fun σ : Gal F => twist σ f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  filter_upwards [(lc_action hT).eventually_eq σ, (lc_action hU).eventually_eq σ] with τ h₁ h₂
  change latticeAction T τ = latticeAction T σ at h₁
  change latticeAction U τ = latticeAction U σ at h₂
  apply test_twist hT τ
  intro x
  rw [twist_X, h₁, h₂, twist_X]

variable {I G : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} (R : TorusResolution i)

/-- The presentation of the algebraic fundamental group supplied by the ambient row. -/
private def model : Choice F G := ⟨R.T, R.t, R.maxT, R.DG, R.CG, R.dG, R.πG, R.coverG⟩

section
omit [NumberField F]

private theorem preimage_iso :
    ∃ e : R.Tsc ≅ (model R).scTorus, e.hom ≫ (model R).scToTorus = Additive.ofMul R.r := by
  have hp : ((SubgroupFunctor.range R.t).comap (R.πG ≫ R.dG)).IsRepresentedBy
      (model R).scInclusion :=
    ⟨(isClosedSubgroup_subgroupIntersectionFst _ R.maxT.2.1).mono_overHom,
      range_subgroupIntersectionFst_eq_comap _ _⟩
  have hr : ((SubgroupFunctor.range R.t).comap (R.πG ≫ R.dG)).IsRepresentedBy R.tsc :=
    ⟨R.maxTsc.2.1.mono_overHom, R.preimage⟩
  let e := hr.isoOfIsRepresentedBy hp
  have he : e.hom ≫ (model R).scInclusion = R.tsc :=
    SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp _ _
  refine ⟨CommGroupScheme.isoOfGroupIso e, ?_⟩
  have : Mono R.t.hom.hom := R.maxT.2.1.mono_overHom
  apply Additive.toMul.injective
  change e.hom ≫ CommGroupScheme.groupHom (model R).scToTorus = R.r
  apply EndoscopicTorus.grp_cancel_mono R.t
  rw [Category.assoc, R.r_spec]
  change e.hom ≫ CommGroupScheme.groupHom (model R).scToTorus ≫ (model R).inclusion = _
  rw [← Choice.scInclusion_comp, ← Category.assoc, he]
  rfl

private theorem cocharacter_image (x : Adelic.X R.T) :
    x ∈ (model R).corootImage K ↔ ∃ y : Adelic.X R.Tsc, y ≫ geomTorusMap R.r = x := by
  obtain ⟨e, he⟩ := preimage_iso R
  have hv : e.inv ≫ Additive.ofMul R.r = (model R).scToTorus := by
    rw [← he, Iso.inv_hom_id_assoc]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨y ≫ (B).map e.inv, ?_⟩
    rw [Category.assoc, geomTorusMap, ← Functor.map_comp, hv]
    rfl
  · rintro ⟨y, rfl⟩
    refine ⟨y ≫ (B).map e.hom, ?_⟩
    change (y ≫ (B).map e.hom) ≫ (B).map (model R).scToTorus = _
    rw [Category.assoc, ← Functor.map_comp, he]

private theorem injective_r :
    Function.Injective fun x : Adelic.X R.Tsc => x ≫ geomTorusMap R.r := by
  obtain ⟨e, he⟩ := preimage_iso R
  intro x y h
  have H : x ≫ (B).map e.hom = y ≫ (B).map e.hom := by
    apply (model R).corootMap_injective K
    change (x ≫ (B).map e.hom) ≫ (B).map (model R).scToTorus =
      (y ≫ (B).map e.hom) ≫ (B).map (model R).scToTorus
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, he]
    exact h
  exact (cancel_mono ((B).map e.hom)).mp H

end

private theorem cancel_r (hT : IsTorus T.toGrp) {f g : geometric T ⟶ geometric R.Tsc}
    (h : f ≫ geomTorusMap R.r = g ≫ geomTorusMap R.r) : f = g := by
  have hs : IsSplitTorus (geometric T).toGrp := isSplitTorus_baseChange_of_isSepClosure (E := K) T hT
  apply hs.hom_ext_of_cocharacters_over_field
  intro x
  apply injective_r R
  change (x ≫ f) ≫ geomTorusMap R.r = (x ≫ g) ≫ geomTorusMap R.r
  rw [Category.assoc, Category.assoc, h]

/-- Lift a geometric morphism whose cocharacter image is contained in the coroot image. -/
private theorem factor (hT : IsTorus T.toGrp) (f : geometric T ⟶ geometric R.T)
    (h : ∀ x : Adelic.X T, x ≫ f ∈ (model R).corootImage K) :
    ∃ g : geometric T ⟶ geometric R.Tsc, g ≫ geomTorusMap R.r = f := by
  choose l hl using fun x => (cocharacter_image R _).mp (h x)
  let L : Adelic.X T →+ Adelic.X R.Tsc := AddMonoidHom.mk' l (by
    intro x y
    apply injective_r R
    change l (x + y) ≫ geomTorusMap R.r = (l x + l y) ≫ geomTorusMap R.r
    rw [hl, Preadditive.add_comp, Preadditive.add_comp, hl, hl])
  have hs : IsSplitTorus (geometric T).toGrp := isSplitTorus_baseChange_of_isSepClosure (E := K) T hT
  obtain ⟨g, hg⟩ := hs.exists_hom_of_cocharacterMap L.toIntLinearMap
  refine ⟨g, hs.hom_ext_of_cocharacters_over_field fun x => ?_⟩
  rw [← Category.assoc, hg]
  exact hl x

variable {J H : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth J.X.hom] [IsAffineHom J.X.hom] {j : J ⟶ H} (S : TorusResolution j)
  {φ : overClosure G ≅ overClosure H} {t : geometric R.T ≅ geometric S.T}

private theorem lift_matching (h : Singular.MatchesTori K (model R) (model S) φ t) :
    ∃ a : geometric R.Tsc ⟶ geometric S.Tsc,
      a ≫ geomTorusMap S.r = geomTorusMap R.r ≫ t.hom := by
  apply factor S R.maxTsc.1
  intro x
  rw [← Category.assoc]
  exact h.mem_corootImage ((cocharacter_image R _).mpr ⟨x, rfl⟩)

private theorem lift_iso (h : Singular.MatchesTori K (model R) (model S) φ t) :
    ∃ a : geometric R.Tsc ≅ geometric S.Tsc,
      a.hom ≫ geomTorusMap S.r = geomTorusMap R.r ≫ t.hom := by
  obtain ⟨a, ha⟩ := lift_matching R S h
  obtain ⟨b, hb⟩ := lift_matching S R h.symm
  change b ≫ geomTorusMap R.r = geomTorusMap S.r ≫ t.inv at hb
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · apply cancel_r R R.maxTsc.1
    rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  · apply cancel_r S S.maxTsc.1
    rw [Category.assoc, ha, ← Category.assoc, hb, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, Category.id_comp]

private theorem lift_difference (hφ : Singular.IsInnerGeometric K φ)
    (h : Singular.MatchesTori K (model R) (model S) φ t) (σ : Gal F) :
    ∃ d : geometric R.T ⟶ geometric S.Tsc, d ≫ geomTorusMap S.r = twist σ t.hom - t.hom := by
  obtain ⟨t', ht', he⟩ := h.exists_galois hφ σ
  have ht : twist σ t.hom = t'.hom := by
    apply test_twist R.maxT.1 σ
    intro x
    rw [twist_X]
    exact he x
  apply factor S R.maxT.1
  intro x
  rw [Preadditive.comp_sub, ht]
  exact (Submodule.Quotient.eq _).mp (h.projection_eq ht' x)

/-- An isomorphism of geometric ambient rows and a locally constant homotopy
from it to each Galois conjugate, compatible with multiplication in the Galois group. -/
structure Comparison where
  a : geometric R.Tsc ≅ geometric S.Tsc
  b : geometric R.T ≅ geometric S.T
  d : Gal F → (geometric R.T ⟶ geometric S.Tsc)
  lc : IsLocallyConstant d
  square : a.hom ≫ geomTorusMap S.r = geomTorusMap R.r ≫ b.hom
  actA (σ : Gal F) : twist σ a.hom - a.hom = geomTorusMap R.r ≫ d σ
  actB (σ : Gal F) : twist σ b.hom - b.hom = d σ ≫ geomTorusMap S.r
  actD (σ τ : Gal F) : twist σ (d τ) = d (σ * τ) - d σ

/-- A geometric inner identification of the ambient groups gives a comparison
of the rows attached to any two resolutions. -/
theorem exists_comparison (φ : overClosure G ≅ overClosure H)
    (hφ : Singular.IsInnerGeometric K φ) : Nonempty (Comparison R S) := by
  obtain ⟨b, hb⟩ := Singular.exists_matchesTori (model R) (model S) φ
  obtain ⟨a, ha⟩ := lift_iso R S hb
  choose d hd using lift_difference R S hφ hb
  refine ⟨⟨a, b, d, ?_, ha, ?_, fun σ => (hd σ).symm, ?_⟩⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro σ
    filter_upwards [(lc_twist R.maxT.1 S.maxT.1 b.hom).eventually_eq σ] with τ ht
    change twist τ b.hom = twist σ b.hom at ht
    apply cancel_r S R.maxT.1
    rw [hd, hd, ht]
  · intro σ
    apply cancel_r S R.maxTsc.1
    have h := twist_comp σ a.hom (geomTorusMap S.r)
    rw [twist_base, ha, twist_comp, twist_base] at h
    rw [Preadditive.sub_comp, ← h, ha, Category.assoc, hd, Preadditive.comp_sub]
  · intro σ τ
    apply cancel_r S R.maxT.1
    have h := twist_comp σ (d τ) (geomTorusMap S.r)
    rw [twist_base, hd, twist_sub R.maxT.1] at h
    rw [← h, Preadditive.sub_comp, hd, hd, twist_mul R.maxT.1, sub_sub_sub_cancel_right]

end Langlands.Stabilization.TwistedElliptic.AmbientComparison
