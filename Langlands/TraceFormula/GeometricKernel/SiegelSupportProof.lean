import Langlands.TraceFormula.GeometricKernel.SiegelSupport
import Langlands.TraceFormula.GeometricKernel.StructureProof
import Langlands.TraceFormula.TwistedParabolic.ProjectionProof
import Langlands.Global.ArthurSiegelReductionProof
import Langlands.Global.ArthurWeylHeightCharacters
import Langlands.Global.ArthurTruncationWeyl
import Langlands.Global.ArthurTruncationRadicalInvariance
import Langlands.Global.ArthurTruncationRay
import Langlands.Global.AdelicSplitOverlapHeight
import Langlands.Global.AdelicPrincipalQuotientProduct
import Langlands.Global.AdelicSplitCentreUnitaryCharacter

/-! # Bruhat support and orbit height bounds on relative Siegel sets -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj Classical Pointwise

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Global
  Langlands.Global.AdelicGroupPoints Langlands.Global.ArthurParabolicSpaces
  Langlands.Global.ArthurTruncation Langlands.Global.AdelicSiegelFactors
  Langlands.TraceFormula.TwistedParabolic
open Langlands.Aubert.General.RationalPointFamily Langlands.Group.RelativeWeylIndexing
  Langlands.Automorphic.GroupSchemeFunctions Langlands.BruhatTits.Cartan

section General

universe w

variable {F : Type w} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}

local notation "P₀" => Standard.parabolicScheme i ν ∅
local notation "p₀" => Standard.parabolicHom i ν ∅
local notation "Δ" => simpleRelativeRoots i ν
local notation "Gₐ" => AdelicGroupPoints F G
local notation "Base" => Over.mk (𝟙 (Spec (CommRingCat.of F)))

set_option backward.isDefEq.respectTransparency false

section Torus

omit [NumberField F] [IsAffineHom G.X.hom] [Mono i.hom.hom.left] in
/-- Evaluation after pushing a real cocharacter forward along a torus automorphism. -/
private theorem eval_cocharacterMapReal (e : T ≅ T) (χ : characterLattice T) (v : V T) :
    eval T χ (cocharacterMapReal e.hom v) = eval T (characterLattice.congr e.symm χ) v := by
  have h := pair_congr e (1 ⊗ₜ[ℤ] characterLattice.congr e.symm χ) v
  rw [eval_eq_pair, eval_eq_pair, ← h]
  congr 2
  rw [characterRealCongr_tmul]
  congr 1
  exact (Iso.inv_hom_id_assoc e χ).symm

omit [IsAffineHom G.X.hom] [Mono i.hom.hom.left] in
/-- Logarithms of torus points transported along a torus automorphism. -/
private theorem torusLog_map_torus (e : T ≅ T) (a : AdelicGroupPoints F T.toGrp)
    (χ : characterLattice T) :
    torusLog (map F T.toGrp T.toGrp (CommGroupScheme.groupHom e.hom) a) χ =
      torusLog a (characterLattice.congr e.symm χ) := by
  change characterLog F T.toGrp (map F T.toGrp T.toGrp (CommGroupScheme.groupHom e.hom) a) χ = _
  rw [characterLog_map]
  rfl

omit [IsAffineHom G.X.hom] [Mono i.hom.hom.left] in
/-- Logarithms of ambient characters on torus points. -/
private theorem characterLog_map_torus (a : AdelicGroupPoints F T.toGrp)
    (χ : rationalCharacters G) :
    characterLog F G (map F T.toGrp G i a) χ = torusLog a (torusCharacterRestrict i χ) := by
  rw [characterLog_map]
  rfl

end Torus

section Helpers

omit [Mono i.hom.hom.left] in
private theorem compactNormOneCover_minimal [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν) :
    HasCompactNormOneRationalCover (F := F) P₀ := by
  let M := Standard.leviScheme i ν ∅
  have hMc := Standard.isClosedSubgroup_leviHom i ν ∅
  have : IsAffineHom M.X.hom := hMc.isAffineHom
  have : LocallyOfFiniteType M.X.hom := by
    have : IsClosedImmersion (Standard.leviHom i ν ∅).hom.hom.left := hMc
    rw [← Over.w (Standard.leviHom i ν ∅).hom.hom]
    infer_instance
  have hmax : IsMaximalSplitTorus (torusToStandardLevi F G T i ν) :=
    hi.isMaximalSplitTorus_standardLeviTorusFactor i ν ∅
      (Standard.isRepresentedBy_leviHom i ν ∅) hMc
  have hcent : IsCentral (torusToStandardLevi F G T i ν) := by
    apply isCentral_of_range_le_torusCentralizer (Standard.isRepresentedBy_leviHom i ν ∅).1
    rw [torusToStandardLevi_comp, (Standard.isRepresentedBy_leviHom i ν ∅).2,
      standardLevi_empty_eq_torusCentralizer_of_generic i ν hG hi hν]
  have hlevi := Standard.isRationalLeviSubgroup_empty i ν hG hi hν
  exact hasCompactNormOneRationalCover_of_rationalLevi hlevi
    (centralSplitCompactQuotient F M hlevi.isConnectedReductive T _ hmax hcent)

omit [NumberField F] [IsAffineHom G.X.hom] [Mono i.hom.hom.left] in
private theorem realParameterPairing_dualMap {P Q : GroupScheme (Spec (CommRingCat.of F))}
    (f : P ⟶ Q) (m : RealCharacterParameter F Q) (H : RealCharacterDual F P) :
    realParameterPairing F Q m (realCharacterDualMap F P Q f H) =
      realParameterPairing F P (rationalCharacterRestrictReal f m) H := by
  induction m using TensorProduct.inductionOn with
  | tmul t χ =>
    rw [rationalCharacterRestrictReal_tmul, realParameterPairing_tmul, realParameterPairing_tmul]
    rfl
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

omit [Mono i.hom.hom.left] in
private theorem eval_height_torus (hi : IsMaximalSplitTorus i) {K : Subgroup Gₐ}
    (hK : IsIwasawaCompact p₀ K) (hρ : Function.Bijective (restrictToTorus F i ν ∅))
    (χ : characterLattice T) (a : AdelicGroupPoints F T.toGrp) :
    eval T χ (height hi hK hρ (map F T.toGrp G i a)) = torusLog a χ := by
  have hp : map F P₀ G p₀ (map F T.toGrp P₀ (torusToParabolic F i ν ∅) a) =
      map F T.toGrp G i a := by
    rw [← map_comp_apply_of_hom, torusToParabolic_comp]
  obtain ⟨m, hm⟩ := hρ.surjective ((1 : ℝ) ⊗ₜ[ℤ] χ)
  rw [← hp, height, hK.height_map, characterLog_map, eval_eq_pair, ← hm, pair_toA0,
    realParameterPairing_dualMap]
  change realParameterPairing F T.toGrp (restrictToTorus F i ν ∅ m) (characterLog F T.toGrp a) = _
  rw [hm, realParameterPairing_tmul, one_mul]
  rfl

omit [Mono i.hom.hom.left] in
private theorem siegel_factorization (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) {K : Subgroup Gₐ}
    (hK : IsIwasawaCompact p₀ K) (hρ : Function.Bijective (restrictToTorus F i ν ∅))
    (C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅))
    (hC : C.compactSubgroup = K) {S : Finset (characterLattice T)} {T₁ : V T}
    {x : Gₐ} (hx : x ∈ siegelSet hi hK hρ C S T₁) :
    ∃ (q : normOneSubgroup F P₀) (a : AdelicGroupPoints F T.toGrp), ∃ k ∈ K,
      map F P₀ G p₀ q * map F T.toGrp G i a * k = x ∧
      (∀ χ : characterLattice T, eval T χ (height hi hK hρ x) = torusLog a χ) := by
  obtain ⟨n, _, m, _, a, -, k, hk, rfl⟩ := (mem_siegelSet_iff hi hK hρ C S T₁ x).mp hx
  rw [hC] at hk
  let qN := map F _ P₀ (Standard.unipotentToParabolic i ν ∅) n
  let qM := map F _ P₀ (Standard.leviToParabolic i ν ∅) (m : AdelicGroupPoints F _)
  have hU := RepresentationGrowth.isUnipotent_standardUnipotentScheme F G T i ν hG hi hν ∅
    (Set.empty_subset _)
  have hq : characterLog F P₀ (qN * qM) = 0 := by
    simp only [qN, qM, characterLog_mul, characterLog_map,
      characterLog_eq_zero_of_isUnipotent hU, (characterLog_eq_zero_iff F _ _).mpr m.2,
      map_zero, add_zero]
  have hNm : map F P₀ G p₀ qN = map F _ G (Standard.unipotentHom i ν ∅) n := by
    dsimp only [qN]
    rw [← map_comp_apply_of_hom, Standard.unipotentToParabolic_comp]
  have hMm : map F P₀ G p₀ qM = map F _ G (Standard.leviHom i ν ∅) m := by
    dsimp only [qM]
    rw [← map_comp_apply_of_hom, Standard.leviToParabolic_comp]
  have ha' : positiveTorusMap F i a = map F T.toGrp G i a.val := by
    change map F T.toGrp G (CommGroupScheme.groupHom (𝟙 T) ≫ i) a.val = _
    rw [show CommGroupScheme.groupHom (𝟙 T) = 𝟙 T.toGrp from rfl, Category.id_comp]
  let q : normOneSubgroup F P₀ := ⟨qN * qM, (characterLog_eq_zero_iff F _ _).mp hq⟩
  have hx : map F P₀ G p₀ q * map F T.toGrp G i a.val * k =
      map F _ G (Standard.unipotentHom i ν ∅) n *
        map F _ G (Standard.leviHom i ν ∅) m * positiveTorusMap F i a * k := by
    change map F P₀ G p₀ (qN * qM) * _ * _ = _
    rw [map_mul, hNm, hMm, ha']
  have hheight : height hi hK hρ (map F P₀ G p₀ q * map F T.toGrp G i a.val * k) =
      height hi hK hρ (map F T.toGrp G i a.val) := by
    simp only [height, hK.height_mul_right _ hk, hK.height_map_mul,
      show characterLog F P₀ q = 0 from hq, zero_add]
  refine ⟨q, a.val, k, hk, hx, ?_⟩
  intro χ
  rw [← hx, hheight, eval_height_torus hi hK hρ]

omit [IsAffineHom G.X.hom] [Mono i.hom.hom.left] in
private theorem torusLog_inv (a : AdelicGroupPoints F T.toGrp) (χ : characterLattice T) :
    torusLog a⁻¹ χ = -torusLog a χ := by
  have h := DFunLike.congr_fun (characterLog_mul F T.toGrp a a⁻¹) χ
  rw [mul_inv_cancel, characterLog_one] at h
  change (0 : ℝ) = characterLog F T.toGrp a χ + characterLog F T.toGrp a⁻¹ χ at h
  change characterLog F T.toGrp a⁻¹ χ = -characterLog F T.toGrp a χ
  linarith only [h]

omit [NumberField F] [Mono i.hom.hom.left] in
private theorem mem_standardParabolicPoints_of_complements (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    {I J : Finset (characterLattice T)} (hI : (I : Set (characterLattice T)) ⊆ Δ)
    (hJI : J ⊆ I) {g : Base ⟶ G.X} (hg : g ∈ standardParabolicPoints i ν I)
    (h : ∀ α ∈ I, α ∉ J → g ∈ standardParabolicPoints i ν (Δ \ {α})) :
    g ∈ standardParabolicPoints i ν J := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases hIJ : I ⊆ J
    · rwa [Finset.Subset.antisymm hJI hIJ]
    obtain ⟨α, hα, hαJ⟩ := Finset.not_subset.mp hIJ
    have herase : ((I.erase α : Finset (characterLattice T)) : Set (characterLattice T)) =
        (I : Set (characterLattice T)) ∩ (Δ \ {α}) := by
      ext β
      simp only [Finset.mem_coe, Finset.mem_erase, Set.mem_inter_iff, Set.mem_sdiff,
        Set.mem_singleton_iff]
      exact ⟨fun hβ => ⟨hβ.2, hI hβ.2, hβ.1⟩, fun hβ => ⟨hβ.2.2, hβ.1⟩⟩
    have hge : g ∈ standardParabolicPoints i ν (I.erase α) := by
      change g ∈ (standardParabolic i ν _).carrier Base
      rw [herase, standardParabolic_inter i ν hG hi hν _ _ hI Set.sdiff_subset]
      exact ⟨hg, h α hα hαJ⟩
    exact ih _ (Finset.erase_ssubset hα) (fun _ hβ => hI (Finset.mem_of_mem_erase hβ))
      (fun β hβ => Finset.mem_erase.mpr ⟨fun he => hαJ (he ▸ hβ), hJI hβ⟩) hge
      (fun β hβ => h β (Finset.mem_of_mem_erase hβ))

omit [NumberField F] [Mono i.hom.hom.left] in
private theorem mem_rootClosure_of_pairing_zero {J : Set (characterLattice T)}
    {ζ : cocharacterLattice T} (hζ : IsStandardCocharacter i ν J ζ)
    {χ : characterLattice T} (hχ : χ ∈ AddSubmonoid.closure Δ)
    (hzero : latticePairing T χ ζ = 0) : χ ∈ AddSubmonoid.closure J := by
  suffices h : 0 ≤ latticePairing T χ ζ ∧
      (latticePairing T χ ζ = 0 → χ ∈ AddSubmonoid.closure J) from h.2 hzero
  clear hzero
  induction hχ using AddSubmonoid.closure_induction with
  | mem β hβ =>
    by_cases hb : β ∈ J
    · exact ⟨(hζ.2.1 β hb).ge, fun _ => AddSubmonoid.subset_closure hb⟩
    · have hp := hζ.2.2 β hβ hb
      exact ⟨hp.le, fun he => (hp.ne' he).elim⟩
  | zero => simp
  | add beta gamma _ _ hb hg =>
    simp only [map_add, LinearMap.add_apply]
    exact ⟨add_nonneg hb.1 hg.1, fun h => add_mem (hb.2 (by omega)) (hg.2 (by omega))⟩

omit [NumberField F] [IsAffineHom G.X.hom] [Mono i.hom.hom.left] in
private theorem eval_nonneg_of_mem_rootClosure {J : Set (characterLattice T)} {v : V T}
    (h : ∀ β ∈ J, 0 ≤ eval T β v) {χ : characterLattice T}
    (hχ : χ ∈ AddSubmonoid.closure J) : 0 ≤ eval T χ v := by
  change 0 ≤ evalAt T v χ
  induction hχ using AddSubmonoid.closure_induction with
  | mem β hβ => exact h β hβ
  | zero => simp only [map_zero, le_refl]
  | add beta gamma _ _ hb hg =>
    rw [map_add]
    exact add_nonneg hb hg

omit [NumberField F] [Mono i.hom.hom.left] in
/-- A lower bound for nonnegative combinations of simple roots of `J` once these
roots are bounded below by `-r`. -/
private theorem eval_lower_of_mem_closure {J : Set (characterLattice T)} (hJ : J ⊆ Δ)
    {r : ℝ} {H : V T} (hr : ∀ α ∈ J, -r ≤ eval T α H) {χ : characterLattice T}
    (hχ : χ ∈ AddSubmonoid.closure J) :
    -(max r 0 * eval T χ ((1 : ℝ) ⊗ₜ[ℤ] ν)) ≤ eval T χ H := by
  have h := eval_nonneg_of_mem_rootClosure (v := H + max r 0 • ((1 : ℝ) ⊗ₜ[ℤ] ν)) (J := J)
    (fun β hβ => by
      have hpos := cocharacter_simple_pos (i := i) (ν := ν) (hJ hβ)
      rw [eval_tmul, one_mul] at hpos
      have h1 : (1 : ℝ) ≤ eval T β ((1 : ℝ) ⊗ₜ[ℤ] ν) := by
        rw [eval_tmul, one_mul]
        have : (0 : ℤ) < latticePairing T β ν := by exact_mod_cast hpos
        exact_mod_cast this
      have h2 : max r 0 ≤ max r 0 * eval T β ((1 : ℝ) ⊗ₜ[ℤ] ν) :=
        le_mul_of_one_le_right (le_max_right r 0) h1
      rw [map_add, map_smul, smul_eq_mul]
      linarith [hr β hβ, le_max_left r 0]) hχ
  rw [map_add, map_smul, smul_eq_mul] at h
  linarith

omit [NumberField F] [IsAffineHom G.X.hom] in
private theorem comap_inv_eq {s : G ≅ G} {U V : SubgroupFunctor G}
    (h : U = V.comap s.hom) : U.comap s.inv = V := by
  rw [h, ← SubgroupFunctor.comap_comp, s.inv_hom_id, SubgroupFunctor.comap_id]

omit [NumberField F] [Mono i.hom.hom.left] in
/-- An automorphism preserving the minimal parabolic restricts to it. -/
private theorem exists_parabolic_restriction {θ : G ≅ G} (hθ : FixesPair i ν θ) :
    ∃ e : P₀ ⟶ P₀, e ≫ p₀ = p₀ ≫ θ.hom := by
  have hp := Standard.isRepresentedBy_parabolicHom i ν ∅
  have hp' : (standardParabolic i ν ∅).IsRepresentedBy (p₀ ≫ θ.hom) := by
    have h := hp.comp_iso θ
    rwa [comap_inv_eq hθ.1] at h
  exact ⟨(hp'.isoOfIsRepresentedBy hp).hom, hp'.isoOfIsRepresentedBy_hom_comp hp⟩

omit [NumberField F] in
/-- Fundamental weights are permuted by the torus automorphism of a based action. -/
private theorem weight_perm_all (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i) {θ : G ≅ G}
    (b : BasedAction i ν θ) (a : Δ) (x : V T) :
    ArthurRelative.weight hG hi ν D Δ (b.perm a).val (cocharacterMapReal b.torus.hom x) =
      ArthurRelative.weight hG hi ν D Δ a.val x := by
  have htop := (ArthurRelative.isCompl_corootSubspace_aSpace hG hi hν D
    (Set.Subset.rfl : Δ ⊆ Δ)).sup_eq_top
  have hx : x ∈ ArthurRelative.corootSubspace D Δ ⊔ ArthurRelative.aSpace T Δ :=
    htop.symm ▸ Submodule.mem_top
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add, map_add, map_add,
    ArthurRelative.weight_eq_zero_of_mem_rootAnnihilator hG hi ν D Δ _
      (ProjectionProof.map_aSpace b (ProjectionProof.image_simple b) z hz),
    ArthurRelative.weight_eq_zero_of_mem_rootAnnihilator hG hi ν D Δ _ hz,
    ProjectionProof.weight_perm hG hi hν D b a hy]

omit [NumberField F] in
/-- The line character of a maximal parabolic: a positive multiple of the fundamental
weight plus an ambient character, with the dominant displacement properties. -/
private theorem exists_line_weight [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    (D : RelativeRootReflectionData i) (β : SimpleRoot i ν) :
    ∃ (d : ℕ) (j : Fin (d + 1)) (ρ : MatrixRepresentation G (Fin (d + 1)))
      (_ : (ρ.restrict p₀).PreservesCoordinateLine j)
      (hT : (ρ.restrict i).PreservesCoordinateLine j)
      (c : ℝ) (ζ : ℝ ⊗[ℤ] rationalCharacters G), 0 < c ∧
      (1 : ℝ) ⊗ₜ[ℤ] ρ.torusCoordinateLineCharacter i j hT =
        c • Idempotence.fundamentalWeight hG hi hν D β + rationalCharacterRestrictReal i ζ ∧
      ∀ w : relativeWeylGroup i,
        ρ.torusCoordinateLineCharacter i j hT -
            schemeWeylCharacterAction i w (ρ.torusCoordinateLineCharacter i j hT) ∈
          AddSubmonoid.closure Δ ∧
        (w ∉ standardRelativeWeylGroup i ν (Δ \ {β.1}) →
          ρ.torusCoordinateLineCharacter i j hT -
            schemeWeylCharacterAction i w (ρ.torusCoordinateLineCharacter i j hT) - β.1 ∈
          AddSubmonoid.closure Δ) := by
  classical
  obtain ⟨hWfin, hSfin, M, cs, hcs⟩ := relativeWeylCoxeter F G hG T i hi ν hν
  let : Fintype (SimpleRoot i ν) := Fintype.ofFinite _
  obtain ⟨d, j, ρ, hP, hT, hfix, hpos⟩ :=
    exists_maximalParabolic_dominant_line hG i hi ν hν β.val β.2
  let ψ := ρ.torusCoordinateLineCharacter i j hT
  let w (a : SimpleRoot i ν) : relativeWeylGroup i :=
    QuotientGroup.mk (D.representative (simpleToRelativeRoot i ν a))
  let f (a : SimpleRoot i ν) : characterLattice T →+ ℤ :=
    ((latticePairing T).flip (D.coroot (simpleToRelativeRoot i ν a))).toAddMonoidHom
  have hw {J : Set (characterLattice T)} (hJ : J ⊆ simpleRelativeRoots i ν) (a : SimpleRoot i ν)
      (ha : a.val ∈ J) : w a ∈ standardRelativeWeylGroup i ν J := by
    rw [← standardRelativeWeylGeneration F G hG T i hi ν hν J hJ]
    exact Subgroup.subset_closure ⟨a.val, ha,
      D.isRelativeReflection_representative hi.isSplitSubtorus.1
        (ArthurRelative.finite_relativeRoots hG hi) (simpleToRelativeRoot i ν a)⟩
  have hrefl (a : SimpleRoot i ν) (x : characterLattice T) :
      schemeWeylCharacterAction i (w a) x = x - f a x • a.val := by
    rw [show w a = QuotientGroup.mk (D.representative (simpleToRelativeRoot i ν a)) from rfl,
      schemeWeylCharacterAction_mk, D.action]
    rfl
  have hf (a : SimpleRoot i ν) : f a a.val = 2 := D.pair_self (simpleToRelativeRoot i ν a)
  have hc : 0 < f β ψ := hpos (f β) (hf β) (w β)
    (hw (Set.singleton_subset_iff.mpr β.2) β (Set.mem_singleton _)) (hrefl β)
  have hz (a : SimpleRoot i ν) (ha : a ≠ β) : f a ψ = 0 := by
    have ha' : a.val ∈ simpleRelativeRoots i ν \ {β.val} :=
      ⟨a.2, fun he => ha (Subtype.ext he)⟩
    have h := hfix (w a) (hw Set.sdiff_subset a ha')
    rw [hrefl] at h
    change ψ - f a ψ • a.val = ψ at h
    have hh := congrArg (f a) h
    rw [map_sub, map_zsmul, hf, smul_eq_mul] at hh
    omega
  let c : ℝ := f β ψ
  let ξ : Vstar T := (1 : ℝ) ⊗ₜ[ℤ] ψ
  let weight := Idempotence.fundamentalWeight hG hi hν D β
  have hweight := Idempotence.isRealFundamentalWeight hG hi hν D β
  have hAnn : ξ - c • weight ∈ corootAnnihilator i D (simpleRelativeRoots i ν) := by
    rw [mem_corootAnnihilator]
    intro a ha
    let b : SimpleRoot i ν := ⟨a.val, ha⟩
    have hb : simpleToRelativeRoot i ν b = a := Subtype.ext rfl
    rw [← hb]
    change pair T (ξ - c • weight) (D.realCoroot (simpleToRelativeRoot i ν b)) = 0
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      show pair T ξ (D.realCoroot (simpleToRelativeRoot i ν b)) = (f b ψ : ℝ) by
        rw [RelativeRootReflectionData.pair_tmul_realCoroot, one_mul]; rfl]
    rcases eq_or_ne b β with rfl | hne
    · rw [hweight.2.1, mul_one, sub_self]
    · rw [hz b hne, Int.cast_zero, hweight.2.2 b hne, mul_zero, sub_zero]
  rw [(standardLeviRealDecomposition F G hG T i hi ν hν D).1] at hAnn
  obtain ⟨ζ, hζ⟩ := hAnn
  obtain ⟨eta, heta⟩ := (standardCocharacter F G hG T i hi ν hν _
    (Set.sdiff_subset : Δ \ {β.1} ⊆ Δ)).1
  obtain ⟨f', hf2, hfact⟩ := hcs.1 β
  have hfpos : 0 < f' ψ :=
    hpos f' hf2 (cs.simple β) (hcs.simple_mem_standardRelativeWeylGroup β) hfact
  have hfix' (a : SimpleRoot i ν) (ha : a ≠ β) :
      schemeWeylCharacterAction i (cs.simple a) ψ = ψ := by
    apply hfix
    rw [DominantDisplacement.standardRelativeWeylGroup_complement_eq hcs β]
    exact simple_mem_standardSubgroup cs (DominantDisplacement.mem_complementLabels.mpr ha)
  have hβψ : ψ - schemeWeylCharacterAction i (cs.simple β) ψ = (f' ψ).toNat • β.1 := by
    rw [hfact, sub_sub_cancel, ← natCast_zsmul, Int.toNat_of_nonneg hfpos.le]
  have hdisp := DominantDisplacement.displacement_mem_closure hcs β heta
    ψ hfix' (f' ψ).toNat (by omega) hβψ
  refine ⟨d, j, ρ, hP, hT, c, ζ, ?_, ?_, hdisp⟩
  · dsimp only [c]
    exact_mod_cast hc
  · rw [hζ]
    change ξ = c • weight + (ξ - c • weight)
    abel

omit [Mono i.hom.hom.left] [IsAffineHom G.X.hom] in
/-- Restricted ambient characters vanish on torus logarithms whose ambient
logarithm vanishes. -/
private theorem pair_restrict_eq_zero (ζ : ℝ ⊗[ℤ] rationalCharacters G)
    {a : AdelicGroupPoints F T.toGrp} {v : V T} (hv : ∀ χ, eval T χ v = torusLog a χ)
    (ha : characterLog F G (map F T.toGrp G i a) = 0) :
    pair T (rationalCharacterRestrictReal i ζ) v = 0 := by
  induction ζ using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, add_zero]
  | tmul t χ =>
    rw [rationalCharacterRestrictReal_tmul]
    change pair T (t ⊗ₜ[ℤ] torusCharacterRestrict i χ) v = 0
    rw [show (t ⊗ₜ[ℤ] torusCharacterRestrict i χ : Vstar T) =
        t • ((1 : ℝ) ⊗ₜ[ℤ] torusCharacterRestrict i χ) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
    rw [map_smul, LinearMap.smul_apply, ← eval_eq_pair, hv, ← characterLog_map_torus, ha]
    exact smul_eq_zero_of_right t rfl

end Helpers

section Orbit

variable [LocallyOfFiniteType G.X.hom]

set_option maxHeartbeats 4000000 in
/-- For one simple root `β`, the line estimate attached to the Bruhat cell of an
active summand bounds the shift of the fundamental weight of `β` under the twist,
and the height of `β` itself when the summand leaves the maximal parabolic of `β`. -/
private theorem exists_weight_bound (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i) {θ : G ≅ G}
    (hθ : FixesPair i ν θ) (b : BasedAction i ν θ)
    {Z : Subgroup Gₐ} (E : Z ≃ₜ* Multiplicative (RealCharacterDual F G))
    (hE : ∀ a : Z, E a = characterLogHom F G a.val)
    {K : Subgroup Gₐ} (hK : IsIwasawaCompact p₀ K)
    (hρ : Function.Bijective (restrictToTorus F i ν ∅))
    (C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅))
    (hC : C.compactSubgroup = K) {Ω : Set Gₐ} (hΩ : IsCompact Ω) (r : ℝ)
    (β : SimpleRoot i ν) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ J : Set (characterLattice T), J ⊆ Δ →
      ∀ y ∈ siegelSet hi hK hρ C ∅ 0, y ∈ normOneSubgroup F G →
      (∀ α ∈ J, -r ≤ eval T α (height hi hK hρ y)) →
      ∀ g ∈ standardParabolicPoints i ν J, ∀ n : Gₐ,
      (∃ v : normOneSubgroup F P₀, map F P₀ G p₀ v = n) →
      (∃ v : normOneSubgroup F P₀, map F P₀ G p₀ v = adelicPointsIso F θ n) →
      ∀ z ∈ Z,
        z * (y⁻¹ * rational F G (basePointEquiv g) * adelicPointsIso F θ (n * y)) ∈ Ω →
        ArthurRelative.weight hG hi ν D Δ β.1
            (cocharacterMapReal b.torus.hom (height hi hK hρ y)) ≤
          ArthurRelative.weight hG hi ν D Δ β.1 (height hi hK hρ y) + C₁ ∧
        (β.1 ∈ J → g ∉ standardParabolicPoints i ν (Δ \ {β.1}) →
          eval T β.1 (height hi hK hρ y) ≤ C₁ + C₂ *
            (ArthurRelative.weight hG hi ν D Δ β.1 (height hi hK hρ y) -
              ArthurRelative.weight hG hi ν D Δ β.1
                (cocharacterMapReal b.torus.hom (height hi hK hρ y)))) := by
  classical
  obtain ⟨hWfin, -, -, -, -⟩ := relativeWeylCoxeter F G hG T i hi ν hν
  let : Finite (relativeWeylGroup i) := hWfin
  have hcover := compactNormOneCover_minimal hG hi hν
  obtain ⟨dd, j, ρ, hP, hT, c, ζ, hc, hψ, hdisp⟩ := exists_line_weight hG hi hν D β
  set ψ := ρ.torusCoordinateLineCharacter i j hT with hψdef
  let Dw (w : relativeWeylGroup i) : characterLattice T := ψ - schemeWeylCharacterAction i w ψ
  let Z₀ : Set Gₐ := Subtype.val '' (E.symm '' (characterLogHom F G '' Ω))
  have hZ₀ : IsCompact Z₀ :=
    ((hΩ.image (characterLogHom F G).continuous).image E.symm.continuous).image
      continuous_subtype_val
  let C₀ : Set Gₐ := (Z₀⁻¹ * Ω * (adelicPointsIso F θ '' (K : Set Gₐ))) ∪ (K : Set Gₐ)
  have hC₀ : IsCompact C₀ :=
    ((hZ₀.inv.mul hΩ).mul (hK.isCompact.image (adelicPointsIso F θ).continuous)).union
      hK.isCompact
  obtain ⟨B, hB, hbound⟩ :=
    exists_bruhat_height_bound_of_compactCover i ν hcover ρ j hP hT hC₀
  obtain ⟨M, hM⟩ := (Set.finite_range fun w : relativeWeylGroup i =>
    eval T (Dw w) ((1 : ℝ) ⊗ₜ[ℤ] ν)).bddAbove
  obtain ⟨M', hM'⟩ := (Set.finite_range fun w : relativeWeylGroup i =>
    eval T (Dw w - β.1) ((1 : ℝ) ⊗ₜ[ℤ] ν)).bddAbove
  obtain ⟨e, he⟩ := exists_parabolic_restriction hθ
  refine ⟨max ((Real.log B + max r 0 * M) / c) (Real.log B + max r 0 * M'), c, hc.le, ?_⟩
  intro J hJ y hy hy1 hr g hg n hn hnθ z hz hΩz
  obtain ⟨q, a, k, hk, hy₀, hylog⟩ := siegel_factorization hG hi hν hK hρ C hC hy
  -- The Bruhat cell of the rational point.
  obtain ⟨n', hn', b₁, hb₁, b₂, hb₂, hγ⟩ := (rationalBruhat F G hG T i hi ν hν).1 g
  rw [← standardParabolic_empty_eq_dynamic_of_generic i ν hG hi hν] at hb₁ hb₂
  let n₀ : normalizerPoints i := ⟨n', hn'⟩
  let w : relativeWeylGroup i := QuotientGroup.mk n₀
  have hpar (R : Set (characterLattice T)) (hR : R ⊆ Δ) :
      g ∈ standardParabolicPoints i ν R ↔ n' ∈ standardParabolicPoints i ν R := by
    have hle := ((standardParabolicOrder F G hG T i hi ν hν).1 ∅ R
      (Set.empty_subset _) hR).1.mp (Set.empty_subset _)
    rw [hγ, (standardParabolicPoints i ν R).mul_mem_cancel_right (hle _ hb₂),
      (standardParabolicPoints i ν R).mul_mem_cancel_left (hle _ hb₁)]
  have hwJ : w ∈ standardRelativeWeylGroup i ν J :=
    hi.isSplitSubtorus.mk_mem_standardRelativeWeylGroup ν J (n := n₀) ((hpar J hJ).mp hg)
  obtain ⟨eta, heta⟩ := (standardCocharacter F G hG T i hi ν hν J hJ).1
  have hpair (v : relativeWeylGroup i) (hv : v ∈ standardRelativeWeylGroup i ν J) :
      latticePairing T (Dw v) eta = 0 := by
    obtain ⟨r', hr', rfl⟩ := (mem_standardRelativeWeylGroup_iff i ν).mp hv
    simp only [Dw, schemeWeylCharacterAction_mk, map_sub, LinearMap.sub_apply,
      latticePairing_weylAction_of_mem_dynamicCentralizer i r'
        ((mem_standardLevi i ν).mp hr' eta heta), sub_self]
  have hD₁ : Dw w ∈ AddSubmonoid.closure J :=
    mem_rootClosure_of_pairing_zero heta (hdisp w).1 (hpair w hwJ)
  have hlow₁ : -(max r 0 * M) ≤ eval T (Dw w) (height hi hK hρ y) := by
    have h := eval_lower_of_mem_closure (ν := ν) hJ hr hD₁
    have hMw := mul_le_mul_of_nonneg_left (hM ⟨w, rfl⟩) (le_max_right r 0)
    linarith
  -- The adelic points in the active summand.
  obtain ⟨v, rfl⟩ := hn
  obtain ⟨v', hv'⟩ := hnθ
  have hΘ (x : Gₐ) : adelicPointsIso F θ x = map F G G θ.hom x := rfl
  let τa := map F T.toGrp T.toGrp (CommGroupScheme.groupHom b.torus.hom) a
  have hτ : map F T.toGrp G i τa = adelicPointsIso F θ (map F T.toGrp G i a) := by
    rw [hΘ, ← map_comp_apply_of_hom, ← map_comp_apply_of_hom, b.square]
  have hθp (x : AdelicGroupPoints F P₀) :
      adelicPointsIso F θ (map F P₀ G p₀ x) = map F P₀ G p₀ (map F P₀ P₀ e x) := by
    rw [hΘ, ← map_comp_apply_of_hom, ← map_comp_apply_of_hom, he]
  have heq_norm : map F P₀ P₀ e q ∈ normOneSubgroup F P₀ := by
    apply (characterLog_eq_zero_iff F _ _).mp
    rw [characterLog_map, (characterLog_eq_zero_iff F _ _).mpr q.2, map_zero]
  let Q : normOneSubgroup F P₀ := v' * ⟨map F P₀ P₀ e q, heq_norm⟩
  have hΘny : adelicPointsIso F θ (map F P₀ G p₀ v * y) =
      map F P₀ G p₀ Q * map F T.toGrp G i τa * adelicPointsIso F θ k := by
    rw [← hy₀, map_mul, map_mul, map_mul, ← hv', hθp, ← hτ,
      show ((Q : AdelicGroupPoints F P₀)) = v' * map F P₀ P₀ e q from rfl, map_mul]
    simp only [mul_assoc]
  have hlogX : characterLog F G (y⁻¹ * rational F G (basePointEquiv g) *
      adelicPointsIso F θ (map F P₀ G p₀ v * y)) = 0 := by
    rw [characterLog_mul, characterLog_mul, characterLog_rational, hΘ, characterLog_map,
      characterLog_mul, characterLog_map, (characterLog_eq_zero_iff F _ _).mpr v.2,
      (characterLog_eq_zero_iff F _ _).mpr hy1,
      (characterLog_eq_zero_iff F _ _).mpr (inv_mem hy1)]
    simp only [map_zero, add_zero]
  have hzZ : z ∈ Z₀ := by
    refine ⟨⟨z, hz⟩, ⟨characterLogHom F G (z * (y⁻¹ * rational F G (basePointEquiv g) *
      adelicPointsIso F θ (map F P₀ G p₀ v * y))), ⟨_, hΩz, rfl⟩, ?_⟩, rfl⟩
    have h1 : characterLogHom F G (y⁻¹ * rational F G (basePointEquiv g) *
        adelicPointsIso F θ (map F P₀ G p₀ v * y)) = 1 := by
      change Multiplicative.ofAdd (characterLog F G _) = 1
      rw [hlogX]
      rfl
    rw [map_mul, h1, mul_one, ← hE ⟨z, hz⟩]
    exact E.symm_apply_apply _
  have hxC : z⁻¹ * (z * (y⁻¹ * rational F G (basePointEquiv g) *
      adelicPointsIso F θ (map F P₀ G p₀ v * y))) * adelicPointsIso F θ k⁻¹ ∈ C₀ :=
    Or.inl (Set.mul_mem_mul (Set.mul_mem_mul (Set.inv_mem_inv.mpr hzZ) hΩz)
      ⟨k⁻¹, K.inv_mem hk, rfl⟩)
  have hx'C : k⁻¹ ∈ C₀ := Or.inr (K.inv_mem hk)
  have heq : z⁻¹ * (z * (y⁻¹ * rational F G (basePointEquiv g) *
        adelicPointsIso F θ (map F P₀ G p₀ v * y))) * adelicPointsIso F θ k⁻¹ *
        map F T.toGrp G i τa⁻¹ * map F P₀ G p₀ (Q⁻¹ : normOneSubgroup F P₀) =
      k⁻¹ * map F T.toGrp G i a⁻¹ * map F P₀ G p₀ (q⁻¹ : normOneSubgroup F P₀) *
        rational F G (basePointEquiv (b₁ * (n₀ : Base ⟶ G.X) * b₂)) := by
    have hd : rational F G (basePointEquiv (b₁ * (n₀ : Base ⟶ G.X) * b₂)) =
        rational F G (basePointEquiv g) := by rw [hγ]
    rw [hd, hΘny]
    simp only [map_inv, Subgroup.coe_inv]
    rw [show k⁻¹ * (map F T.toGrp G i a)⁻¹ * (map F P₀ G p₀ q)⁻¹ = y⁻¹ by
      rw [← hy₀]; group]
    group
  have hn₁ := hbound _ hxC _ hx'C τa⁻¹ a⁻¹ Q⁻¹ q⁻¹ n₀ b₁ b₂ hb₁ hb₂ heq
  have hlog {u t : ℝ} (hu : 0 < u) (ht : 0 < t) (h : u ≤ B * t) :
      Real.log u ≤ Real.log B + Real.log t := by
    rw [← Real.log_mul hB.ne' ht.ne']
    exact Real.log_le_log hu h
  have h₁ : torusLog a⁻¹ (weylAction i n₀ ψ) ≤ Real.log B + torusLog τa⁻¹ ψ :=
    hlog (normCharacter_coe_pos _ _) (normCharacter_coe_pos _ _) hn₁
  rw [torusLog_inv, torusLog_inv] at h₁
  have hτlog (χ : characterLattice T) :
      eval T χ (cocharacterMapReal b.torus.hom (height hi hK hρ y)) = torusLog τa χ := by
    rw [eval_cocharacterMapReal, hylog, torusLog_map_torus]
  have hstar : -eval T (schemeWeylCharacterAction i w ψ) (height hi hK hρ y) ≤
      Real.log B - eval T ψ (cocharacterMapReal b.torus.hom (height hi hK hρ y)) := by
    rw [hτlog, hylog]
    change -torusLog a (weylAction i n₀ ψ) ≤ _
    linarith
  -- Splitting the line character into its weight and ambient parts.
  have hsplit (x : V T) (hx0 : pair T (rationalCharacterRestrictReal i ζ) x = 0) :
      eval T ψ x = c * ArthurRelative.weight hG hi ν D Δ β.1 x := by
    rw [eval_eq_pair, hψ, map_add, LinearMap.add_apply, hx0, add_zero, map_smul,
      LinearMap.smul_apply, Idempotence.pair_fundamentalWeight, smul_eq_mul]
  have hia : characterLog F G (map F T.toGrp G i a) = 0 := by
    have h := congrArg (characterLog F G) hy₀
    rw [characterLog_mul, characterLog_mul, characterLog_map,
      (characterLog_eq_zero_iff F _ _).mpr q.2, map_zero, zero_add,
      characterLog_eq_zero_on_compactSubgroup F G K hK.isCompact hk, add_zero,
      (characterLog_eq_zero_iff F _ _).mpr hy1] at h
    exact h
  have hiτa : characterLog F G (map F T.toGrp G i τa) = 0 := by
    rw [hτ, hΘ, characterLog_map, hia, map_zero]
  have hψH := hsplit _ (pair_restrict_eq_zero ζ hylog hia)
  have hψφ := hsplit _ (pair_restrict_eq_zero ζ hτlog hiτa)
  have hDw : eval T (Dw w) (height hi hK hρ y) = eval T ψ (height hi hK hρ y) -
      eval T (schemeWeylCharacterAction i w ψ) (height hi hK hρ y) := eval_sub_left _ _ _ _
  have hmain : c * ArthurRelative.weight hG hi ν D Δ β.1
        (cocharacterMapReal b.torus.hom (height hi hK hρ y)) ≤
      Real.log B + c * ArthurRelative.weight hG hi ν D Δ β.1 (height hi hK hρ y) -
        eval T (Dw w) (height hi hK hρ y) := by
    rw [← hψH, ← hψφ, hDw]
    linarith
  constructor
  · have h3 : c * (ArthurRelative.weight hG hi ν D Δ β.1
          (cocharacterMapReal b.torus.hom (height hi hK hρ y)) -
        ArthurRelative.weight hG hi ν D Δ β.1 (height hi hK hρ y)) ≤
        Real.log B + max r 0 * M := by
      rw [mul_sub]
      linarith
    have h4 : ArthurRelative.weight hG hi ν D Δ β.1
          (cocharacterMapReal b.torus.hom (height hi hK hρ y)) -
        ArthurRelative.weight hG hi ν D Δ β.1 (height hi hK hρ y) ≤
        (Real.log B + max r 0 * M) / c := by
      rw [le_div_iff₀ hc, mul_comm]
      exact h3
    linarith [le_max_left ((Real.log B + max r 0 * M) / c) (Real.log B + max r 0 * M')]
  · intro hβJ hgβ
    have hwβ : w ∉ standardRelativeWeylGroup i ν (Δ \ {β.1}) := by
      intro h
      have hnJ := (hi.isSplitSubtorus.mem_standardParabolicPoints_iff ν (Δ \ {β.1}) n₀).2.mpr h
      exact hgβ ((hpar _ Set.sdiff_subset).mpr
        ((hi.isSplitSubtorus.mem_standardParabolicPoints_iff ν _ n₀).1.mpr hnJ))
    have hD₂ : Dw w - β.1 ∈ AddSubmonoid.closure J := by
      apply mem_rootClosure_of_pairing_zero heta ((hdisp w).2 hwβ)
      rw [map_sub, LinearMap.sub_apply, hpair w hwJ, heta.2.1 _ hβJ, sub_self]
    have hlow₂ : -(max r 0 * M') ≤ eval T (Dw w - β.1) (height hi hK hρ y) := by
      have h := eval_lower_of_mem_closure (ν := ν) hJ hr hD₂
      have hMw := mul_le_mul_of_nonneg_left (hM' ⟨w, rfl⟩) (le_max_right r 0)
      linarith
    rw [eval_sub_left] at hlow₂
    have h5 : eval T β.1 (height hi hK hρ y) ≤ Real.log B + max r 0 * M' +
        c * (ArthurRelative.weight hG hi ν D Δ β.1 (height hi hK hρ y) -
          ArthurRelative.weight hG hi ν D Δ β.1
            (cocharacterMapReal b.torus.hom (height hi hK hρ y))) := by
      rw [mul_sub]
      linarith
    linarith [le_max_right ((Real.log B + max r 0 * M) / c) (Real.log B + max r 0 * M')]

end Orbit

/-- Bruhat support in rational coordinates. The logarithm identifies `Z` with the
real character dual. The auxiliary insertion and its twist must lift to norm-one
points of the minimal parabolic. -/
theorem siegelSupport_rational [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    {θ : G ≅ G} (hθ : FixesPair i ν θ) (b : BasedAction i ν θ)
    {Z : Subgroup Gₐ} (E : Z ≃ₜ* Multiplicative (RealCharacterDual F G))
    (hE : ∀ a : Z, E a = characterLogHom F G a.val)
    {K : Subgroup Gₐ} (hK : IsIwasawaCompact p₀ K)
    (hρ : Function.Bijective (restrictToTorus F i ν ∅))
    (C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅))
    (hC : C.compactSubgroup = K) {Ω : Set Gₐ} (hΩ : IsCompact Ω) (r : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ J ⊆ Δ,
      ∀ y ∈ siegelSet hi hK hρ C ∅ 0, y ∈ normOneSubgroup F G →
      let H := height hi hK hρ y
      (∀ α ∈ J, -r ≤ eval T α H) →
      ∀ g ∈ standardParabolicPoints i ν J, ∀ n : Gₐ,
      (∃ v : normOneSubgroup F P₀, map F P₀ G p₀ v = n) →
      (∃ v : normOneSubgroup F P₀, map F P₀ G p₀ v = adelicPointsIso F θ n) →
      ∀ z ∈ Z, z * (y⁻¹ * rational F G (basePointEquiv g) * adelicPointsIso F θ (n * y)) ∈ Ω →
      (∀ a : Δ, |eval T a.val H - eval T (b.perm a).val H| ≤ c) ∧
      ∀ R ⊆ J, (∀ α ∈ J \ R, c < eval T α H) → g ∈ standardParabolicPoints i ν R := by
  obtain ⟨D, -⟩ := relativeRootReflectionExistence F G hG T i hi
  have hΔfin : (simpleRelativeRoots i ν).Finite :=
    (ArthurRelative.finite_relativeRoots hG hi).subset
      (simpleRelativeRoots_subset_relativeRoots i ν)
  let : Fintype (SimpleRoot i ν) := hΔfin.fintype
  have hex (β : SimpleRoot i ν) := exists_weight_bound hG hi hν D hθ b E hE hK hρ C hC hΩ r β
  choose C₁ C₂ hC₂ hbd using hex
  obtain ⟨A₁, hA₁⟩ := (Set.finite_range C₁).bddAbove
  obtain ⟨A₂, hA₂⟩ := (Set.finite_range C₂).bddAbove
  let G₀ : ℝ := ((Fintype.card (SimpleRoot i ν) : ℝ) + 1) * max A₁ 0
  have hG₀ : 0 ≤ G₀ := mul_nonneg (by positivity) (le_max_right A₁ 0)
  obtain ⟨R₀, hR₀⟩ := (Set.finite_range fun a : SimpleRoot i ν =>
    ∑ x : SimpleRoot i ν,
      |pair T ((1 : ℝ) ⊗ₜ[ℤ] a.1) (D.realCoroot (simpleToRelativeRoot i ν x))|).bddAbove
  refine ⟨max 1 (max (max R₀ 0 * G₀) (A₁ + max A₂ 0 * G₀)),
    lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro J hJ y hy hy1 H hr g hg n hn hnθ z hz hΩz
  have hb' (β : SimpleRoot i ν) := hbd β J hJ y hy hy1 hr g hg n hn hnθ z hz hΩz
  let gv (β : SimpleRoot i ν) : ℝ :=
    ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) β.1
        (cocharacterMapReal b.torus.hom H) -
      ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) β.1 H
  have hgv_le (β : SimpleRoot i ν) : gv β ≤ max A₁ 0 := by
    have h1 := (hb' β).1
    have h2 : C₁ β ≤ A₁ := hA₁ ⟨β, rfl⟩
    have h3 := le_max_left A₁ 0
    simp only [gv]
    linarith
  have hsum : ∑ β, gv β = 0 := by
    simp only [gv, Finset.sum_sub_distrib, sub_eq_zero]
    rw [← Equiv.sum_comp b.perm (fun β : SimpleRoot i ν =>
      ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) β.1
        (cocharacterMapReal b.torus.hom H))]
    exact Finset.sum_congr rfl fun β _ => weight_perm_all hG hi hν D b β H
  have hgv_ge (β : SimpleRoot i ν) : -G₀ ≤ gv β := by
    have h := Finset.add_sum_erase Finset.univ gv (Finset.mem_univ β)
    rw [hsum] at h
    have h2 : ∑ x ∈ Finset.univ.erase β, gv x ≤ ∑ _x ∈ Finset.univ.erase β, max A₁ 0 :=
      Finset.sum_le_sum fun x _ => hgv_le x
    have h3 : ∑ _x ∈ Finset.univ.erase β, max A₁ 0 ≤ G₀ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (le_max_right A₁ 0)
      have : ((Finset.univ.erase β).card : ℝ) ≤ Fintype.card (SimpleRoot i ν) := by
        exact_mod_cast Finset.card_le_univ _
      linarith
    linarith
  have hgv_abs (β : SimpleRoot i ν) : |gv β| ≤ G₀ := by
    refine abs_le.mpr ⟨hgv_ge β, (hgv_le β).trans ?_⟩
    have : (1 : ℝ) ≤ (Fintype.card (SimpleRoot i ν) : ℝ) + 1 := by
      have := (Nat.cast_nonneg (Fintype.card (SimpleRoot i ν)) : (0 : ℝ) ≤ _)
      linarith
    exact le_mul_of_one_le_left (le_max_right A₁ 0) this
  refine ⟨fun a => ?_, fun R hRJ hR => ?_⟩
  · have h1 : eval T (b.perm a).val (cocharacterMapReal b.torus.hom H) = eval T a.val H := by
      rw [BasedAction.perm_val, eval_eq_pair, eval_eq_pair]
      exact pair_congr b.torus ((1 : ℝ) ⊗ₜ[ℤ] a.val) H
    have hξ : (1 : ℝ) ⊗ₜ[ℤ] (b.perm a).val ∈ relativeRootSpanReal i :=
      Submodule.subset_span ⟨_, simpleRelativeRoots_subset_relativeRoots i ν (b.perm a).2, rfl⟩
    have h2 := Idempotence.pair_rootSpan_eq_sum_fullWeights hG hi hν D hξ
      (cocharacterMapReal b.torus.hom H - H)
    rw [← h1, ← map_sub, eval_eq_pair, h2]
    calc |∑ x : SimpleRoot i ν, pair T ((1 : ℝ) ⊗ₜ[ℤ] (b.perm a).val)
            (D.realCoroot (simpleToRelativeRoot i ν x)) *
          ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) x.1
            (cocharacterMapReal b.torus.hom H - H)|
        ≤ ∑ x : SimpleRoot i ν, |pair T ((1 : ℝ) ⊗ₜ[ℤ] (b.perm a).val)
            (D.realCoroot (simpleToRelativeRoot i ν x))| * G₀ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
          rw [abs_mul, map_sub]
          exact mul_le_mul_of_nonneg_left (hgv_abs x) (abs_nonneg _)
      _ = (∑ x : SimpleRoot i ν, |pair T ((1 : ℝ) ⊗ₜ[ℤ] (b.perm a).val)
            (D.realCoroot (simpleToRelativeRoot i ν x))|) * G₀ := (Finset.sum_mul _ _ _).symm
      _ ≤ max R₀ 0 * G₀ :=
          mul_le_mul_of_nonneg_right ((hR₀ ⟨b.perm a, rfl⟩).trans (le_max_left _ _)) hG₀
      _ ≤ max 1 (max (max R₀ 0 * G₀) (A₁ + max A₂ 0 * G₀)) :=
          (le_max_left _ _).trans (le_max_right _ _)
  · have hJfin : J.Finite := hΔfin.subset hJ
    have hRfin : R.Finite := hJfin.subset hRJ
    have key := mem_standardParabolicPoints_of_complements hG hi hν
      (I := hJfin.toFinset) (J := hRfin.toFinset)
      (by rw [Set.Finite.coe_toFinset]; exact hJ)
      (Set.Finite.toFinset_subset_toFinset.mpr hRJ)
      (by rw [Set.Finite.coe_toFinset]; exact hg) (fun α hα hαR => ?_)
    · rwa [Set.Finite.coe_toFinset] at key
    rw [Set.Finite.mem_toFinset] at hα hαR
    by_contra hnot
    let β : SimpleRoot i ν := ⟨α, hJ hα⟩
    have hle := (hb' β).2 hα hnot
    have hc := hR α ⟨hα, hαR⟩
    have hA : C₁ β ≤ A₁ := hA₁ ⟨β, rfl⟩
    have hB : C₂ β ≤ max A₂ 0 := (hA₂ ⟨β, rfl⟩).trans (le_max_left _ _)
    have hgβ : ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) β.1 H -
        ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) β.1
          (cocharacterMapReal b.torus.hom H) ≤ G₀ := by
      have := hgv_ge β
      simp only [gv] at this
      linarith
    have hprod : C₂ β * (ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) β.1 H -
        ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) β.1
          (cocharacterMapReal b.torus.hom H)) ≤ max A₂ 0 * G₀ :=
      (mul_le_mul_of_nonneg_left hgβ (hC₂ β)).trans
        (mul_le_mul_of_nonneg_right hB hG₀)
    have hcmax : A₁ + max A₂ 0 * G₀ ≤ max 1 (max (max R₀ 0 * G₀) (A₁ + max A₂ 0 * G₀)) :=
      (le_max_right _ _).trans (le_max_right _ _)
    change eval T β.1 H ≤ _ at hle
    linarith

end General

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}

local notation "P₀" => Standard.parabolicScheme i ν ∅
local notation "p₀" => Standard.parabolicHom i ν ∅
local notation "Δ" => simpleRelativeRoots i ν
local notation "Gₐ" => AdelicGroupPoints F G
local notation "Base" => Over.mk (𝟙 (Spec (CommRingCat.of F)))

omit [Mono i.hom.hom.left] in
/-- Membership in a rational parabolic image through rational base points. -/
private theorem mem_parabolic_iff_point (S : Set (characterLattice T)) (x : Gₐ) :
    x ∈ parabolic i ν S ↔
      ∃ g ∈ standardParabolicPoints i ν S, rational F G (basePointEquiv g) = x := by
  let p := Standard.parabolicHom i ν S
  have hrange : SubgroupFunctor.range p = standardParabolic i ν S :=
    (Standard.isRepresentedBy_parabolicHom i ν S).2
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
    let c := basePointEquiv.symm q
    refine ⟨c ≫ p.hom.hom, ?_, ?_⟩
    · change _ ∈ (standardParabolic i ν S).carrier Base
      rw [← hrange]
      exact ⟨c, rfl⟩
    · rw [rational_basePointEquiv_comp, rationalNormOne_val, MulEquiv.apply_symm_apply]
      rfl
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨c, rfl⟩ : g ∈ (SubgroupFunctor.range p).carrier Base := by
      rw [hrange]
      exact hg
    refine ⟨rational F _ (basePointEquiv c), ⟨_, rfl⟩, ?_⟩
    have h := rational_basePointEquiv_comp p c
    rw [rationalNormOne_val] at h
    exact h.symm

omit [Mono i.hom.hom.left] in
/-- Points of a standard unipotent radical are images of norm-one points of the
minimal parabolic. -/
private theorem exists_normOne_of_mem_unipotent (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    {J : Set (characterLattice T)} (hJ : J ⊆ Δ) {x : Gₐ} (hx : x ∈ unipotent i ν J) :
    ∃ v : normOneSubgroup F P₀, map F P₀ G p₀ v = x := by
  have hle := Idempotence.unipotentRange_le hG hi hν (Set.empty_subset J) hJ
  have hx' : x ∈ unipotent i ν ∅ := hle _ hx
  obtain ⟨u, hu⟩ := hx'
  let u' : AdelicGroupPoints F (Standard.unipotentScheme i ν ∅) := u
  change map F _ G (Standard.unipotentHom i ν ∅) u' = x at hu
  have hU := RepresentationGrowth.isUnipotent_standardUnipotentScheme F G T i ν hG hi hν ∅
    (Set.empty_subset _)
  let qN := map F _ P₀ (Standard.unipotentToParabolic i ν ∅) u'
  refine ⟨⟨qN, (characterLog_eq_zero_iff F _ _).mp ?_⟩, ?_⟩
  · simp only [qN, characterLog_map, characterLog_eq_zero_of_isUnipotent hU, map_zero]
  · change map F P₀ G p₀ qN = x
    rw [← map_comp_apply_of_hom, Standard.unipotentToParabolic_comp]
    exact hu

/-- Arthur's support estimate on a relative Siegel set, with the canonical
positive centre and the standard unipotent radical. -/
theorem siegelSupport : SiegelSupportStatement := by
  intro F _ _ G _ _ hG T i _ hi ν hν θ hθ b hb K hK hρ C hC Ω hΩ r
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨c, hc, h⟩ := siegelSupport_rational hG hi hν hθ b
    (RestrictionSplitCentre.positiveCentreLogEquiv F G hG)
    (RestrictionSplitCentre.positiveCentreLogEquiv_apply F G hG) hK hρ C hC hΩ r
  refine ⟨c, hc, ?_⟩
  intro I J y hy hy1 H hr d hd n hn z hz hΩz
  obtain ⟨g, hg, rfl⟩ := (mem_parabolic_iff_point J d).mp hd
  have hJ : J ⊆ simpleRelativeRoots i ν := roots_subset b.perm I
  have hUJ : standardUnipotent i ν J = (standardUnipotent i ν J).comap θ.hom := by
    have hU := (hb J hJ).2.2
    rwa [show b.image J = J from image_roots b I] at hU
  obtain ⟨hcyc, hpar⟩ := h J hJ y hy hy1 hr g hg n
    (exists_normOne_of_mem_unipotent hG hi hν hJ hn)
    (exists_normOne_of_mem_unipotent hG hi hν hJ
      ((adelicPointsIso_mem_unipotent i ν J θ hUJ _).mpr hn)) z hz hΩz
  exact ⟨hcyc, fun R hR ht => (mem_parabolic_iff_point R _).mpr ⟨g, hpar R hR ht, rfl⟩⟩

end Langlands.TraceFormula.GeometricKernel.Adelic
