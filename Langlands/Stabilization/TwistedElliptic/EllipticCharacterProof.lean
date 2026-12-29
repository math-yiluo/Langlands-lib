import Langlands.Stabilization.TwistedElliptic.StableSplitComponentProof
import Langlands.Stabilization.TwistedElliptic.EllipticCharacterAlignment
import Langlands.Stabilization.TwistedElliptic.MarkedRangeProof
import Langlands.Stabilization.TwistedElliptic.OrbitalNeutralComparison
import Langlands.Stabilization.TwistedElliptic.NeutralReductiveProof
import Langlands.Stabilization.TwistedElliptic.StableCovolumeProof
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.HomDescent
import Langlands.GroupScheme.Derived.KernelAnnihilation
import Langlands.GroupScheme.Derived.SplitTorusCommutators
import Langlands.GroupScheme.Rational.CharacterLatticeProof
import Langlands.GroupScheme.Rational.CharacterRestrictionFiniteIndex
import Langlands.GroupScheme.Rational.CentralTorusFixedness
import Langlands.GroupScheme.Torus.ExistenceProof
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.GroupScheme.Torus.GaloisInvariantLatticesProof
import Langlands.GroupScheme.SimplyConnected.CoverPreimageCharacterExtension

/-! # The integral character comparison for elliptic twisted centralizers -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
  AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Centralizer Endoscopy.SimultaneousTransfer

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

namespace EllipticCharacters

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  {S : CommGroupScheme (Spec (CommRingCat.of F))}

private theorem finiteIndex_of_comp {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] [Module.Finite ℤ Y] (f : X →+ Y) (g : Y →+ Z)
    (hk : g.ker ≤ AddCommGroup.torsion Y) (hf : (g.comp f).range.FiniteIndex) :
    f.range.FiniteIndex := by
  have : Module.Finite ℤ (Y ⧸ f.range) :=
    Module.Finite.of_surjective (QuotientAddGroup.mk' f.range).toIntLinearMap
      (QuotientAddGroup.mk'_surjective f.range)
  have : Finite (Y ⧸ f.range) := by
    have : AddGroup.FG (Y ⧸ f.range) := Module.Finite.iff_addGroup_fg.mp inferInstance
    apply AddCommGroup.finite_of_fg_isAddTorsion
    intro y
    induction y using QuotientAddGroup.induction_on with
    | H y =>
      let m := (g.comp f).range.index
      obtain ⟨x,hx⟩ := (g.comp f).range.nsmul_index_mem (g y)
      have h : m • y - f x ∈ g.ker := by
        rw [AddMonoidHom.mem_ker, map_sub, map_nsmul, sub_eq_zero]
        exact hx.symm
      obtain ⟨n, hn, he⟩ := ((AddCommGroup.mem_torsion _).mp (hk h)).exists_nsmul_eq_zero
      rw [smul_sub, sub_eq_zero] at he
      apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      refine ⟨n * m, Nat.mul_pos hn (Nat.pos_of_ne_zero hf.index_ne_zero), ?_⟩
      change (n * m) • (y : Y ⧸ f.range) = 0
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, mul_smul, he]
      exact f.range.nsmul_mem ⟨x,rfl⟩ _
  exact AddSubgroup.finiteIndex_of_finite_quotient

/-- Ellipticity places a split component in the ambient centre. -/
theorem finiteIndex [NumberField F] (hG : IsConnectedReductive G) (θ : G ≅ G)
    (p : rationalPoints G) (hp : IsElliptic hG θ p) :
    (characterRestrict (stableι hG θ p)).range.FiniteIndex := by
  obtain ⟨hp,A,a,ha,ht⟩ := hp
  obtain ⟨hfin,hs⟩ := stableSplitComponent hG θ p hp
  have := hG.isAffineHom
  have := hG.smooth
  apply finiteIndex_of_comp _ (characterRestrict a) (hs A a ha).1
  rw [← characterRestrict_comp]
  exact CharacterRestrictionFiniteIndex.finiteIndex_range_characterRestrict _
    ⟨ht.1, (isCentral_iff_range_le_center _).mpr (ht.2.1.trans fun _ _ hx => hx.1)⟩

/-- Restrictions to a maximal torus form a saturated lattice. -/
private theorem saturated [IsAlgClosed F] (hH : IsConnectedReductive H)
    (s : S.toGrp ⟶ H) (hs : IsMaximalTorus s) (ξ : characterLattice S)
    (ρ : rationalCharacters H) {n : ℕ} (hn : n ≠ 0)
    (he : n • ξ = characterRestrict s ρ) :
    ∃ ψ : rationalCharacters H, characterRestrict s ψ = ξ := by
  have := hH.isAffineHom
  refine MarkedCharacters.geometric_extension hH s hs ξ ?_
  intro J _ P hP j
  have : IsClosedImmersion s.hom.hom.left := hs.2.1
  have : IsAffineHom (Gm (Spec (CommRingCat.of F))).X.hom := isSplitTorus_gm.isAffineHom
  have hk : IsClosedSubgroup (kernelι ρ.toMul) := by
    change IsClosedImmersion (kernelι ρ.toMul).hom.hom.left
    infer_instance
  have h := IsRootDatumOf.coroot_mem_cocharactersLandingIn s hP hk
    (SubgroupFunctor.containsCommutators_range_kernelι ρ.toMul) j
  have hz : P.coroot j ≫ (characterRestrict s ρ : characterLattice S) = 0 := by
    apply CommGroupScheme.hom_ext_points
    intro U z
    rw [comp_groupHom_comp, comp_groupHom_zero]
    have hz := (mem_range_kernelι_iff ρ.toMul _).mp (h U z)
    rw [Grp.comp_hom_hom, Category.assoc, Category.assoc] at hz
    rw [Category.assoc]
    exact hz
  apply (nsmul_eq_zero_iff_right hn).mp
  have hm := congrArg (fun x : characterLattice S => latticePairing S x (P.coroot j)) he
  simpa only [map_nsmul, LinearMap.smul_apply, latticePairing_apply, hz, (gmEndEquiv F).map_zero] using hm

local notation "b" => algebraBaseMap F (AlgebraicClosure F)
local notation "B" => GroupScheme.baseChange b

/-- A geometric character whose nonzero multiple extends rationally itself
extends rationally. First descend on the torus, then on the reductive group. -/
private theorem extend [CharZero F] (hH : IsConnectedReductive H)
    (s : S.toGrp ⟶ H) (hs : IsMaximalTorus s)
    (ξ : rationalCharacters ((B).obj S.toGrp))
    (ρ : rationalCharacters H) {n : ℕ} (hn : n ≠ 0)
    (he : n • ξ = rationalCharacters.baseChange b (characterRestrict s ρ)) :
    ∃ ζ : rationalCharacters H,
      rationalCharacters.baseChange b (characterRestrict s ζ) = ξ := by
  have := hH.isAffineHom
  have := hH.smooth
  have hK := connectedReductiveFieldExtensionStatement F (AlgebraicClosure F) H hH
  have ht := (maximalTorusBaseChange F (AlgebraicClosure F) H S s hs.1 hs.2.1).mp hs
  have : IsAffineHom S.X.hom := hs.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  let U := (CommGroupScheme.baseChange b).obj S
  have hfree : Module.Free ℤ (characterLattice U) :=
    (rationalCharacterLattice _ _ ht.1.isConnectedReductive_of_fieldSplitting).1
  have : HasUniqueDiv (characterLattice U) := HasUniqueDiv.of_isTorsionFree ℤ _
  have hfix : ξ ∈ (characterLattice.galoisRepresentation F (AlgebraicClosure F) S).invariants := by
    intro σ
    have he' : n • (ξ : characterLattice U) =
        characterLattice.baseChange b S (characterRestrict s ρ) := he
    let a := characterLattice.galoisRepresentation F (AlgebraicClosure F) S σ
    have hσ := characterLattice.galoisRepresentation_baseChange F (AlgebraicClosure F) S σ
      (characterRestrict s ρ)
    apply nsmul_right_injective hn
    exact (map_nsmul a n (ξ : characterLattice U)).symm.trans
      ((congrArg a he').trans (hσ.trans he'.symm))
  obtain ⟨φ,hφ⟩ := (galoisInvariantLattices F (AlgebraicClosure F) S).1.2 ⟨ξ,hfix⟩
  have hφ' : rationalCharacters.baseChange b φ = ξ := congrArg Subtype.val hφ
  rw [rationalCharacters.baseChange_characterRestrict] at he
  obtain ⟨ψ,hψ⟩ := saturated (S := U) hK ((B).map s) ht ξ (rationalCharacters.baseChange b ρ) hn he
  obtain ⟨ζ,hζ⟩ := MarkedCharacters.descend_extension hH s hs φ ψ (hψ.trans hφ'.symm)
  exact ⟨ζ, by rw [hζ, hφ']⟩

private theorem cancel_closed {E : Scheme.{u}} {L M N : GroupScheme E} {i : M ⟶ N}
    (hi : IsClosedSubgroup i) {f g : L ⟶ M} (h : f ≫ i = g ≫ i) : f = g := by
  apply Grp.hom_ext
  apply hi.mono_overHom.right_cancellation
  exact congrArg (fun a => a.hom.hom) h

private theorem restrict_comp {E : Scheme.{u}} {L M N : GroupScheme E}
    (f : L ⟶ M) (g : M ⟶ N) (χ : rationalCharacters N) :
    characterRestrict f (characterRestrict g χ) = characterRestrict (f ≫ g) χ := by
  rw [characterRestrict_comp, AddMonoidHom.comp_apply]

/-- A conjugate embedding of a maximal torus determines an extension on the
connected group. On central subgroups the conjugacy disappears. -/
private theorem matchCentral [CharZero F] {I : GroupScheme (Spec (CommRingCat.of F))}
    (i : I ⟶ G) (hi : IsClosedSubgroup i) (hfin : (characterRestrict i).range.FiniteIndex)
    (d : H ⟶ G) (hd : IsClosedSubgroup d) (hH : IsConnectedReductive H)
    (s : S.toGrp ⟶ H) (hs : IsMaximalTorus s) (x : rationalPoints ((B).obj G))
    (v : (B).obj S.toGrp ⟶ (B).obj I) (hv : v ≫ (B).map i = (B).map (s ≫ d) ≫ (((B).obj G).innerIso x).hom)
    (χ : rationalCharacters I) :
    ∃ ζ : rationalCharacters H, ∀ (K : GroupScheme (Spec (CommRingCat.of F)))
      (t : K ⟶ H) (u : K ⟶ I), IsCentral (t ≫ d) → t ≫ d = u ≫ i →
      characterRestrict t ζ = characterRestrict u χ := by
  let n := (characterRestrict i).range.index
  obtain ⟨ψ,hψ⟩ := (characterRestrict i).range.nsmul_index_mem χ
  let ξ := characterRestrict v (rationalCharacters.baseChange b χ)
  have hx : n • ξ = rationalCharacters.baseChange b (characterRestrict s (characterRestrict d ψ)) := by
    unfold ξ n
    rw [← map_nsmul, ← map_nsmul, ← hψ, rationalCharacters.baseChange_characterRestrict,
      restrict_comp, hv, restrict_comp, rationalCharacters.baseChange_characterRestrict]
    apply Additive.toMul.injective
    simp only [characterRestrict_apply, Category.assoc, rationalCharacters.comp_innerIso_hom]
  obtain ⟨ζ,hζ⟩ := extend hH s hs ξ (characterRestrict d ψ) hfin.index_ne_zero hx
  refine ⟨ζ, ?_⟩
  intro K t u hc he
  have ht : SubgroupFunctor.range t ≤ SubgroupFunctor.range s := by
    rw [← maximalTorusCentralizer F H hH S s hs]
    exact ((isCentral_iff_range_le_center _).mp
      (IsCentral.of_comp hd.mono_overHom hc)).trans (center_le_torusCentralizer _)
  have hr : (SubgroupFunctor.range s).IsRepresentedBy s := ⟨hs.2.1.mono_overHom,rfl⟩
  let a := hr.liftOfLE t ht
  have ha : a ≫ s = t := hr.liftOfLE_comp t ht
  have hu : (B).map a ≫ v = (B).map u := by
    apply cancel_closed (hi.baseChange b)
    rw [Category.assoc, hv, ← Category.assoc, ← Functor.map_comp, ← Category.assoc, ha,
      (hc.baseChange b).comp_innerIso_hom, he, Functor.map_comp]
  apply rationalCharacters.algebraBaseChange_injective F (AlgebraicClosure F) K
  rw [← ha, ← restrict_comp, rationalCharacters.baseChange_characterRestrict, hζ,
    rationalCharacters.baseChange_characterRestrict]
  unfold ξ
  rw [restrict_comp, hu]

variable [CharZero F] (hG : IsConnectedReductive G) (θ : G ≅ G) (p q r : rationalPoints G)

private abbrev zMap := centralPartι hG θ q ≫ (full hG θ q).hom
private abbrev dMap := identityComponentι (full hG θ q).group ≫ (full hG θ q).hom

omit [CharZero F] in
/-- The central factor in each product represents the same twisted centre. -/
private theorem zRep : (twistedCenter θ).IsRepresentedBy (zMap hG θ q) := by
  have h := isRepresentedBy_subgroupIntersectionHom (full hG θ q).closed (ambientCenter hG).closed
  rw [(full hG θ q).represents.2, (ambientCenter hG).represents.2] at h
  refine ⟨h.1,h.2.trans ?_⟩
  apply le_antisymm
  · intro T x hx
    exact ⟨hx.2, (mem_fixed_iff_of_mem_center θ q hx.2).mpr hx.1⟩
  · intro T x hx
    exact ⟨(mem_fixed_iff_of_mem_center θ q hx.1).mp hx.2,hx.1⟩

private theorem iRep : (SubgroupFunctor.range (stableι hG θ p)).IsRepresentedBy
    (stableι hG θ p) := ⟨(stableCentralizer hG θ p).1.mono_overHom,rfl⟩

private def zLift : centralPart hG θ q ⟶ stable hG θ p :=
  (iRep hG θ p).liftOfLE (zMap hG θ q)
    ((zRep hG θ q).2.le.trans (twistedCenter_le_stable hG θ p))

private theorem zLift_comp : zLift hG θ p q ≫ stableι hG θ p = zMap hG θ q :=
  (iRep hG θ p).liftOfLE_comp _ _

private def dLift : identityComponent (full hG θ q).group ⟶ stable hG θ q :=
  (iRep hG θ q).liftOfLE (dMap hG θ q) (neutral_le_stable hG θ q)

private theorem dLift_comp : dLift hG θ q ≫ stableι hG θ q = dMap hG θ q :=
  (iRep hG θ q).liftOfLE_comp _ _

/-- Agreement on a representative of the twisted centre can be tested along
any pair of maps with the same image there. -/
private theorem agree {χ : rationalCharacters (stable hG θ p)}
    {ψ : rationalCharacters (stable hG θ q)}
    (he : characterRestrict (zLift hG θ p r) χ = characterRestrict (zLift hG θ q r) ψ)
    {K : GroupScheme (Spec (CommRingCat.of F))} (f : K ⟶ stable hG θ p)
    (g : K ⟶ stable hG θ q) (hf : SubgroupFunctor.range (f ≫ stableι hG θ p) ≤ twistedCenter θ)
    (hfg : f ≫ stableι hG θ p = g ≫ stableι hG θ q) : characterRestrict f χ = characterRestrict g ψ := by
  let a := (zRep hG θ r).liftOfLE _ hf
  have ha : a ≫ zMap hG θ r = f ≫ stableι hG θ p := (zRep hG θ r).liftOfLE_comp _ _
  have h₁ : a ≫ zLift hG θ p r = f := by
    apply cancel_closed (stableCentralizer hG θ p).1
    rw [Category.assoc, zLift_comp, ha]
  have h₂ : a ≫ zLift hG θ q r = g := by
    apply cancel_closed (stableCentralizer hG θ q).1
    rw [Category.assoc, zLift_comp, ha, hfg]
  rw [← h₁, ← h₂, ← restrict_comp, ← restrict_comp, he]

local notation "π₀" => AffineHomImage.projection (multiplication hG θ q)
local notation "Z₀" => centralPart hG θ q
local notation "H₀" => identityComponent (SubgroupFunctor.ClosedRepresentative.group (full hG θ q))

private theorem projection_eval {T : Over (Spec (CommRingCat.of F))} (w : T ⟶ (Z₀ ⊗ H₀).X) :
    w ≫ (π₀).hom.hom = (w ≫ fst _ _ ≫ (zLift hG θ q q).hom.hom) *
      (w ≫ snd _ _ ≫ (dLift hG θ q).hom.hom) := by
  apply (iRep hG θ q).1.right_cancellation
  rw [MonObj.mul_comp, Category.assoc, comp_projection_stableι]
  simp only [Category.assoc, ← Grp.comp_hom_hom (zLift hG θ q q) (stableι hG θ q),
    ← Grp.comp_hom_hom (dLift hG θ q) (stableι hG θ q), zLift_comp, dLift_comp]
  rfl

/-- Pullback to the product separates a character into its two restrictions. -/
private theorem restrict_projection (ψ : rationalCharacters (stable hG θ q)) :
    characterRestrict π₀ ψ =
      characterRestrict (fst Z₀ H₀) (characterRestrict (zLift hG θ q q) ψ) +
      characterRestrict (snd Z₀ H₀) (characterRestrict (dLift hG θ q) ψ) := by
  apply CoverPreimage.rationalCharacters_ext_points
  intro T w
  rw [characterRestrict_apply, Grp.comp_hom_hom, ← Category.assoc, projection_eval,
    MonObj.mul_comp, rationalCharacters.comp_add]
  simp only [characterRestrict_apply, Grp.comp_hom_hom, Grp.fst_hom_hom,
    Grp.snd_hom_hom, Category.assoc]

/-- Vanishing on the twisted centre implies torsion by ellipticity. On the
neutral factor torsion is zero, so the product description gives vanishing. -/
private theorem injective [NumberField F] (hq : IsElliptic hG θ q) :
    Function.Injective (characterRestrict (zLift hG θ q r)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro χ hχ
  have he : characterRestrict (zLift hG θ q r) χ =
      characterRestrict (zLift hG θ q r) 0 := by rw [hχ, map_zero]
  obtain ⟨hq,A,a,ha,ht⟩ := hq
  have hz : characterRestrict (zLift hG θ q q) χ = 0 := by
    have hz := agree hG θ q q r he (zLift hG θ q q) (zLift hG θ q q)
      (by rw [zLift_comp, (zRep hG θ q).2]) rfl
    simpa only [map_zero] using hz
  have haχ : χ ∈ (characterRestrict a).ker := by
    rw [AddMonoidHom.mem_ker]
    simpa only [map_zero] using agree hG θ q q r he a a ht.2.1 rfl
  have htor := ((stableSplitComponent hG θ q hq).2 A a ha).1 haχ
  obtain ⟨n, hn, hnχ⟩ := ((AddCommGroup.mem_torsion _).mp htor).exists_nsmul_eq_zero
  have hfree : Module.Free ℤ (rationalCharacters H₀) :=
    (rationalCharacterLattice F H₀ (neutralReductive hG θ q hq)).1
  have : HasUniqueDiv (rationalCharacters H₀) := HasUniqueDiv.of_isTorsionFree ℤ _
  have hd : characterRestrict (dLift hG θ q) χ = 0 := by
    apply (nsmul_eq_zero_iff_right hn.ne').mp
    rw [← map_nsmul, hnχ, map_zero]
  have := projection_epi hG θ q
  apply CoverPreimage.characterRestrict_injective_of_epi π₀
  rw [restrict_projection, hz, hd, map_zero, map_zero, map_zero, add_zero]

/-- On the scheme kernel of the product map the two factors are mutually
inverse in the ambient group. The neutral factor therefore lifts to the
other stable centralizer through the twisted centre. -/
private theorem killKernel (χ : rationalCharacters (stable hG θ p)) (ζ : rationalCharacters H₀)
    (he : ∀ (K : GroupScheme (Spec (CommRingCat.of F))) (t : K ⟶ H₀) (u : K ⟶ stable hG θ p),
      IsCentral (t ≫ dMap hG θ q) → t ≫ dMap hG θ q = u ≫ stableι hG θ p →
      characterRestrict t ζ = characterRestrict u χ) :
    GroupScheme.kernelι π₀ ≫ (characterRestrict (fst Z₀ H₀) (characterRestrict (zLift hG θ p q) χ) +
      characterRestrict (snd Z₀ H₀) ζ).toMul = 0 := by
  let j := GroupScheme.kernelι π₀
  let a := j ≫ fst Z₀ H₀ ≫ zLift hG θ p q
  let t := j ≫ snd Z₀ H₀
  have hj : j.hom.hom ≫ (π₀).hom.hom = 1 :=
    (mem_range_kernelι_iff π₀ j.hom.hom).mp (SubgroupFunctor.mem_range.mpr ⟨𝟙 _, Category.id_comp _⟩)
  have hprod : (a ≫ stableι hG θ p).hom.hom * (t ≫ dMap hG θ q).hom.hom = 1 := by
    have e := comp_projection_stableι hG θ q j.hom.hom
    rw [← Category.assoc, hj, MonObj.one_comp] at e
    unfold a t
    rw [Category.assoc, Category.assoc, zLift_comp]
    simpa only [zMap, dMap, Grp.comp_hom_hom, Grp.fst_hom_hom, Grp.snd_hom_hom,
      Category.assoc] using e.symm
  have ht : SubgroupFunctor.range (t ≫ dMap hG θ q) ≤ twistedCenter θ := by
    have ha : SubgroupFunctor.range (a ≫ stableι hG θ p) ≤ twistedCenter θ := by
      unfold a
      rw [Category.assoc, Category.assoc, zLift_comp]
      exact (SubgroupFunctor.range_comp_le _ _).trans
        ((SubgroupFunctor.range_comp_le _ _).trans (zRep hG θ q).2.le)
    intro T x hx
    obtain ⟨y,rfl⟩ := SubgroupFunctor.mem_range.mp hx
    rw [eq_inv_of_mul_eq_one_right hprod, GrpObj.comp_inv]
    exact ((twistedCenter θ).carrier T).inv_mem (ha T (SubgroupFunctor.mem_range.mpr ⟨y,rfl⟩))
  let u := (iRep hG θ p).liftOfLE _ (ht.trans (twistedCenter_le_stable hG θ p))
  have hu : u ≫ stableι hG θ p = t ≫ dMap hG θ q := (iRep hG θ p).liftOfLE_comp _ _
  have hu' : a.hom.hom * u.hom.hom = 1 := by
    apply (iRep hG θ p).1.right_cancellation
    rw [MonObj.mul_comp, MonObj.one_comp, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, hu]
    exact hprod
  have hζ : t.hom.hom ≫ ζ.toMul.hom.hom = u.hom.hom ≫ χ.toMul.hom.hom := by
    have h := he _ t u ((isCentral_iff_range_le_center _).mpr (ht.trans fun _ _ hx => hx.1)) hu.symm
    exact congrArg (fun c => c.toMul.hom.hom) h
  apply Grp.hom_ext
  change j.hom.hom ≫ _ = 1
  rw [rationalCharacters.comp_add (G := Z₀ ⊗ H₀) j.hom.hom]
  simp only [characterRestrict_apply, Grp.comp_hom_hom, Grp.fst_hom_hom, Grp.snd_hom_hom]
  change (j.hom.hom ≫ fst _ _ ≫ (zLift hG θ p q).hom.hom ≫ χ.toMul.hom.hom) *
    (j.hom.hom ≫ snd _ _ ≫ ζ.toMul.hom.hom) = 1
  rw [← Category.assoc j.hom.hom (snd _ _), ← Category.assoc j.hom.hom (fst _ _),
    ← Category.assoc]
  change (a.hom.hom ≫ χ.toMul.hom.hom) * (t.hom.hom ≫ ζ.toMul.hom.hom) = 1
  rw [hζ, ← MonObj.mul_comp, hu', MonObj.one_comp]

/-- The two characters glue by faithfully flat descent. Evaluation at `(z,1)`
identifies the resulting restriction to the twisted centre. -/
private theorem glue (χ : rationalCharacters (stable hG θ p)) (ζ : rationalCharacters H₀)
    (he : ∀ (K : GroupScheme (Spec (CommRingCat.of F))) (t : K ⟶ H₀) (u : K ⟶ stable hG θ p),
      IsCentral (t ≫ dMap hG θ q) → t ≫ dMap hG θ q = u ≫ stableι hG θ p →
      characterRestrict t ζ = characterRestrict u χ) :
    ∃ ψ : rationalCharacters (stable hG θ q),
      characterRestrict (zLift hG θ q q) ψ = characterRestrict (zLift hG θ p q) χ := by
  obtain ⟨hflat,hsurj⟩ := AffineHomImageHopfAdapter.flat_and_surjective
    (fun _ _ _ _ K hΔ hS =>
      HopfAlgebra.faithfullyFlat_subalgebra_of_comul_mem_span_of_antipode_mem K hΔ hS) π₀
  have : QuasiCompact (π₀).hom.hom.left :=
    inferInstanceAs (QuasiCompact (AffineHomImage.projectionOver (multiplication hG θ q)).left)
  let ξ := characterRestrict (fst Z₀ H₀) (characterRestrict (zLift hG θ p q) χ) +
    characterRestrict (snd Z₀ H₀) ζ
  have hk : GroupScheme.kernelι π₀ ≫ ξ.toMul = 0 := killKernel hG θ p q χ ζ he
  let ψ : rationalCharacters (stable hG θ q) := Additive.ofMul (FpqcHomDescent.hom π₀ ξ.toMul hk)
  have hψ : characterRestrict π₀ ψ = ξ := congrArg Additive.ofMul (FpqcHomDescent.fac π₀ ξ.toMul hk)
  refine ⟨ψ, ?_⟩
  apply CoverPreimage.rationalCharacters_ext_points
  intro T z
  rw [restrict_projection] at hψ
  have hz := congrArg (fun c : rationalCharacters (Z₀ ⊗ H₀) =>
    lift z (1 : T ⟶ (H₀).X) ≫ c.toMul.hom.hom) hψ
  simpa only [ξ, rationalCharacters.comp_add (G := Z₀ ⊗ H₀), characterRestrict_apply, Grp.comp_hom_hom,
    Grp.fst_hom_hom, Grp.snd_hom_hom, lift_fst_assoc, lift_snd_assoc,
    MonObj.one_comp, mul_one] using hz

private theorem range_le [NumberField F] (hp : IsElliptic hG θ p) (hq : IsElliptic hG θ q)
    (ha : ∀ {T : CommGroupScheme (Spec (CommRingCat.of F))} (s : T.toGrp ⟶ H₀),
      IsMaximalTorus s → ∃ (x : rationalPoints ((B).obj G)) (v : (B).obj T.toGrp ⟶ (B).obj (stable hG θ p)),
        v ≫ (B).map (stableι hG θ p) = (B).map (s ≫ dMap hG θ q) ≫ (((B).obj G).innerIso x).hom) :
    (characterRestrict (zLift hG θ p r)).range ≤ (characterRestrict (zLift hG θ q r)).range := by
  rintro _ ⟨χ,rfl⟩
  have hH : IsConnectedReductive H₀ := neutralReductive hG θ q hq.1
  have := hH.isAffineHom
  have := hH.smooth
  obtain ⟨T,s,hs⟩ := maximalTorusExistence F H₀
  obtain ⟨x,v,hv⟩ := ha s hs
  have hd : IsClosedSubgroup (dMap hG θ q) :=
    (IdentityComponent.isClosedSubgroup_identityComponentι _).comp (full hG θ q).closed
  obtain ⟨ζ,hζ⟩ := matchCentral _ (stableCentralizer hG θ p).1 (finiteIndex hG θ p hp)
    _ hd hH s hs x v hv χ
  obtain ⟨ψ,hψ⟩ := glue hG θ p q χ ζ hζ
  exact ⟨ψ, agree hG θ q p q hψ (zLift hG θ q r) (zLift hG θ p r)
    (by rw [zLift_comp, (zRep hG θ r).2]) (by rw [zLift_comp, zLift_comp])⟩

private theorem compare [NumberField F] (hp : IsElliptic hG θ p) (hq : IsElliptic hG θ q)
    (hr : (characterRestrict (zLift hG θ p r)).range = (characterRestrict (zLift hG θ q r)).range) :
    ∃ φ : rationalCharacters (stable hG θ p) ≃+ rationalCharacters (stable hG θ q),
      ∀ χ : rationalCharacters G,
        φ (characterRestrict (stableι hG θ p) χ) = characterRestrict (stableι hG θ q) χ := by
  let ep := AddMonoidHom.ofInjective (injective hG θ p r hp)
  let eq := AddMonoidHom.ofInjective (injective hG θ q r hq)
  refine ⟨ep.trans ((AddEquiv.addSubgroupCongr hr).trans eq.symm), ?_⟩
  intro χ
  apply (injective hG θ q r hq)
  have h := congrArg Subtype.val (eq.apply_symm_apply
    ((AddEquiv.addSubgroupCongr hr) (ep (characterRestrict (stableι hG θ p) χ))))
  refine h.trans ?_
  change characterRestrict (zLift hG θ p r) (characterRestrict (stableι hG θ p) χ) = _
  rw [restrict_comp, restrict_comp, zLift_comp, zLift_comp]

end EllipticCharacters

/-- At elliptic points ambient restriction has finite index, and the integral
character groups are compatible by restriction to the common twisted centre. -/
theorem ellipticCharacter : EllipticCharacterStatement.{u} := by
  intro F _ _ G hG θ
  refine ⟨EllipticCharacters.finiteIndex hG θ, ?_⟩
  intro p q hp hq
  apply EllipticCharacters.compare hG θ p q p hp hq
  apply le_antisymm
  · exact EllipticCharacters.range_le hG θ p q p hp hq
      (fun {_} s hs => EllipticCharacters.align hG θ p q hp.1 hq.1 s hs)
  · exact EllipticCharacters.range_le hG θ q p p hq hp
      (fun {_} s hs => EllipticCharacters.align hG θ q p hq.1 hp.1 s hs)

end Langlands.Stabilization.TwistedElliptic
