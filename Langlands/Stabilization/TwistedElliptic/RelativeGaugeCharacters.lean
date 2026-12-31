import Langlands.Stabilization.TwistedElliptic.GaugeQuotient
import Langlands.GroupScheme.Torus.AdditiveInvariant
import Langlands.Geometry.Building.Kottwitz.CocenterCharacters
import Langlands.GroupScheme.CentralSurjection.DerivedMap
import Langlands.GroupScheme.SimplyConnected.UniversalPropertyProof
import Langlands.GroupScheme.ZExtensionExistenceProof
import Langlands.GroupScheme.Derived.CocenterQuotientProof
import Langlands.GroupScheme.Derived.FieldBaseChangeAssembly
import Langlands.GroupScheme.Absolute.AlgebraicClosureBaseChange
import Langlands.GroupScheme.Torus.BaseChange

/-! # Derived covers and geometric characters of a z-extension -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme Geometry.Building.Kottwitz

namespace RelativeGauge

variable {F : Type u} [Field F] {A : GroupScheme (Spec (CommRingCat.of F))}

/-- The simply connected derived group upstairs covers the derived group downstairs. -/
theorem coversDerived (z : ZExtension A) {C : GroupScheme (Spec (CommRingCat.of F))}
    {c : C ⟶ z.H} (hc : IsDerivedSubgroup c) (hC : IsSimplyConnected C) :
    CoversDerived C A := by
  have hA := z.isZExtension.target_reductive
  have : IsAffineHom A.X.hom := hA.isAffineHom
  have : Smooth A.X.hom := hA.smooth
  have : Surjective z.p.hom.hom.left := z.isZExtension.quotient.2.1
  have hp : IsCentral (kernelι z.p) := by
    rw [isCentral_iff_range_le_center, z.isZExtension.quotient.2.2.2]
    exact (isCentral_iff_range_le_center z.i).mp z.isZExtension.central
  obtain ⟨D, d, _, _, hd⟩ := derivedSubgroupRepresentability F A
  have hD := derivedSubgroupSemisimple F A D d hA hd
  have hg := hc.isCentralIsogeny_map hd z.p z.isZExtension.source_reductive hA hp
  exact ⟨D, d, hc.map hd z.p, hd, hD, hC, hg,
    simplyConnectedCentralCoverUniversalProperty F C D _ hC hD hg⟩

/-- The kernel in the central torus embeds into the finite central intersection. -/
theorem finiteKernel (z : ZExtension A) (t : Cocenter F z.H) :
    IsFinite (kernel (z.i ≫ t.quotient)).X.hom := by
  let g := z.i ≫ t.quotient
  have hH := z.isZExtension.source_reductive
  have : IsAffineHom z.H.X.hom := hH.isAffineHom
  have : Smooth z.H.X.hom := hH.smooth
  have : IsAffineHom t.torus.X.hom := t.isTorus.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsClosedImmersion z.i.hom.hom.left := z.isZExtension.closed
  have : IsClosedImmersion (kernelι g).hom.hom.left := by unfold g; infer_instance
  have hd : IsDerivedSubgroup (kernelι t.quotient) :=
    ⟨by change IsClosedImmersion _; infer_instance, t.isQuotient.2.2.2⟩
  let d := kernelι t.quotient
  obtain ⟨B, b, hb, hr, hf⟩ := derivedCentralIntersectionFiniteness F z.H _ d hH hd
  have : IsClosedImmersion b.hom.hom.left := hb
  have hrep : ((center z.H).comap d).IsRepresentedBy b := ⟨Over.mono_of_mono_left _, hr⟩
  have hle : SubgroupFunctor.range (kernelι g ≫ z.i) ≤ derivedSubgroup z.H := by
    rw [← t.isQuotient.2.2.2]
    rintro T _ ⟨x, rfl⟩
    change T ⟶ (kernel g).X at x
    apply (mem_range_kernelι_iff _ _).mpr
    change ((x ≫ (kernelι g).hom.hom) ≫ z.i.hom.hom) ≫ t.quotient.hom.hom = 1
    rw [Category.assoc]
    exact (mem_range_kernelι_iff g _).mp ⟨x, rfl⟩
  let a := hd.isRepresentedBy.factorHom _ hle
  have ha : a ≫ d = kernelι g ≫ z.i := hd.isRepresentedBy.factorHom_comp _ hle
  have hle' : SubgroupFunctor.range a ≤ (center z.H).comap d := by
    rintro T _ ⟨x, rfl⟩
    change T ⟶ (kernel g).X at x
    change (x ≫ a.hom.hom) ≫ d.hom.hom ∈ (center z.H).carrier T
    rw [Category.assoc, ← Grp.comp_hom_hom, ha]
    exact z.isZExtension.central.comp (kernelι g) T x
  let f := hrep.factorHom _ hle'
  have hfac : f ≫ b = a := hrep.factorHom_comp _ hle'
  have : IsClosedImmersion (f.hom.hom.left ≫ (b ≫ d).hom.hom.left) := by
    rw [← Over.comp_left, ← Grp.comp_hom_hom, ← Category.assoc, hfac, ha,
      Grp.comp_hom_hom, Over.comp_left]
    infer_instance
  have : IsClosedImmersion (b ≫ d).hom.hom.left := by
    have : IsClosedImmersion d.hom.hom.left := hd.1
    rw [Grp.comp_hom_hom, Over.comp_left]
    infer_instance
  have := IsClosedImmersion.of_comp_isClosedImmersion f.hom.hom.left (b ≫ d).hom.hom.left
  change IsFinite (kernel g).X.hom
  rw [← Over.w f.hom.hom]
  infer_instance

/-- A character descends precisely when trivial on the given full kernel. -/
theorem characterExact {K B : GroupScheme (Spec (CommRingCat.of F))} (i : K ⟶ B) (p : B ⟶ A)
    (hB : IsConnectedReductive B) (hA : IsConnectedReductive A)
    (hp : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) p) :
    Function.Injective (characterRestrict p) ∧
    ∀ χ, (∃ ψ, characterRestrict p ψ = χ) ↔ characterRestrict i χ = 0 := by
  have : IsAffineHom B.X.hom := hB.isAffineHom
  have : IsAffineHom A.X.hom := hA.isAffineHom
  have : IsAffineHom (p.hom.hom.left ≫ A.X.hom) := by rw [Over.w p.hom.hom]; infer_instance
  have : IsAffineHom p.hom.hom.left := IsAffineHom.of_comp _ A.X.hom
  have : Flat p.hom.hom.left := hp.1
  have : Surjective p.hom.hom.left := hp.2.1
  constructor
  · intro χ ψ h
    apply Additive.toMul.injective
    apply Grp.hom_ext
    apply Over.OverMorphism.ext
    apply (cancel_epi p.hom.hom.left).mp
    exact congrArg (fun a => a.toMul.hom.hom.left) h
  intro χ
  constructor
  · rintro ⟨ψ, rfl⟩
    have hip : i ≫ p = 0 := by
      apply Grp.hom_ext
      change i.hom.hom ≫ p.hom.hom = 1
      apply (mem_range_kernelι_iff p _).mp
      rw [hp.2.2.2]
      exact SubgroupFunctor.mem_range.mpr ⟨𝟙 _, Category.id_comp _⟩
    apply Additive.toMul.injective
    change i ≫ p ≫ ψ.toMul = 0
    rw [← Category.assoc, hip, CategoryTheory.Limits.zero_comp]
  · intro h
    have hk : kernelι p ≫ χ.toMul = 0 := by
      have hi : i ≫ χ.toMul = 0 := congrArg Additive.toMul h
      apply Grp.hom_ext
      change (kernelι p).hom.hom ≫ χ.toMul.hom.hom = 1
      have hx : (kernelι p).hom.hom ∈ (SubgroupFunctor.range i).carrier (kernel p).X := by
        rw [← hp.2.2.2]
        exact SubgroupFunctor.mem_range.mpr ⟨𝟙 _, Category.id_comp _⟩
      obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp hx
      rw [← hy, Category.assoc, ← Grp.comp_hom_hom, hi]
      exact MonObj.comp_one _
    exact ⟨Additive.ofMul (FpqcHomDescent.hom p χ.toMul hk),
      congrArg Additive.ofMul (FpqcHomDescent.fac p χ.toMul hk)⟩

/-- Geometric pullback along the cocenter is an isomorphism. -/
theorem cocenterBijective (hA : IsConnectedReductive A) (t : Cocenter F A) :
    Function.Bijective (characterRestrict
      ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map t.quotient)) := by
  let b := algebraBaseMap F (AlgebraicClosure F)
  have : IsAffineHom A.X.hom := hA.isAffineHom
  have hq := t.isQuotient.baseChange b
  rw [derivedSubgroup_baseChange_eq_of_field] at hq
  let c : Cocenter (AlgebraicClosure F) (overClosure A) :=
    ⟨(CommGroupScheme.baseChange b).obj t.torus, (GroupScheme.baseChange b).map t.quotient,
      t.isTorus.baseChange (K := AlgebraicClosure F), hq⟩
  exact (c.characterEquiv hA.baseChange_toAlgebraicClosure).bijective

/-- A cocenter provides a torus with the required Galois module. -/
theorem cocenterCharacters (hA : IsConnectedReductive A) (t : Cocenter F A) :
    SameCharacters t.torus.toGrp A := by
  refine ⟨AddEquiv.ofBijective _ (cocenterBijective hA t), fun σ χ => ?_⟩
  exact rationalCharacters.characterRestrict_galoisRepresentation F (AlgebraicClosure F)
    t.quotient σ χ

/-- Isomorphisms of geometric character modules compose. -/
theorem sameCharactersTrans {B C : GroupScheme (Spec (CommRingCat.of F))}
    (h : SameCharacters A B) (h' : SameCharacters B C) : SameCharacters A C := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  exact ⟨f.trans g, fun σ χ => (congrArg g (hf σ χ)).trans (hg σ (f χ))⟩

/-- The difference between the cocenter and the kernel torus is computed by
any torus carrying the geometric characters of the target. -/
theorem torusDifference [CharZero F] {V : Type u} [AddCommGroup V] [Module ℚ V]
    (h : TorusAdditiveInvariantStatement.{u}) (w : CommGroupScheme (Spec (CommRingCat.of F)) → V)
    (hw : ∀ {K B H : CommGroupScheme (Spec (CommRingCat.of F))}
      (i : K.toGrp ⟶ B.toGrp) (p : B.toGrp ⟶ H.toGrp),
      IsTorus K.toGrp → IsTorus B.toGrp → IsTorus H.toGrp → IsClosedSubgroup i →
      RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) p → w B = w K + w H)
    (z : ZExtension A) (t : Cocenter F z.H) (U : CommGroupScheme (Spec (CommRingCat.of F)))
    (hU : IsTorus U.toGrp) (hu : SameCharacters U.toGrp A) : w t.torus = w z.Z + w U := by
  let b := algebraBaseMap F (AlgebraicClosure F)
  let L := GroupScheme.baseChange b
  have hq := z.isZExtension.quotient.baseChange b
  rw [SubgroupFunctor.range_baseChange] at hq
  have hH := z.isZExtension.source_reductive
  obtain ⟨hinj, hex⟩ := characterExact (L.map z.i) (L.map z.p)
    hH.baseChange_toAlgebraicClosure z.isZExtension.target_reductive.baseChange_toAlgebraicClosure hq
  let c := AddEquiv.ofBijective _ (cocenterBijective hH t)
  obtain ⟨u, hu⟩ := hu
  let f := (characterRestrict (L.map z.p)).comp u.toAddMonoidHom
  let e := c.symm.toAddMonoidHom.comp f
  have hfac (χ) : characterRestrict (L.map t.quotient) (e χ) = characterRestrict (L.map z.p) (u χ) :=
    c.apply_symm_apply (f χ)
  refine h w hw (z.i ≫ t.quotient) z.isZExtension.induced.isTorus t.isTorus hU
    (finiteKernel z t) e (c.symm.injective.comp (hinj.comp u.injective)) ?_ ?_
  · change e.range = (characterRestrict (L.map (z.i ≫ t.quotient))).ker
    rw [Functor.map_comp, characterRestrict_comp]
    ext χ
    change (∃ ψ, e ψ = χ) ↔
      characterRestrict (L.map z.i) (characterRestrict (L.map t.quotient) χ) = 0
    rw [← hex]
    constructor
    · rintro ⟨ψ, rfl⟩
      exact ⟨u ψ, (hfac ψ).symm⟩
    · rintro ⟨ψ, hψ⟩
      obtain ⟨φ, rfl⟩ := u.surjective ψ
      exact ⟨φ, c.injective ((hfac φ).trans hψ)⟩
  · intro σ χ
    apply (cocenterBijective hH t).1
    rw [rationalCharacters.characterRestrict_galoisRepresentation]
    exact (hfac _).trans ((congrArg (characterRestrict (L.map z.p)) (hu σ χ)).trans
      ((rationalCharacters.characterRestrict_galoisRepresentation F (AlgebraicClosure F)
        z.p σ (u χ)).trans (congrArg
          (rationalCharacters.galoisRepresentation F (AlgebraicClosure F) z.H σ) (hfac χ).symm)))

end RelativeGauge
end Langlands.Stabilization.TwistedElliptic.TraceDensity
