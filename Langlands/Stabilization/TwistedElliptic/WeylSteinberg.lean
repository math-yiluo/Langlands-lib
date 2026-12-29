import Langlands.Stabilization.TwistedElliptic.InnerForm
import Langlands.GroupScheme.Rational.QuasiSplitSteinbergQuotient
import Langlands.GroupScheme.Torus.RationalDensity
import Langlands.GroupScheme.Torus.BaseChange
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.ConjugacyTransporter
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.FieldTheory.Galois.Infinite

/-! # A fixed conjugate for a strongly regular geometric point

The two descent arguments follow `Elliptic.SimplyConnectedClassRationalProof`,
with the field in an arbitrary universe and the conjugate in coefficient coordinates.
-/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic.WeylSteinberg

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open GroupScheme
open _root_.CategoryTheory.CartesianMonoidalCategory _root_.CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem exists_rationalPoint_of_fixed {k K : Type u} [Field k] [Field K] [Algebra k K]
    [IsGalois k K] (X : Over (Spec (CommRingCat.of k))) (z : Spec (CommRingCat.of K) ⟶ X.left)
    (hz : z ≫ X.hom = TorusDensity.specBase k K)
    (hfix : ∀ σ : K ≃ₐ[k] K, TorusDensity.specGal σ ≫ z = z) :
    ∃ p : Langlands.AlgebraicGeometry.PointTopology.RationalPoint k X,
      TorusDensity.specBase k K ≫ p.left = z := by
  obtain ⟨pt⟩ : Nonempty (Spec (CommRingCat.of K)) :=
    inferInstanceAs (Nonempty (PrimeSpectrum K))
  obtain ⟨R, f, hf, y0, hy0⟩ := Scheme.exists_Spec_apply_eq (z pt)
  have hsub : Subsingleton (Spec (CommRingCat.of K)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have hrange : Set.range z ⊆ Set.range f := by
    rintro _ ⟨q, rfl⟩
    rw [Subsingleton.elim q pt]
    exact ⟨y0, hy0⟩
  set l := IsOpenImmersion.lift f z hrange with hl_def
  have hl : l ≫ f = z := IsOpenImmersion.lift_fac _ _ _
  set ψ := Spec.preimage l with hψ_def
  have hψl : Spec.map ψ = l := Spec.map_preimage l
  have hfixψ : ∀ a, ψ.hom a ∈ Set.range (algebraMap k K) := by
    intro a
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro σ
    have h1 : TorusDensity.specGal σ ≫ l = l := by
      rw [← cancel_mono f, Category.assoc, hl, hfix]
    have h2 : ψ ≫ CommRingCat.ofHom (σ : K →+* K) = ψ := by
      apply Spec.map_injective
      rw [Spec.map_comp, hψl]
      exact h1
    exact congrArg (fun g => g.hom a) h2
  have hleft : Function.LeftInverse (Function.invFun (algebraMap k K)) (algebraMap k K) :=
    Function.leftInverse_invFun (algebraMap k K).injective
  let ψ₀ : R →+* k := (RingEquiv.ofLeftInverse hleft).symm.toRingHom.comp
    (ψ.hom.codRestrict (algebraMap k K).range fun a => hfixψ a)
  have hψ₀ : CommRingCat.ofHom ψ₀ ≫ CommRingCat.ofHom (algebraMap k K) = ψ := by
    ext a
    change algebraMap k K ((RingEquiv.ofLeftInverse hleft).symm
      (ψ.hom.codRestrict (algebraMap k K).range (fun a => hfixψ a) a)) = ψ.hom a
    rw [← RingEquiv.ofLeftInverse_apply hleft, RingEquiv.apply_symm_apply]
    rfl
  let p₀ : Spec (CommRingCat.of k) ⟶ X.left := Spec.map (CommRingCat.ofHom ψ₀) ≫ f
  have hp₀ : TorusDensity.specBase k K ≫ p₀ = z := by
    rw [← Category.assoc, ← Spec.map_comp, hψ₀, hψl, hl]
  have hover : p₀ ≫ X.hom = 𝟙 _ := by
    set g := p₀ ≫ X.hom
    have hg : TorusDensity.specBase k K ≫ g = TorusDensity.specBase k K := by
      rw [← Category.assoc, hp₀, hz]
    rw [← Spec.map_preimage g] at hg ⊢
    rw [← Spec.map_comp] at hg
    have hg' := Spec.map_injective hg
    rw [Spec.map_eq_id]
    ext x
    apply (algebraMap k K).injective
    exact congrArg (fun φ => φ.hom x) hg'
  exact ⟨Over.homMk p₀ (by simpa using hover), hp₀⟩

/-- A nonempty quasi-compact scheme locally of finite type over an algebraically closed
field has a rational point. -/
theorem exists_section_of_isAlgClosed {K : Type u} [Field K] [IsAlgClosed K] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of K)) [LocallyOfFiniteType f] [QuasiCompact f] [Nonempty Y] :
    ∃ σ : Spec (.of K) ⟶ Y, σ ≫ f = 𝟙 _ := by
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨y, -, hy⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := Y))
  exact ⟨pointOfClosedPoint f y hy, pointOfClosedPoint_comp f y hy⟩

/-- Conjugacy over a field extension of an algebraically closed field `K` gives conjugacy
over `K`: the transporter is a nonempty scheme of finite type over `K`. -/
theorem exists_conj_of_extension {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
    [IsAlgClosed K] {D : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom D.X.hom]
    [LocallyOfFiniteType D.X.hom] (x : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ D.X)
    (w : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F K))) ⟶ D.X)
    (E : Type u) [Field E] [Algebra F E]
    (q : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F E))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F K))))
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F E))) ⟶ D.X)
    (hg : g * (q ≫ toUnit _ ≫ x) * g⁻¹ = q ≫ w) :
    ∃ g' : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F K))) ⟶ D.X,
      g' * (toUnit _ ≫ x) * g'⁻¹ = w := by
  have hgo : q ≫ w = g ≫ D.conjugationOrbitMap x := by
    rw [comp_conjugationOrbitMap, ← hg, ← Category.assoc, comp_toUnit]
  let s := pullback.lift q g hgo
  let e0 : Spec (CommRingCat.of E) := (⟨⊥, inferInstance⟩ : PrimeSpectrum E)
  have : Nonempty (pullback w (D.conjugationOrbitMap x)).left := ⟨s.left e0⟩
  have hsq := (IsPullback.of_hasPullback w (D.conjugationOrbitMap x)).map (Over.forget _)
  have : IsAffine D.X.left := isAffine_of_isAffineHom D.X.hom
  have : LocallyOfFiniteType (D.conjugationOrbitMap x).left := by
    have h := Over.w (D.conjugationOrbitMap x)
    have : LocallyOfFiniteType ((D.conjugationOrbitMap x).left ≫ D.X.hom) := by
      rw [h]; infer_instance
    exact locallyOfFiniteType_of_comp _ D.X.hom
  have : LocallyOfFiniteType (pullback.fst w (D.conjugationOrbitMap x)).left :=
    MorphismProperty.of_isPullback hsq.flip
      (inferInstance : LocallyOfFiniteType (D.conjugationOrbitMap x).left)
  have : QuasiCompact (pullback.fst w (D.conjugationOrbitMap x)).left :=
    MorphismProperty.of_isPullback hsq.flip
      (inferInstance : QuasiCompact (D.conjugationOrbitMap x).left)
  obtain ⟨σ, hσ⟩ := exists_section_of_isAlgClosed (K := K)
    (pullback.fst w (D.conjugationOrbitMap x)).left
  let σ' : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F K))) ⟶
      pullback w (D.conjugationOrbitMap x) := Over.homMk σ (by
        rw [← Over.w (pullback.fst w (D.conjugationOrbitMap x)), ← Category.assoc, hσ]
        exact Category.id_comp _)
  have hσ' : σ' ≫ pullback.fst w (D.conjugationOrbitMap x) = 𝟙 _ := by
    apply Over.OverMorphism.ext
    exact hσ
  refine ⟨σ' ≫ pullback.snd w (D.conjugationOrbitMap x), ?_⟩
  rw [← comp_conjugationOrbitMap, Category.assoc, ← pullback.condition, ← Category.assoc, hσ',
    Category.id_comp]

variable {F : Type u} [Field F] [NumberField F] {D : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F

set_option maxHeartbeats 600000 in
theorem fixed_conjugate (hsc : IsSimplyConnected D) (hqs : IsQuasiSplit D)
    (C : GroupScheme (Spec (CommRingCat.of K))) (j : C ⟶ overClosure D)
    (hC : IsTorus C) (hj : IsClosedSubgroup j) (z : Geom D)
    (hcent : ∀ {Z : Over (Spec (CommRingCat.of K))} (c : Z ⟶ (overClosure D).X),
      c * (toUnit Z ≫ (geomEquiv D).symm z) = (toUnit Z ≫ (geomEquiv D).symm z) * c →
      ∃ s : Z ⟶ C.X, s ≫ j.hom.hom = c)
    (hstable : ∀ σ : Gal F, ∃ n : Geom D, n * (σ • z) * n⁻¹ = z) :
    ∃ g : Geom D, ∀ σ : Gal F, σ • (g * z * g⁻¹) = g * z * g⁻¹ := by
  have hG := hqs.isConnectedReductive
  have := hG.isAffineHom
  have := hG.smooth
  obtain ⟨V,ρ,hinv,hsep,hrat⟩ := quasiSplitSteinbergQuotient F D hsc hqs
  have hfix (σ : Gal F) : TorusDensity.specGal σ ≫ (z ≫ ρ).left = (z ≫ ρ).left := by
    obtain ⟨n,hn⟩ := hstable σ
    have h1 := hinv n (D.affinePointMap (CommAlgCat.ofHom (σ : K →ₐ[F] K)) z)
    change n * (D.affinePointMap (CommAlgCat.ofHom (σ : K →ₐ[F] K)) z) * n⁻¹ = z at hn
    rw [hn,affinePointMap_apply] at h1
    have h2 := congrArg CommaMorphism.left h1
    simp only [Over.comp_left] at h2
    rw [Over.comp_left]
    refine Eq.trans ?_ h2.symm
    rw [Category.assoc]
    rfl
  obtain ⟨v,hv⟩ := exists_rationalPoint_of_fixed V (z ≫ ρ).left (Over.w (z ≫ ρ)) hfix
  have hvz : toUnit _ ≫ v = z ≫ ρ := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, ← hv]
    congr 1
  obtain ⟨x,hx⟩ := hrat v K z C j hC hj hcent hvz
  obtain ⟨E,_,_,q,g,hg⟩ := hsep K (toUnit _ ≫ x) z C j hC hj hcent
    (by rw [Category.assoc,hx]; exact hvz)
  obtain ⟨g',hg'⟩ := exists_conj_of_extension K x z E q g hg
  let b : Geom D := g'
  let a : Geom D := toUnit _ ≫ x
  have hb : b * a * b⁻¹ = z := hg'
  refine ⟨b⁻¹,fun σ => ?_⟩
  have eq : b⁻¹ * z * (b⁻¹)⁻¹ = a := by rw [← hb]; group
  rw [eq]
  change D.affinePointMap (CommAlgCat.ofHom (σ : K →ₐ[F] K)) _ = _
  unfold a
  rw [affinePointMap_apply,← Category.assoc,comp_toUnit]

end Langlands.Stabilization.TwistedElliptic.WeylSteinberg
