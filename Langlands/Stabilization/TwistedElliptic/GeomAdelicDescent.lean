import Langlands.Stabilization.TwistedElliptic.AdelicComparisonReduction
import Langlands.GroupScheme.AffinePointFaithfullyFlatDescent
import Mathlib.RingTheory.Henselian

/-! # Galois descent of geometric adelic points of schemes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open scoped NumberField NumberField.AdeleRing TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open GroupScheme

universe u

variable {F : Type u} [Field F] [NumberField F]

/-- Two embeddings into a common field differ by an automorphism. -/
theorem closure_conjugate {K : Type u} [Field K] [Algebra F K]
    (a b : AlgebraicClosure F →ₐ[F] K) : ∃ σ : Gal F, ∀ x, a (σ x) = b x := by
  let : Algebra (AlgebraicClosure F) K := a.toRingHom.toAlgebra
  let : IsScalarTower F (AlgebraicClosure F) K :=
    IsScalarTower.of_algebraMap_eq fun r => (a.commutes r).symm
  exact ⟨b.restrictNormal' (AlgebraicClosure F), b.restrictNormal_commutes (AlgebraicClosure F)⟩

/-- The same assertion for maps to a local ring. Reduction determines a root of
a separable polynomial uniquely among its lifts. -/
theorem closure_conjugate_local {R : Type u} [CommRing R] [IsLocalRing R] [Algebra F R]
    (a b : AlgebraicClosure F →ₐ[F] R) : ∃ σ : Gal F, ∀ x, a (σ x) = b x := by
  let ρ : R →ₐ[F] IsLocalRing.ResidueField R := IsScalarTower.toAlgHom F R _
  obtain ⟨σ, hσ⟩ := closure_conjugate (ρ.comp a) (ρ.comp b)
  refine ⟨σ, fun x => ?_⟩
  let f := minpoly F x
  have he : aeval x f = 0 := minpoly.aeval _ _
  have hs : f.Separable := Algebra.IsSeparable.isSeparable F x
  change (a.comp σ.toAlgHom) x = b x
  apply IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := f.map (algebraMap F R))
  · rw [eval_map_algebraMap, aeval_algHom_apply, he, map_zero]
  · rw [eval_map_algebraMap, aeval_algHom_apply, he, map_zero]
  · change _ ∈ IsLocalRing.maximalIdeal R
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact hσ x
  · rw [derivative_map, eval_map_algebraMap, aeval_algHom_apply]
    exact (isUnit_iff_ne_zero.mpr (hs.aeval_derivative_ne_zero he)).map _

/-- Maps from the geometric adeles into a local algebra agreeing on the ordinary
adeles differ by the Galois action on the first factor. -/
theorem geomAdeles_conjugate {R : Type u} [CommRing R] [IsLocalRing R] [Algebra F R]
    (a b : GeomAdeles F →ₐ[F] R)
    (he : a.comp Algebra.TensorProduct.includeRight = b.comp Algebra.TensorProduct.includeRight) :
    ∃ σ : Gal F, a.comp (sigma σ) = b := by
  obtain ⟨σ, hσ⟩ := closure_conjugate_local (a.comp Algebra.TensorProduct.includeLeft)
    (b.comp Algebra.TensorProduct.includeLeft)
  refine ⟨σ, Algebra.TensorProduct.ext ?_ ?_⟩
  · exact AlgHom.ext fun x => by
      simpa [sigma, Algebra.TensorProduct.includeLeft_apply] using hσ x
  · exact AlgHom.ext fun x => by
      simpa [sigma, Algebra.TensorProduct.includeRight_apply] using DFunLike.congr_fun he x

private theorem appLE_stalk {X : Scheme.{u}} (U : X.Opens) (x : X) (hx : x ∈ U) :
    ∃ h : ⊤ ≤ (X.fromSpecStalk x) ⁻¹ᵁ U,
    (X.fromSpecStalk x).appLE U ⊤ h = X.presheaf.germ U x hx ≫
      (Scheme.ΓSpecIso (X.presheaf.stalk x)).inv := by
  have h : ⊤ ≤ (X.fromSpecStalk x) ⁻¹ᵁ U := by
    intro y _
    apply (Scheme.Hom.mem_preimage _).mpr
    have hy : X.fromSpecStalk x y ∈ Set.range ⇑(X.fromSpecStalk x) := ⟨y, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hy
    exact Specializes.mem_open hy U.isOpen hx
  refine ⟨h, ?_⟩
  rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app hx, Category.assoc, Category.assoc,
    ← Functor.map_comp]
  rw [Subsingleton.elim (_ ≫ _ : Opposite.op (⊤ : (Spec (X.presheaf.stalk x)).Opens) ⟶ _) (𝟙 _),
    CategoryTheory.Functor.map_id, Category.comp_id]

private theorem comp_appLE_congr {X Y : Scheme.{u}} {f g : X ⟶ Y} (e : f = g)
    (U : Y.Opens) (hf : ⊤ ≤ f ⁻¹ᵁ U) (hg : ⊤ ≤ g ⁻¹ᵁ U) :
    f.appLE U ⊤ hf = g.appLE U ⊤ hg := by subst g; rfl

set_option backward.isDefEq.respectTransparency false in
/-- Local-ring-valued points detect equality of maps, with arbitrary target. -/
theorem hom_ext_local {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (h : ∀ (R : Type u) [CommRing R] [IsLocalRing R]
      (x : Spec (CommRingCat.of R) ⟶ X), x ≫ f = x ≫ g) : f = g := by
  have e (x : X) := h (X.presheaf.stalk x) (X.fromSpecStalk x)
  have eb : f.base = g.base := by
    ext x
    have he := congrArg (fun z : Spec (X.presheaf.stalk x) ⟶ Y =>
      z (IsLocalRing.closedPoint (X.presheaf.stalk x))) (e x)
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.fromSpecStalk_closedPoint] at he
    exact he
  refine Scheme.Hom.ext eb fun U => ?_
  have hv : g ⁻¹ᵁ U ≤ f ⁻¹ᵁ U := le_of_eq (congrArg (fun b => (TopologicalSpace.Opens.map b).obj U) eb.symm)
  change f.appLE U (g ⁻¹ᵁ U) hv = g.app U
  ext a
  apply TopCat.Presheaf.section_ext X.sheaf _
  intro x hx
  obtain ⟨hx', he⟩ := appLE_stalk (g ⁻¹ᵁ U) x hx
  have e' : f.appLE U _ hv ≫ (X.fromSpecStalk x).appLE _ ⊤ hx' =
      g.appLE U _ le_rfl ≫ (X.fromSpecStalk x).appLE _ ⊤ hx' := by
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact comp_appLE_congr (e x) _ _ _
  rw [he, ← g.app_eq_appLE, ← Category.assoc, ← Category.assoc, cancel_mono] at e'
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e') a

/-- The map from ordinary to geometric adeles is faithfully flat. -/
theorem geomAdeles_faithfullyFlat (F : Type u) [Field F] [NumberField F] :
    (Algebra.TensorProduct.includeRight : 𝔸[F] →ₐ[F] GeomAdeles F).toRingHom.FaithfullyFlat := by
  have h : (algebraMap F (AlgebraicClosure F)).FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  have h' := RingHom.FaithfullyFlat.isStableUnderBaseChange.tensorProduct 𝔸[F] h
  let e := Algebra.TensorProduct.comm F 𝔸[F] (AlgebraicClosure F)
  have h'' : e.toAlgHom.toRingHom.FaithfullyFlat := .of_bijective e.bijective
  exact RingHom.FaithfullyFlat.stableUnderComposition _ _ h' h''

/-- On geometric adelic test schemes the Galois action is by precomposition. -/
def sigmaSpec (σ : Gal F) : geomAdelicSpec F ⟶ geomAdelicSpec F :=
  (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (sigma σ)).op

theorem sigmaSpec_scalar (σ : Gal F) :
    sigmaSpec σ ≫ AdelicPair.scalarExtension F = AdelicPair.scalarExtension F := by
  unfold sigmaSpec AdelicPair.scalarExtension
  rw [← Functor.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  apply CommAlgCat.hom_ext
  ext x
  change sigma σ (1 ⊗ₜ[F] x) = 1 ⊗ₜ[F] x
  simp [sigma]
/-- Two local-ring points over the same adelic point differ by a Galois automorphism. -/
theorem scalarExtension_local {R : Type u} [CommRing R] [IsLocalRing R]
    (a b : Spec (CommRingCat.of R) ⟶ (geomAdelicSpec F).left)
    (h : a ≫ (AdelicPair.scalarExtension F).left = b ≫ (AdelicPair.scalarExtension F).left) :
    ∃ σ : Gal F, a ≫ (sigmaSpec σ).left = b := by
  let i := (Algebra.TensorProduct.includeRight : 𝔸[F] →ₐ[F] GeomAdeles F)
  let a' : CommRingCat.of (GeomAdeles F) ⟶ CommRingCat.of R := Spec.preimage a
  let b' : CommRingCat.of (GeomAdeles F) ⟶ CommRingCat.of R := Spec.preimage b
  have ha : Spec.map a' = a := Spec.map_preimage a
  have hb : Spec.map b' = b := Spec.map_preimage b
  rw [← ha, ← hb] at h ⊢
  change Spec.map a' ≫ Spec.map (CommRingCat.ofHom i.toRingHom) =
    Spec.map b' ≫ Spec.map (CommRingCat.ofHom i.toRingHom) at h
  rw [← Spec.map_comp, ← Spec.map_comp] at h
  have he : ∀ x, a'.hom (i x) = b'.hom (i x) := fun x =>
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) x
  let : Algebra F R := (a'.hom.comp (algebraMap F (GeomAdeles F))).toAlgebra
  let α : GeomAdeles F →ₐ[F] R := { a'.hom with commutes' := fun _ => rfl }
  let β : GeomAdeles F →ₐ[F] R :=
    { b'.hom with
      commutes' := fun r => by
        change b'.hom (algebraMap F (GeomAdeles F) r) = a'.hom (algebraMap F (GeomAdeles F) r)
        rw [← i.commutes]
        exact (he _).symm }
  obtain ⟨σ, hσ⟩ := geomAdeles_conjugate α β (AlgHom.ext he)
  refine ⟨σ, ?_⟩
  change Spec.map a' ≫ Spec.map (CommRingCat.ofHom (sigma σ).toRingHom) = Spec.map b'
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => DFunLike.congr_fun hσ x))

theorem scalarExtension_effectiveEpi (F : Type u) [Field F] [NumberField F] :
    EffectiveEpi (AdelicPair.scalarExtension F).left :=
  AffinePointDescent.effectiveEpi_left
    (R := CommRingCat.of F) (T := CommAlgCat.of F 𝔸[F]) (T' := CommAlgCat.of F (GeomAdeles F))
    (CommAlgCat.ofHom (Algebra.TensorProduct.includeRight : 𝔸[F] →ₐ[F] GeomAdeles F))
    (geomAdeles_faithfullyFlat F)

theorem over_desc {S : Scheme.{u}} {U V Q : Over S} (π : U ⟶ V) [EffectiveEpi π.left]
    (d : U ⟶ Q) (hcompat : ∀ {Z : Scheme.{u}} (a b : Z ⟶ U.left),
      a ≫ π.left = b ≫ π.left → a ≫ d.left = b ≫ d.left) :
    ∃ c : V ⟶ Q, π ≫ c = d := by
  let g := EffectiveEpi.desc π.left d.left hcompat
  have hg : π.left ≫ g = d.left := EffectiveEpi.fac _ _ _
  have hw : g ≫ Q.hom = V.hom := by
    rw [← cancel_epi π.left, ← Category.assoc, hg, Over.w, Over.w]
  exact ⟨Over.homMk g hw, Over.OverMorphism.ext hg⟩

set_option maxHeartbeats 500000 in
/-- Geometric adelic points of any scheme over `F` fixed by the Galois group
come from adelic points. -/
theorem exists_adelicPoint_of_fixed {Q : Over (Spec (CommRingCat.of F))}
    (d : geomAdelicSpec F ⟶ Q) (hd : ∀ σ : Gal F, sigmaSpec σ ≫ d = d) :
    ∃ c : adelicSpec F ⟶ Q, AdelicPair.scalarExtension F ≫ c = d := by
  let π := AdelicPair.scalarExtension F
  have : EffectiveEpi π.left := scalarExtension_effectiveEpi F
  have hcompat : ∀ {Z : Scheme.{u}} (a b : Z ⟶ (geomAdelicSpec F).left),
      a ≫ π.left = b ≫ π.left → a ≫ d.left = b ≫ d.left := by
    intro Z a b h
    apply hom_ext_local
    intro R _ _ x
    obtain ⟨σ, he⟩ := scalarExtension_local (x ≫ a) (x ≫ b) (by rw [Category.assoc, h, Category.assoc])
    have hs : (sigmaSpec σ).left ≫ d.left = d.left := congrArg CommaMorphism.left (hd σ)
    rw [← Category.assoc, ← Category.assoc x b, ← he, Category.assoc (x ≫ a), hs]
  exact over_desc π d hcompat

end Langlands.Stabilization.TwistedElliptic.Adelic
