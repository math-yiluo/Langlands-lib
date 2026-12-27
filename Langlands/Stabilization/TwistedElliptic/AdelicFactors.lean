import Langlands.Stabilization.TwistedElliptic.RepresentativeClass
import Langlands.Stabilization.TwistedElliptic.WideCentralProductCoverTorus
import Langlands.GroupScheme.Rational.SplitRankTransport

/-! # Existence of geometric adelic factorizations -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic.AdelicPair

open GroupScheme Global Adelic

universe u

variable {F : Type u} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {R : TorusResolution i} (P : AdelicPair R)

omit [NumberField F] in
/-- Locally in the fppf topology, every point of `P.H` is a central point times a point of `G`. -/
theorem local_product (U : Over (Spec (CommRingCat.of F))) (y : U ⟶ P.H.X) :
    ∃ (V : Over (Spec (CommRingCat.of F))) (p : V ⟶ U),
      Flat p.left ∧ Surjective p.left ∧ LocallyOfFinitePresentation p.left ∧
      ∃ (w : V ⟶ P.H.X) (g : V ⟶ G.X), w ∈ (SubgroupFunctor.range P.z).carrier V ∧
        p ≫ y = w * (g ≫ P.j.hom.hom) := by
  let q := subgroupMultiplication P.z P.j
  have : Flat q.left := P.flat
  have : Surjective q.left := P.surjective
  have : LocallyOfFinitePresentation q.left := P.presentation
  let V := Over.mk (pullback.fst y.left q.left ≫ U.hom)
  let p : V ⟶ U := Over.homMk (pullback.fst y.left q.left) rfl
  let r : V ⟶ P.Z.toGrp.X ⊗ G.X := Over.homMk (pullback.snd y.left q.left) (by
    rw [← Over.w q, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w y]
    rfl)
  have e : p ≫ y = r ≫ q := Over.OverMorphism.ext pullback.condition
  refine ⟨V, p, ?_, ?_, ?_, (r ≫ fst P.Z.toGrp.X G.X) ≫ P.z.hom.hom,
    r ≫ snd P.Z.toGrp.X G.X, ⟨_, rfl⟩, ?_⟩
  · change Flat (pullback.fst y.left q.left)
    infer_instance
  · change Surjective (pullback.fst y.left q.left)
    infer_instance
  · change LocallyOfFinitePresentation (pullback.fst y.left q.left)
    infer_instance
  · rw [e]
    simp only [q, subgroupMultiplication, MonObj.comp_mul, Category.assoc]

omit [NumberField F] in
theorem local_stable_product (U : Over (Spec (CommRingCat.of F))) (y : U ⟶ P.H.X)
    (hy : y ∈ (SubgroupFunctor.range P.a).carrier U) :
    ∃ (V : Over (Spec (CommRingCat.of F))) (p : V ⟶ U),
      Flat p.left ∧ Surjective p.left ∧ LocallyOfFinitePresentation p.left ∧
      ∃ (w : V ⟶ P.H.X) (g : V ⟶ I.X), w ∈ (center P.H).carrier V ∧
        p ≫ y = w * (g ≫ (i ≫ P.j).hom.hom) := by
  obtain ⟨V, p, hf, hs, hl, w, g, hw, he⟩ := P.local_product U y
  have hg : g ∈ ((SubgroupFunctor.range P.a).comap P.j).carrier V := by
    have hm : p ≫ y ∈ (SubgroupFunctor.range P.a).carrier V :=
      (SubgroupFunctor.range P.a).comp_mem p hy
    rw [he] at hm
    exact (mul_mem_cancel_left (P.contains V hw)).mp hm
  rw [P.restrict] at hg
  obtain ⟨g', hg'⟩ := hg
  change V ⟶ I.X at g'
  change g' ≫ i.hom.hom = g at hg'
  refine ⟨V, p, hf, hs, hl, w, g', P.central V hw, ?_⟩
  rw [he, ← hg', Category.assoc]
  rfl

omit [NumberField F] in
theorem stable_range : SubgroupFunctor.range (i ≫ P.j) ≤ SubgroupFunctor.range P.a := by
  rintro U _ ⟨g, rfl⟩
  change U ⟶ I.X at g
  have hm : g ≫ i.hom.hom ∈ ((SubgroupFunctor.range P.a).comap P.j).carrier U := by
    rw [P.restrict]
    exact ⟨g, rfl⟩
  change g ≫ i.hom.hom ≫ P.j.hom.hom ∈ _
  rw [← Category.assoc]
  exact hm

omit [NumberField F] in
theorem stable_torus_range : SubgroupFunctor.range (P.s ≫ P.t) ≤ SubgroupFunctor.range P.a := by
  rintro U _ ⟨s, rfl⟩
  change U ⟶ P.S.toGrp.X at s
  have hm : s ≫ P.s.hom.hom ∈ (SubgroupFunctor.range P.s).carrier U := ⟨s, rfl⟩
  rw [P.intersection] at hm
  change s ≫ P.s.hom.hom ≫ P.t.hom.hom ∈ _
  rw [← Category.assoc]
  exact hm

variable (hd : WideCentralProductCoverTorusStatement.{u})
  (hmax : ∀ (T' : CommGroupScheme (Spec (CommRingCat.of F))) (t' : T'.toGrp ⟶ P.H)
    (f : P.S.toGrp ⟶ T'.toGrp), IsTorus T'.toGrp → IsClosedSubgroup t' →
    SubgroupFunctor.range t' ≤ SubgroupFunctor.range P.a → f ≫ t' = P.s ≫ P.t → IsIso f)

include hd in
theorem ambient_decomposition (x : WidePoints P.H) :
    ∃ X t, x = wideMap P.ambientCover X * wideMap P.t t := by
  have hc : IsClosedSubgroup (𝟙 P.H) := by
    change IsClosedImmersion (𝟙 P.H.X.left)
    infer_instance
  have ho : IsOpenImmersion (𝟙 G.X.left) := inferInstance
  have hfull : ∀ (U : Over (Spec (CommRingCat.of F))) (y : U ⟶ P.H.X),
      y ∈ (SubgroupFunctor.range (𝟙 P.H)).carrier U := fun U y => ⟨y, Category.comp_id y⟩
  have hx := hd (𝟙 P.H) P.j (𝟙 G) R.dG R.πG P.t P.reductive hc P.closedJ
    (fun U {_} _ => hfull U _) ho R.coverG (by
      intro U y _
      obtain ⟨V, p, hf, hs, hl, w, g, hw, he⟩ := P.local_product U y
      exact ⟨V, p, hf, hs, hl, w, g, P.central V hw, he⟩)
    P.maxT.1 P.maxT.2.1 (fun U {_} _ => hfull U _)
    (fun T t f ht hc _ => P.maxT.2.2 T t f ht hc) x ⟨x, Category.comp_id x⟩
  rwa [Category.id_comp] at hx

include hd hmax in
theorem stable_decomposition (y : WidePoints P.H) (hy : y ∈ (wideMap P.a).range) :
    ∃ k s, y = wideMap P.stableCover k * wideMap (P.s ≫ P.t) s := by
  have h := hd P.a (i ≫ P.j) (identityComponentι I) R.dI R.πI (P.s ≫ P.t) P.connected
    P.closedA (R.closed.comp P.closedJ) P.stable_range inferInstance R.coverI
    P.local_stable_product P.torusS (P.closedS.comp P.maxT.2.1) P.stable_torus_range hmax y hy
  rw [P.stableCover_eq]
  simpa only [Category.assoc] using h

include hd hmax in
/-- The discrepancy can be factored locally constantly by choosing once per value. -/
theorem nonempty_factors (x : WidePoints P.H) (hx : P.Invariant x) : Nonempty (P.Factors x) := by
  have : IsAffineHom P.H.X.hom := P.reductive.isAffineHom
  have : Smooth P.H.X.hom := P.reductive.smooth
  obtain ⟨H, hH, hfix⟩ := AdelicCoefficient.exists_open_fix P.H x
  have horb := AdelicCoefficient.isLocallyConstant_orbit _ x hH H.one_mem hfix
  let δ : Gal F → (wideMap P.a).range := fun σ => ⟨_, hx σ⟩
  have hδ : IsLocallyConstant δ := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [horb.eventually_eq σ] with τ he
    apply Subtype.ext
    change x * (action P.H τ x)⁻¹ = x * (action P.H σ x)⁻¹
    rw [he]
  obtain ⟨X, t, ht⟩ := P.ambient_decomposition hd x
  choose k s he using fun y : (wideMap P.a).range => P.stable_decomposition hd hmax y y.property
  exact ⟨⟨X, t, ht, k ∘ δ, s ∘ δ, hδ.comp k, hδ.comp s, fun σ => he (δ σ)⟩⟩

end Langlands.Stabilization.TwistedElliptic.AdelicPair
