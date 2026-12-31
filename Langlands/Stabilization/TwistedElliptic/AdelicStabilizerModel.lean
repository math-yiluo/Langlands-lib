import Langlands.Stabilization.TwistedElliptic.AdelicStabilizerSlice
import Langlands.Stabilization.TwistedElliptic.AdelicComparisonReductionProof
import Langlands.Stabilization.TwistedElliptic.TraceDensityLocalModel
import Langlands.GroupScheme.SubgroupFunctor.ConjugatePullback
import Langlands.GroupScheme.Descent.RelativeQuasiSplitDatum
import Langlands.GroupScheme.Reductive.SplitIsogenyRigidityReduction
import Langlands.GroupScheme.Torus.WeightBaseChange

/-! # Local models of the stabilizers of geometric adelic representatives -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic.AdelicPair

open GroupScheme Global Adelic TraceDensity

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

section Descent

variable {F K E : Type u} [Field F] [Field K] [Algebra F K]
  [CommRing E] [Nontrivial E] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
  {A H : GroupScheme (Spec (CommRingCat.of F))} {a : A ⟶ H}
  {Y : Over (Spec (CommRingCat.of F))} {q : H.X ⟶ Y}

local notation "b" => algebraBaseMap F K
local notation "c" => algebraBaseMap K E
local notation "HK" => CategoryTheory.Functor.obj (GroupScheme.baseChange b) H
local notation "aK" => CategoryTheory.Functor.map (GroupScheme.baseChange b) a

private theorem quotient_fibres (hq : Presentation a q) (K : Type u) [Field K] [Algebra F K]
    (V : Over (Spec (CommRingCat.of K))) (g h : V ⟶ ((GroupScheme.baseChange
      (algebraBaseMap F K)).obj H).X)
    (he : g ≫ ((𝟙 _)⁻¹ ≫ (Over.pullback (algebraBaseMap F K)).map q) =
      h ≫ ((𝟙 _)⁻¹ ≫ (Over.pullback (algebraBaseMap F K)).map q)) :
    g⁻¹ * h ∈ (SubgroupFunctor.range
      ((GroupScheme.baseChange (algebraBaseMap F K)).map a)).normalizer.carrier V := by
  apply SubgroupFunctor.le_normalizer
  rw [SubgroupFunctor.range_baseChangeHom, SubgroupFunctor.mem_baseChange, map_mul, map_inv,
    ← inv_inv (baseChangePointsEquiv _ _ _ h), ← hq.fiber]
  rw [← Category.assoc, ← Category.assoc h, GrpObj.comp_inv, GrpObj.comp_inv,
    Category.comp_id, Category.comp_id] at he
  apply Over.OverMorphism.ext
  have ht := congrArg (fun f => f.left ≫ pullback.fst Y.hom (algebraBaseMap F K)) he
  simp only [Over.comp_left, Over.pullback_map_left, Category.assoc, pullback.lift_fst] at ht
  rw [← map_inv, ← map_inv]
  simpa only [Over.comp_left, baseChangePointsEquiv_left, Category.assoc] using ht

/-- The geometric point, considered as a point over an extension of the local field. -/
def conjugator (K : Type u) [Field K] [Algebra F K] [Algebra K E] [IsScalarTower F K E]
    (t : Lie.AffinePoints H E) :=
  (baseChangeBasePointsEquiv (algebraBaseMap K E)
    ((GroupScheme.baseChange (algebraBaseMap F K)).obj H)).symm
      ((Lie.affineBaseChangeEquiv F K H E).symm t⁻¹)

private theorem descend_conjugate (hH : IsConnectedReductive H) (hA : IsConnectedReductive A)
    (ha : IsClosedSubgroup a) (hq : Presentation a q)
    (t : Lie.AffinePoints H E) (d : (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F K)) ⟶ Y)
    (he : t ≫ q = (algSpec (CommRingCat.of F)).map
      (CommAlgCat.ofHom ((Algebra.ofId K E).restrictScalars F)).op ≫ d) :
    ∃ (J : GroupScheme (Spec (CommRingCat.of K))) (j : J ⟶ HK)
      (e : (GroupScheme.baseChange c).obj J ≅ (GroupScheme.baseChange c).obj
        ((GroupScheme.baseChange b).obj A)), IsConnectedReductive J ∧ IsClosedSubgroup j ∧
        (GroupScheme.baseChange c).map j = e.hom ≫
          SubgroupFunctor.conjugatePullback c aK (conjugator K t) := by
  have : IsAffineHom (HK).X.hom := (hH.isReductive.baseChange b).isAffineHom
  have : IsAffine (HK).X.left := isAffine_of_isAffineHom (HK).X.hom
  have hff : Flat c ∧ Surjective c :=
    (flat_and_surjective_SpecMap_iff _).2 (RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance)
  have := hff.1
  have := hff.2
  let p := (𝟙 (HK).X)⁻¹ ≫ (Over.pullback b).map q
  let z := pullback.lift d.left (𝟙 _) (by rw [Category.id_comp, Over.w d]; rfl :
    d.left ≫ Y.hom = 𝟙 _ ≫ b)
  let g := conjugator K t
  have hg : g.left ≫ pullback.fst (HK).X.hom c ≫ p.left = c ≫ z := by
    have ht : g.left ≫ pullback.fst (HK).X.hom c ≫ pullback.fst H.X.hom b = (t⁻¹).left := by
      have e₁ : Lie.affineBaseChangeEquiv F K H E (baseChangeBasePointsEquiv c HK g) = t⁻¹ := by
        simp only [g, conjugator, MulEquiv.apply_symm_apply]
      simpa only [Lie.affineBaseChangeEquiv_left, baseChangeBasePointsEquiv_left,
        Category.assoc] using congrArg CommaMorphism.left e₁
    let u := baseChangePointsEquiv c HK _ g
    have hu : (baseChangePointsEquiv b H _ u).left = (t⁻¹).left := by
      simpa only [u, baseChangePointsEquiv_left, Category.assoc] using ht
    have hi : (baseChangePointsEquiv b H _ u⁻¹).left = t.left := by
      rw [map_inv]
      let v : (Over.map b).obj ((Over.map c).obj (Over.mk (𝟙 (Spec (CommRingCat.of E))))) ⟶
          (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F E)) :=
        Over.homMk (𝟙 _) (by
          change 𝟙 _ ≫ algebraBaseMap F E = (𝟙 _ ≫ c) ≫ b
          rw [Category.id_comp, Category.id_comp]
          unfold algebraBaseMap
          rw [← Spec.map_comp]
          congr 1
          apply CommRingCat.hom_ext
          exact IsScalarTower.algebraMap_eq F K E)
      have heq : baseChangePointsEquiv b H _ u = v ≫ t⁻¹ := by
        apply Over.OverMorphism.ext
        simpa only [v, Over.comp_left, Over.homMk_left, Category.id_comp] using hu
      rw [heq, ← GrpObj.comp_inv, inv_inv]
      exact Category.id_comp _
    rw [← Category.assoc, ← baseChangePointsEquiv_left]
    change (u ≫ p).left = _
    rw [show u ≫ p = u⁻¹ ≫ (Over.pullback b).map q by
      unfold p
      rw [ ← Category.assoc, GrpObj.comp_inv, Category.comp_id]]
    apply pullback.hom_ext
    · simp only [Over.comp_left, Over.pullback_map_left, Category.assoc, pullback.lift_fst, z]
      rw [← Category.assoc, ← baseChangePointsEquiv_left, hi]
      exact congrArg CommaMorphism.left he
    · simp only [Over.comp_left, Over.pullback_map_left, Category.assoc, pullback.lift_snd,
        z]
      exact (Over.w u⁻¹).trans (Category.id_comp _)
  obtain ⟨J,j,e,hJ,hj,hje⟩ := IsClosedSubgroup.exists_descent_of_overlap_range_eq c
    (SubgroupFunctor.isClosedSubgroup_conjugatePullback c aK (ha.baseChange b) g)
    (SubgroupFunctor.conjugatePullback_overlap_range_eq c aK p (quotient_fibres hq K) g z hg)
  have : IsAffineHom J.X.hom := inferInstance
  have hr : IsReductive J := IsReductive.of_baseChange c
    (((hA.isReductive.baseChange b).baseChange c).of_iso e)
  exact ⟨J,j,e,(hr.isConnectedReductive_baseChange (𝟙 _)).of_iso (baseChangeIdIso J).symm,hj,hje⟩

omit [Nontrivial E] in
theorem mem_after_map {B D : Type u} [CommRing B] [CommRing D] [Algebra F B]
    [Algebra F D] [IsAffine A.X.left] [IsAffine H.X.left] (ha : IsClosedSubgroup a)
    (φ : B →ₐ[F] D) (hφ : Function.Injective φ) (y : Lie.AffinePoints H B) :
    Lie.affineMap H φ y ∈ (A.affinePointsTarget a (CommAlgCat.of F D)).range ↔
      y ∈ (A.affinePointsTarget a (CommAlgCat.of F B)).range := by
  have : IsClosedImmersion a.hom.hom.left := ha
  rw [mem_range_affinePointsTarget_iff, mem_range_affinePointsTarget_iff]
  refine forall_congr' fun r => forall_congr' fun _ => ?_
  change H.affinePointEvaluation _ (H.affinePointMap (CommAlgCat.ofHom φ) y) r = 0 ↔ _
  rw [affinePointEvaluation_map]
  exact map_eq_zero_iff φ hφ

omit [Nontrivial E] in
private theorem mem_conjugate {J : GroupScheme (Spec (CommRingCat.of K))}
    (j : J ⟶ HK) (t : Lie.AffinePoints H E)
    (e : (GroupScheme.baseChange c).obj J ≅ (GroupScheme.baseChange c).obj
        ((GroupScheme.baseChange b).obj A))
    (he : (GroupScheme.baseChange c).map j = e.hom ≫
      SubgroupFunctor.conjugatePullback c aK (conjugator K t)) (y : Lie.AffinePoints (HK) E) :
    y ∈ (J.affinePointsTarget j (CommAlgCat.of K E)).range ↔
      t * Lie.affineBaseChangeEquiv F K H E y * t⁻¹ ∈
        (A.affinePointsTarget a (CommAlgCat.of F E)).range := by
  let T := Over.mk (𝟙 (Spec (CommRingCat.of E)))
  let AK := (GroupScheme.baseChange b).obj A
  let B := (GroupScheme.baseChange c).obj AK
  let D := (GroupScheme.baseChange c).obj HK
  let g := conjugator K t
  let U := baseChangeBasePointsEquiv c J
  let V := (baseChangeBasePointsEquiv c AK).trans (Lie.affineBaseChangeEquiv F K A E)
  let W := (baseChangeBasePointsEquiv c HK).trans (Lie.affineBaseChangeEquiv F K H E)
  have nat {M N : GroupScheme (Spec (CommRingCat.of K))} (f : M ⟶ N)
      (x : T ⟶ ((GroupScheme.baseChange c).obj M).X) :
      baseChangeBasePointsEquiv c N (x ≫ ((GroupScheme.baseChange c).map f).hom.hom) =
        baseChangeBasePointsEquiv c M x ≫ f.hom.hom := by
    apply Over.OverMorphism.ext
    simp only [baseChangeBasePointsEquiv_left, Over.comp_left]
    change (x.left ≫ ((Over.pullback c).map f.hom.hom).left) ≫ pullback.fst N.X.hom c =
      (x.left ≫ pullback.fst M.X.hom c) ≫ f.hom.hom.left
    simp only [Over.pullback_map_left, Category.assoc, pullback.lift_fst]
  have eval (x : T ⟶ ((GroupScheme.baseChange c).obj J).X) :
      t * Lie.affineBaseChangeEquiv F K H E (U x ≫ j.hom.hom) * t⁻¹ =
        V (x ≫ e.hom.hom.hom) ≫ a.hom.hom := by
    have hg : D.constantPoint g T = g := by
      unfold constantPoint
      exact Category.id_comp _
    have hg' : W g = t⁻¹ := by
      simp only [W, g, conjugator, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
      exact MulEquiv.apply_symm_apply _ _
    unfold U
    rw [← nat, he]
    change t * W (x ≫ (e.hom ≫ (GroupScheme.baseChange c).map aK ≫ (D.innerIso g).hom).hom.hom) *
      t⁻¹ = _
    rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc,
      comp_innerIso_hom, hg, map_mul, map_mul, map_inv, hg']
    have hw (z : T ⟶ B.X) :
        W (z ≫ ((GroupScheme.baseChange c).map aK).hom.hom) = V z ≫ a.hom.hom := by
      rw [show W (z ≫ _) = _ from congrArg (Lie.affineBaseChangeEquiv F K H E) (nat aK z)]
      exact Lie.affineBaseChangeEquiv_target F K a _
    rw [hw]
    group
  change (∃ x, x ≫ j.hom.hom = y) ↔ ∃ z, z ≫ a.hom.hom = _
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := U.surjective x
    exact ⟨_, (eval x).symm⟩
  · rintro ⟨z,hz⟩
    obtain ⟨z,rfl⟩ := V.surjective z
    refine ⟨U (z ≫ e.inv.hom.hom), (Lie.affineBaseChangeEquiv F K H E).injective ?_⟩
    apply (MulAut.conj t).injective
    simp only [MulAut.conj_apply]
    rw [eval, Category.assoc, ← Grp.comp_hom_hom, e.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
    exact hz

private theorem mem_model {J : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffine J.X.left] [IsAffine (HK).X.left] (j : J ⟶ HK) (hj : IsClosedSubgroup j)
    (t : Lie.AffinePoints H E)
    (e : (GroupScheme.baseChange c).obj J ≅ (GroupScheme.baseChange c).obj
        ((GroupScheme.baseChange b).obj A))
    (he : (GroupScheme.baseChange c).map j = e.hom ≫
      SubgroupFunctor.conjugatePullback c aK (conjugator K t)) (y : Lie.AffinePoints H K) :
    y ∈ (modelMap K j).range ↔
      t * Lie.affineMap H ((Algebra.ofId K E).restrictScalars F) y * t⁻¹ ∈
        (A.affinePointsTarget a (CommAlgCat.of F E)).range := by
  let u := Lie.affineBaseChangeEquiv F K H K
  obtain ⟨y,rfl⟩ := u.surjective y
  have hm : u y ∈ (modelMap K j).range ↔
      y ∈ (J.affinePointsTarget j (CommAlgCat.of K K)).range := by
    constructor
    · rintro ⟨x,h⟩
      exact ⟨x,u.injective h⟩
    · rintro ⟨x,rfl⟩
      exact ⟨x,rfl⟩
  rw [hm, ← mem_after_map hj (Algebra.ofId K E) (Algebra.ofId K E).injective,
    mem_conjugate j t e he, Lie.affineBaseChangeEquiv_naturality]

end Descent

section Model

open Langlands.AlgebraicGeometry.PointTopology

variable {F : Type u} [Field F] [NumberField F] {I G : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} {R : TorusResolution i}
  (P : AdelicPair R) (x : P.Rep) {K : Type u} [Field K] [Algebra F K] (π : 𝔸[F] →ₐ[F] K)

local notation "L" => AlgebraicClosure F
local notation "E" => K ⊗[F] L
local notation "b" => algebraBaseMap F K
local notation "c" => algebraBaseMap K (E)

/-- Evaluate at a field-valued adele projection, placing the local factor first. -/
def modelProjection : GeomAdeles F →ₐ[F] E :=
  (Algebra.TensorProduct.comm F L K).toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id L L) π).restrictScalars F)

/-- The geometric representative over the scalar extension of the local field. -/
def modelPoint : Lie.AffinePoints P.H (E) := Lie.affineMap P.H (modelProjection π) x.val

/-- This specializes definitionally to `stabAt` for the projection at a place. -/
def projectedStab : Subgroup (Lie.AffinePoints P.H K) :=
  let z := Lie.affineMap P.H ((Algebra.TensorProduct.map (AlgHom.id L L) π).restrictScalars F) x.val
  (P.A.affinePointsTarget P.a (CommAlgCat.of F (L ⊗[F] K))).range.comap
    ((MulAut.conj z).toMonoidHom.comp (Lie.affineMap P.H Algebra.TensorProduct.includeRight))

/-- A local closed subgroup with its identification after faithfully flat extension. -/
structure LocalModel where
  J : GroupScheme (Spec (CommRingCat.of K))
  j : J ⟶ (GroupScheme.baseChange b).obj P.H
  reductive : IsConnectedReductive J
  closed : IsClosedSubgroup j
  e : (GroupScheme.baseChange c).obj J ≅ (GroupScheme.baseChange c).obj
    ((GroupScheme.baseChange b).obj P.A)
  compare : (GroupScheme.baseChange c).map j = e.hom ≫
    SubgroupFunctor.conjugatePullback c ((GroupScheme.baseChange b).map P.a)
      (conjugator K (P.modelPoint x π))
  range : (modelMap K j).range = P.projectedStab x π

/-- The invariant coset descends the conjugate stabilizer to the local field. -/
theorem nonempty_localModel : Nonempty (P.LocalModel x π) := by
  have := P.reductive.isAffineHom
  have := P.connected.isAffineHom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have : IsAffine P.A.X.left := isAffine_of_isAffineHom P.A.X.hom
  obtain ⟨Y,q,hq⟩ := P.exists_presentation
  obtain ⟨d,hd⟩ := exists_adelicPoint_of_fixed (x.val ≫ q)
    ((invariant_iff_fixed hq x.val).mp x.property)
  let f := (Algebra.ofId K (E)).restrictScalars F
  have he : P.modelPoint x π ≫ q = ringTestMap F f ≫ ringTestMap F π ≫ d := by
    change (ringTestMap F (modelProjection π) ≫ x.val) ≫ q = _
    rw [Category.assoc, ← hd, ← Category.assoc, ← Category.assoc (ringTestMap F f)]
    change (ringTestMap F (modelProjection π) ≫
      ringTestMap F (Algebra.TensorProduct.includeRight : 𝔸[F] →ₐ[F] GeomAdeles F)) ≫ d = _
    rw [← ringTestMap_comp, ← ringTestMap_comp]
    congr 2
  obtain ⟨J,j,e,hJ,hj,hje⟩ := descend_conjugate P.reductive P.connected P.closedA hq
    (P.modelPoint x π) (ringTestMap F π ≫ d) he
  refine ⟨⟨J,j,hJ,hj,e,hje,?_⟩⟩
  have := hJ.isAffineHom
  have : IsAffine J.X.left := isAffine_of_isAffineHom J.X.hom
  have := (P.reductive.isReductive.baseChange b).isAffineHom
  have : IsAffine ((GroupScheme.baseChange b).obj P.H).X.left :=
    isAffine_of_isAffineHom ((GroupScheme.baseChange b).obj P.H).X.hom
  apply Subgroup.ext
  intro y
  rw [mem_model j hj _ e hje]
  let σ := Algebra.TensorProduct.comm F L K
  let z := Lie.affineMap P.H ((Algebra.TensorProduct.map (AlgHom.id L L) π).restrictScalars F) x.val
  change _ ↔ z * Lie.affineMap P.H Algebra.TensorProduct.includeRight y * z⁻¹ ∈
    (P.A.affinePointsTarget P.a (CommAlgCat.of F (L ⊗[F] K))).range
  rw [← mem_after_map P.closedA σ.toAlgHom σ.injective, map_mul, map_mul, map_inv,
    modelPoint, modelProjection, Lie.affineMap_comp,
    ← Lie.affineMap_comp P.H Algebra.TensorProduct.includeRight σ.toAlgHom y]
  rfl

end Model

end Langlands.Stabilization.TwistedElliptic.AdelicPair
