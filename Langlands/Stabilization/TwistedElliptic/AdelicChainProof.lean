import Langlands.Stabilization.TwistedElliptic.AdelicTransportSteps
import Langlands.Stabilization.TwistedElliptic.AdelicCosetComparisonProof

/-! # Chains of representatives of the connected adelic model -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing TensorProduct

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Global.GeometricLocalTensor Adelic
open Langlands.AlgebraicGeometry.PointTopology

universe u

namespace AdelicPair

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type u} [Field F] [NumberField F] {Y : Over (Spec (CommRingCat.of F))}

/-- The local tensor has the completion on the left, while the geometric adeles
have the adele ring on the right. -/
private def switch (F : Type u) [Field F] [NumberField F] :
    ringTest F (𝔸[F] ⊗[F] AlgebraicClosure F) ≅ geomAdelicSpec F where
  hom := ringTestMap F (Algebra.TensorProduct.comm F (AlgebraicClosure F) 𝔸[F]).toAlgHom
  inv := ringTestMap F (Algebra.TensorProduct.comm F (AlgebraicClosure F) 𝔸[F]).symm.toAlgHom
  hom_inv_id := by rw [← ringTestMap_comp, AlgEquiv.comp_symm, ringTestMap_id]
  inv_hom_id := by
    rw [← ringTestMap_comp, AlgEquiv.symm_comp, ringTestMap_id]
    rfl

private def placeTest (v : Place F) : ringTest F (LocalTensor F v) ⟶ geomAdelicSpec F :=
  ringTestMap F (project v) ≫ (switch F).hom

private theorem ext_place [_root_.AlgebraicGeometry.IsSeparated Y.hom]
    {x y : geomAdelicSpec F ⟶ Y} (h : ∀ v, placeTest v ≫ x = placeTest v ≫ y) : x = y := by
  apply (cancel_epi (switch F).hom).mp
  apply ext_project
  intro v
  rw [← Category.assoc, ← Category.assoc]
  exact h v

private theorem replace_place [IsAffine Y.left] (v : Place F) (x y : geomAdelicSpec F ⟶ Y) :
    ∃ z : geomAdelicSpec F ⟶ Y, placeTest v ≫ z = placeTest v ≫ y ∧
      ∀ w ≠ v, placeTest w ≫ z = placeTest w ≫ x := by
  classical
  let t (w : Place F) := if w = v then placeTest w ≫ y else placeTest w ≫ x
  have ht : ∀ᶠ w in cofinite, t w = ringTestMap F (project w) ≫ (switch F).hom ≫ x := by
    filter_upwards [eventually_cofinite_ne v] with w hw
    simp only [t, ite_eq_right hw, placeTest, Category.assoc]
  obtain ⟨z, hz⟩ := patch ((switch F).hom ≫ x) t ht
  refine ⟨(switch F).inv ≫ z, ?_, ?_⟩
  · rw [placeTest, Category.assoc, Iso.hom_inv_id_assoc, hz]
    exact ite_eq_left rfl
  · intro w hw
    rw [placeTest, Category.assoc, Iso.hom_inv_id_assoc, hz]
    exact ite_eq_right hw

private theorem placeTest_scalar (v : Place F) :
    placeTest v ≫ scalarExtension F =
      ringTestMap F (Algebra.TensorProduct.includeLeft : placeCompletion F v →ₐ[F] LocalTensor F v) ≫
        ringTestMap F (adeleProjection F v) := by
  let e := (Algebra.TensorProduct.comm F (AlgebraicClosure F) 𝔸[F]).toAlgHom
  change (ringTestMap F (project v) ≫ ringTestMap F e) ≫
    ringTestMap F (Algebra.TensorProduct.includeRight : 𝔸[F] →ₐ[F] GeomAdeles F) = _
  simp only [← ringTestMap_comp]
  apply congrArg (ringTestMap F)
  exact AlgHom.ext fun _ => rfl

private theorem placeTest_sigma (v : Place F) (σ : Gal F) :
    placeTest v ≫ sigmaSpec σ =
      ringTestMap F (Algebra.TensorProduct.map (AlgHom.id F (placeCompletion F v)) σ.toAlgHom) ≫
        placeTest v := by
  let e := (Algebra.TensorProduct.comm F (AlgebraicClosure F) 𝔸[F]).toAlgHom
  change (ringTestMap F (project v) ≫ ringTestMap F e) ≫ ringTestMap F (sigma σ) =
    ringTestMap F (Algebra.TensorProduct.map (AlgHom.id F (placeCompletion F v)) σ.toAlgHom) ≫
      ringTestMap F (project v) ≫ ringTestMap F e
  simp only [← ringTestMap_comp]
  apply congrArg (ringTestMap F)
  exact Algebra.TensorProduct.ext' fun _ _ => rfl

/-- The open image of the adelic point map contains a point agreeing with `d`
at all but finitely many places. -/
private theorem cofinite_lift {X : Over (Spec (CommRingCat.of F))}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [_root_.AlgebraicGeometry.IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [_root_.AlgebraicGeometry.IsSeparated Y.hom]
    (p : X ⟶ Y) [Smooth p.left] [Surjective p.left] [GeometricallyConnected p.left]
    (a : adelicSpec F ⟶ X) (d : adelicSpec F ⟶ Y) :
    ∃ g : adelicSpec F ⟶ X, ∀ᶠ v : Place F in cofinite,
      ringTestMap F (adeleProjection F v) ≫ g ≫ p = ringTestMap F (adeleProjection F v) ≫ d := by
  obtain ⟨S, M, _, _, _, ⟨e⟩⟩ := numberFieldSpreadSeparatedExistence F ∅ X
  obtain ⟨T, N, _, _, _, ⟨f⟩⟩ := numberFieldSpreadSeparatedExistence F ∅ Y
  let := numberFieldSpreadAdelePointTopology F S.val M X e
  let := numberFieldSpreadAdelePointTopology F T.val N Y f
  have ho := (adelicSpreadSmoothOpen.2 F S.val T.val M N X Y e f p).isOpen_range
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := exists_eventually_eq_of_open F T.val N Y f _ ho ⟨_, a, rfl⟩ d
  exact ⟨g, hg⟩

variable {I G : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
    {i : I ⟶ G} {R : TorusResolution i} (P : AdelicPair R)

/-- For a point trivial at `v`, conjugation does not see the change at `v`. -/
private theorem away_eq_of_agree (x y : P.Rep) (v : Place F)
    (h : ∀ w ≠ v, placeTest w ≫ x.val = placeTest w ≫ y.val) :
    TraceDensity.away (P.stab x) v = TraceDensity.away (P.stab y) v := by
  have := P.reductive.isAffineHom
  apply Subgroup.ext
  intro g
  change (g ∈ P.stab x ∧ AdelicGroupPoints.atPlace F P.H v g = 1) ↔
    (g ∈ P.stab y ∧ AdelicGroupPoints.atPlace F P.H v g = 1)
  apply and_congr_left
  intro hg
  have he : placeTest v ≫ extend P.H g = 1 := by
    change ringTestMap F (adeleProjection F v) ≫ g = 1 at hg
    change placeTest v ≫ scalarExtension F ≫ g = 1
    rw [← Category.assoc, placeTest_scalar, Category.assoc, hg, MonObj.comp_one]
  have hc : x.val * extend P.H g * x.val⁻¹ = y.val * extend P.H g * y.val⁻¹ := by
    apply ext_place (Y := P.H.X)
    intro w
    simp only [MonObj.comp_mul, GrpObj.comp_inv]
    by_cases hw : w = v
    · subst w
      rw [he, mul_one, mul_one, mul_inv_cancel, mul_inv_cancel]
    · rw [h w hw]
  rw [mem_stab, mem_stab, hc]

variable (p : P.H.X ⟶ Y)
    (hp : ∀ (U : Over (Spec (CommRingCat.of F))) (g h : U ⟶ P.H.X),
      g ≫ p = h ≫ p ↔ g⁻¹ * h ∈ (SubgroupFunctor.range P.a).carrier U)

include hp in
/-- Inversion converts the given left cosets into the right cosets of `p`. -/
private theorem invariant_iff_quotient (x : WidePoints P.H) :
    P.Invariant x ↔ ∀ σ : Gal F, sigmaSpec σ ≫ x⁻¹ ≫ p = x⁻¹ ≫ p := by
  unfold Invariant
  apply forall_congr'
  intro σ
  rw [← Category.assoc, GrpObj.comp_inv, eq_comm, hp, inv_inv]
  rfl

variable [_root_.AlgebraicGeometry.IsSeparated Y.hom]

include hp in
/-- Patching two representatives at a single place preserves invariance. -/
private theorem replace_rep (x : P.Rep) (g : AdelicGroupPoints F P.H) (v : Place F) :
    ∃ z : P.Rep, placeTest v ≫ z.val = placeTest v ≫ extend P.H g ∧
      ∀ w ≠ v, placeTest w ≫ z.val = placeTest w ≫ x.val := by
  have := P.reductive.isAffineHom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  obtain ⟨z, hv, ho⟩ := replace_place (Y := P.H.X) v x.val (extend P.H g)
  refine ⟨⟨z, (invariant_iff_quotient P p hp z).mpr ?_⟩, hv, ho⟩
  intro σ
  apply ext_place
  intro w
  have aux (y : WidePoints P.H) (hy : P.Invariant y) (hw : placeTest w ≫ z = placeTest w ≫ y) :
      placeTest w ≫ sigmaSpec σ ≫ z⁻¹ ≫ p = placeTest w ≫ z⁻¹ ≫ p := by
    have he : placeTest w ≫ z⁻¹ ≫ p = placeTest w ≫ y⁻¹ ≫ p := by
      rw [← Category.assoc, ← Category.assoc, GrpObj.comp_inv, GrpObj.comp_inv, hw]
    rw [← Category.assoc, placeTest_sigma, Category.assoc, he,
      ← Category.assoc, ← placeTest_sigma, Category.assoc,
      (invariant_iff_quotient P p hp y).mp hy σ]
  by_cases e : w = v
  · subst w
    refine aux (extend P.H g) ?_ hv
    intro τ
    rw [action_extend, mul_inv_cancel]
    exact Subgroup.one_mem _
  · exact aux x.val x.property (ho w e)

include hp in
/-- Matching an adelic translate in the quotient away from a finite set
suffices. Remove a place by patching in the translate at that place. -/
private theorem chain_of_match (x₀ : P.Rep) (h₀ : x₀.val = 1) (g : AdelicGroupPoints F P.H)
    (s : Finset (Place F)) (x : P.Rep)
    (hx : ∀ v ∉ s, placeTest v ≫ x.val⁻¹ ≫ p = placeTest v ≫ (extend P.H g)⁻¹ ≫ p) :
    Relation.EqvGen P.Step x₀ x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    refine .rel _ _ (Or.inl ⟨g, ?_⟩)
    rw [h₀, one_mul]
    have he : x.val⁻¹ ≫ p = (extend P.H g)⁻¹ ≫ p := ext_place fun v => hx v (by simp)
    rw [hp, inv_inv] at he
    exact he
  | @insert v s _ ih =>
    obtain ⟨z, hv, ho⟩ := replace_rep P p hp x g v
    refine .trans _ z _ (ih z ?_) (.rel _ _ (Or.inr ⟨v, away_eq_of_agree P z x v ho⟩))
    intro w hw
    by_cases e : w = v
    · subst w
      rw [← Category.assoc, ← Category.assoc, GrpObj.comp_inv, GrpObj.comp_inv, hv]
    · have he := hx w (by simp [e, hw])
      rw [← Category.assoc, GrpObj.comp_inv, ho w e, ← GrpObj.comp_inv, Category.assoc, he]

include hp in
private theorem chain_of_quotient [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [Smooth p.left] [Surjective p.left] [GeometricallyConnected p.left]
    (x₀ x : P.Rep) (h₀ : x₀.val = 1) : Relation.EqvGen P.Step x₀ x := by
  have := P.reductive.smooth
  have := P.reductive.isAffineHom
  obtain ⟨d, hd⟩ := exists_adelicPoint_of_fixed (x.val⁻¹ ≫ p)
    ((invariant_iff_quotient P p hp x.val).mp x.property)
  obtain ⟨a, ha⟩ := cofinite_lift p 1 d
  let g : AdelicGroupPoints F P.H := a⁻¹
  have hg : (extend P.H g)⁻¹ = scalarExtension F ≫ a := by
    change (scalarExtension F ≫ a⁻¹)⁻¹ = _
    rw [GrpObj.comp_inv, inv_inv]
  classical
  have hf := eventually_cofinite.mp ha
  refine chain_of_match P p hp x₀ h₀ g hf.toFinset x ?_
  intro v hv
  have he : ringTestMap F (adeleProjection F v) ≫ a ≫ p =
      ringTestMap F (adeleProjection F v) ≫ d := by simpa using hv
  rw [hg, ← hd, Category.assoc (scalarExtension F), ← Category.assoc, ← Category.assoc,
    placeTest_scalar, Category.assoc, Category.assoc, he]

end AdelicPair

/-- Every representative of the connected model is joined to the identity by
an adelic translation of its coset and finitely many one-place changes. -/
theorem adelicChain : AdelicChainStatement.{u} := by
  intro F _ _ I G _ _ i R P x₀ x h₀
  have := P.reductive.smooth
  have := P.reductive.isAffineHom
  have := P.connected.smooth
  have := P.connected.isAffineHom
  have := P.connected.connectedSpace
  have : GeometricallyConnected P.A.X.hom := P.A.geometricallyConnected_of_connected
  obtain ⟨Y, p, hsep, hft, hqc, hsm, hs, _, hp⟩ :=
    smoothSubgroupQuotientExistence F P.H P.A P.a P.closedA P.connected.smooth
  have hconn : GeometricallyConnected p.left := by
    have : Mono P.a.hom.hom := P.closedA.mono_overHom
    have hpb := (QuotientCell.multiplication_isPullback P.a (𝟙 P.H.X) p hp).map
      (Over.forget (Spec (CommRingCat.of F)))
    change IsPullback (QuotientCell.multiplication P.a (𝟙 P.H.X)).left
      (fst P.H.X P.A.X).left p.left ((𝟙 _) ≫ p).left at hpb
    simp only [Category.id_comp] at hpb
    have hfst : GeometricallyConnected (fst P.H.X P.A.X).left := by
      change GeometricallyConnected (pullback.fst P.H.X.hom P.A.X.hom)
      infer_instance
    have : MorphismProperty.DescendsAlong
        (@GeometricallyConnected : MorphismProperty Scheme.{u}) @Surjective :=
      GeometricallyConnected.descendsAlong_surjective
    exact MorphismProperty.of_isPullback_of_descendsAlong
      (P := @GeometricallyConnected) (Q := @Surjective) hpb.flip hs hfst
  exact P.chain_of_quotient p hp x₀ x h₀

end Langlands.Stabilization.TwistedElliptic
