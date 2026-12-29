import Langlands.Stabilization.TwistedElliptic.AdelicEndpointReductionProof
import Langlands.Stabilization.TwistedElliptic.HomogeneousMeasureInputs
import Langlands.Stabilization.TwistedElliptic.GeomAdelicDescent
import Langlands.GroupScheme.HomogeneousQuotientProof
import Langlands.GroupScheme.HomogeneousQuotientSchemeAction
import Langlands.GroupScheme.HomogeneousQuotientAffineDescent
import Langlands.GroupScheme.HomogeneousQuotientAffineOfGeometricallyReductive
import Langlands.GroupScheme.Reductive.IndependentGeometricReductivityProof
import Langlands.GroupScheme.Reductive.GeometricReductivityShift
import Langlands.GroupScheme.Reductive.ToPseudoReductive
import Langlands.GroupScheme.Absolute.AlgebraicClosureBaseChange
import Langlands.GroupScheme.GeometricConnectedness
import Langlands.AlgebraicGeometry.GeometricallyConnectedDescent
import Langlands.AlgebraicGeometry.PointTopology.AffineGroupProofs
import Langlands.AlgebraicGeometry.PointTopology.PointSecondCountabilityProof
import Langlands.Global.AdelesSecondCountable
import Langlands.Global.AdelicSpreadAffineTopologyProof
import Langlands.Global.AdelicSpreadExistenceProof
import Langlands.Global.AdelicSpreadSmoothOpenProof

/-! # Countable orbit covers in connected enlargements -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic
open GroupScheme.HomogeneousQuotientFromEmbedding
open Langlands.AlgebraicGeometry.PointTopology

universe u

namespace OrbitCountability

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open EndpointGeometry (relation)

section Relation

variable {S : Scheme.{u}} {A H : GroupScheme S} {i : A ⟶ H} (Q : HomogeneousQuotient i)

theorem lift_relation {T : Over S} (h : T ⟶ H.X) (d : T ⟶ Q.scheme) :
    lift h d ≫ relation Q = lift (Q.action.act h d) d := by
  simp only [relation, comp_lift, lift_snd, SchemeAction.act]

variable {Z : Over S} (x y : Z ⟶ H.X)

/-- The transporter of the cosets of `y` and `x` consists of the elements `x a y⁻¹`. -/
def transporter : Z ⊗ A.X ⟶ H.X ⊗ Q.scheme :=
  lift ((fst Z A.X ≫ x) * (snd Z A.X ≫ i.hom.hom) * (fst Z A.X ≫ y)⁻¹)
    (fst Z A.X ≫ y ≫ Q.projection)

theorem comp_transporter {T : Over S} (m : T ⟶ Z ⊗ A.X) :
    m ≫ transporter Q x y =
      lift (((m ≫ fst Z A.X) ≫ x) * ((m ≫ snd Z A.X) ≫ i.hom.hom) *
        ((m ≫ fst Z A.X) ≫ y)⁻¹) ((m ≫ fst Z A.X) ≫ y ≫ Q.projection) := by
  simp only [transporter, comp_lift, MonObj.comp_mul, GrpObj.comp_inv, Category.assoc]

/-- The action relation becomes projection from a product with the subgroup
when representatives for both cosets are supplied. -/
theorem transporter_pullback [Mono i.hom.hom] :
    IsPullback (transporter Q x y) (fst Z A.X) (relation Q)
      (lift (x ≫ Q.projection) (y ≫ Q.projection)) := by
  apply IsPullback.mk'
  · rw [transporter, lift_relation, comp_lift, ← Category.assoc (fst Z A.X) y,
      Q.action_act_lift, inv_mul_cancel_right, ← Category.assoc (fst Z A.X) x]
    refine congrArg (fun d => lift d ((fst Z A.X ≫ y) ≫ Q.projection)) ?_
    symm
    apply (Q.fibers _ _ _).mpr
    rw [inv_mul_cancel_left]
    exact SubgroupFunctor.mem_range.mpr ⟨snd Z A.X, rfl⟩
  · intro T m n he hz
    refine CartesianMonoidalCategory.hom_ext _ _ hz ?_
    apply (cancel_mono i.hom.hom).mp
    rw [comp_transporter, comp_transporter, hz] at he
    have h := congrArg (· ≫ fst H.X Q.scheme) he
    rw [lift_fst, lift_fst] at h
    exact mul_left_cancel (mul_right_cancel h)
  · intro T a b e
    let g := a ≫ fst H.X Q.scheme
    have es := congrArg (· ≫ snd Q.scheme Q.scheme) e
    simp only [Category.assoc, relation, lift_snd] at es
    have et := congrArg (· ≫ fst Q.scheme Q.scheme) e
    simp only [Category.assoc, relation, lift_fst] at et
    have ea : a = lift g ((b ≫ y) ≫ Q.projection) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact (lift_fst _ _).symm
      · rw [lift_snd, Category.assoc, es]
    have ef : (b ≫ x) ≫ Q.projection = (g * (b ≫ y)) ≫ Q.projection := by
      rw [Category.assoc, ← et, ea]
      exact (Q.action_act_lift g (b ≫ y))
    obtain ⟨t, ht⟩ := SubgroupFunctor.mem_range.mp ((Q.fibers _ _ _).mp ef)
    refine ⟨lift b t, ?_, lift_fst _ _⟩
    rw [comp_transporter, lift_fst, lift_snd, ht, mul_inv_cancel_left,
      mul_inv_cancel_right, ← Category.assoc b y]
    exact ea.symm

theorem relation_connected (hi : IsClosedSubgroup i) [GeometricallyConnected A.X.hom] :
    GeometricallyConnected (relation Q).left := by
  have := Q.surjective_projection
  have : Mono i.hom.hom := hi.mono_overHom
  have hp := (transporter_pullback Q (fst H.X H.X) (snd H.X H.X)).map (Over.forget S)
  simp only [Over.forget_obj, Over.forget_map] at hp
  have hs : Surjective (Q.projection ⊗ₘ Q.projection).left := by
    rw [Over.tensorHom_left]
    exact MorphismProperty.pullbackMap (P := @Surjective) inferInstance inferInstance
      (Over.w _).symm (Over.w _).symm
  have ht : Q.projection ⊗ₘ Q.projection =
      lift (fst H.X H.X ≫ Q.projection) (snd H.X H.X ≫ Q.projection) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [ht] at hs
  have : GeometricallyConnected (fst (H.X ⊗ H.X) A.X).left :=
    inferInstanceAs (GeometricallyConnected (pullback.fst (H.X ⊗ H.X).hom A.X.hom))
  exact Langlands.AlgebraicGeometry.geometricallyConnected_of_surjective_isPullback _ _ hp

end Relation

variable {F : Type u} [Field F] [NumberField F]
  {A H : GroupScheme (Spec (CommRingCat.of F))} {i : A ⟶ H}

omit [NumberField F] in
/-- The quotient is affine by geometric reductivity over the algebraic closure. -/
theorem affine (Q : HomogeneousQuotient i) (hA : IsConnectedReductive A)
    (hH : IsConnectedReductive H) : IsAffine Q.scheme.left := by
  let b := toAlgebraicClosure F
  have h := hA.baseChange_toAlgebraicClosure
  have := h.smooth
  have := h.isAffineHom
  have := hH.baseChange_toAlgebraicClosure.isAffineHom
  have : IsAffine ((GroupScheme.baseChange b).obj A).X.left :=
    isAffine_of_isAffineHom ((GroupScheme.baseChange b).obj A).X.hom
  have : IsAffine ((GroupScheme.baseChange b).obj H).X.left :=
    isAffine_of_isAffineHom ((GroupScheme.baseChange b).obj H).X.hom
  have hgeom := isGeometricallyReductive_of_statement
    IndependentHaboush.reductiveGeometricReductivity h.isPseudoReductive
  exact Q.isAffine_of_fieldExtension (K := AlgebraicClosure F) (Q.baseChange b)
    ((Q.baseChange b).isAffine_of_geometricallyReductive hgeom)

/-- Smooth maps with geometrically connected fibres have open image on adelic
points, in the coordinate topology for affine schemes. -/
theorem open_range {X Y : Over (Spec (CommRingCat.of F))}
    [IsAffine X.left] [IsAffine Y.left]
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] (p : X ⟶ Y)
    [Smooth p.left] [GeometricallyConnected p.left] :
    IsOpen (Set.range (α := RingPoint F Y (Adeles F))
      (fun x : RingPoint F X (Adeles F) => x ≫ p)) := by
  obtain ⟨S, X', hX, hXc, ⟨e⟩⟩ := numberFieldSpreadExistence F ∅ X
  obtain ⟨T, Y', hY, hYc, ⟨e'⟩⟩ := numberFieldSpreadExistence F ∅ Y
  have hopen := adelicSpreadSmoothOpen.2 F S.val T.val X' Y' X Y e e' p
  rw [numberFieldSpreadAffineTopology F S.val X' X e,
    numberFieldSpreadAffineTopology F T.val Y' Y e'] at hopen
  exact hopen.isOpen_range

/-- Each orbit is a slice of the image of the action relation. -/
theorem orbit_open (Q : HomogeneousQuotient i) (hi : IsClosedSubgroup i)
    [IsAffine Q.scheme.left] [IsAffine H.X.left] [GeometricallyConnected A.X.hom]
    (d : RingPoint F Q.scheme (Adeles F)) :
    IsOpen {e : RingPoint F Q.scheme (Adeles F) | ∃ g : AdelicGroupPoints F H,
      Q.action.act g d = e} := by
  have := Q.locallyOfFiniteType
  have : Smooth (relation Q).left := Q.smooth_action_relation
  have := relation_connected Q hi
  have : IsAffine (H.X ⊗ Q.scheme).left := tensor_isAffine F H.X Q.scheme
  have : IsAffine (Q.scheme ⊗ Q.scheme).left := tensor_isAffine F Q.scheme Q.scheme
  have : LocallyOfFiniteType (snd Q.scheme Q.scheme).left :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd Q.scheme.hom Q.scheme.hom))
  have : LocallyOfFiniteType (Q.scheme ⊗ Q.scheme).hom := by
    rw [← (snd Q.scheme Q.scheme).w]; infer_instance
  have : LocallyOfFiniteType (H.X ⊗ Q.scheme).hom := by
    rw [← (relation Q).w]; infer_instance
  have hc : Continuous (X := RingPoint F Q.scheme (Adeles F))
      (Y := RingPoint F Q.scheme (Adeles F) × RingPoint F Q.scheme (Adeles F))
      (fun e => (e, d)) := continuous_id.prodMk continuous_const
  have hp := continuous_affineSchemePointPair F (Adeles F) Q.scheme Q.scheme
  have ho := ((open_range (relation Q)).preimage hp).preimage hc
  convert ho using 1
  apply Set.ext
  intro e
  change (∃ g : AdelicGroupPoints F H, Q.action.act g d = e) ↔
    ∃ a : RingPoint F (H.X ⊗ Q.scheme) (Adeles F), a ≫ relation Q = lift e d
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨lift g d, lift_relation Q g d⟩
  · rintro ⟨a, ha⟩
    have es := congrArg (· ≫ snd Q.scheme Q.scheme) ha
    have et := congrArg (· ≫ fst Q.scheme Q.scheme) ha
    simp only [relation, Category.assoc, lift_snd] at es
    simp only [relation, Category.assoc, lift_fst] at et
    refine ⟨a ≫ fst H.X Q.scheme, ?_⟩
    rw [← es, SchemeAction.act, ← comp_lift, lift_fst_snd, Category.comp_id, et]

/-- An arbitrary family of adelic points is covered by the orbits of a countable
subfamily. In particular one need not lift every point of the scheme quotient. -/
theorem countable_subfamily (Q : HomogeneousQuotient i) (hi : IsClosedSubgroup i)
    (hA : IsConnectedReductive A) (hH : IsConnectedReductive H)
    {J : Type u} (d : J → RingPoint F Q.scheme (Adeles F)) :
    ∃ s : Set J, s.Countable ∧ ∀ y, ∃ x ∈ s, ∃ g : AdelicGroupPoints F H,
      Q.action.act g (d x) = d y := by
  have := hA.smooth
  have := hA.isAffineHom
  have := hA.connectedSpace
  have : GeometricallyConnected A.X.hom := A.geometricallyConnected_of_connected
  have := hH.isAffineHom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have := affine Q hA hH
  have := Q.locallyOfFiniteType
  have := adeles_secondCountableTopology F
  have : SecondCountableTopology (RingPoint F Q.scheme (Adeles F)) :=
    affineSchemePointSecondCountability F (Adeles F) Q.scheme
  let U (x : J) : Set (RingPoint F Q.scheme (Adeles F)) :=
    {e | ∃ g : AdelicGroupPoints F H, Q.action.act g (d x) = e}
  obtain ⟨s, hs, hsu⟩ := TopologicalSpace.isOpen_iUnion_countable U
    (fun x => orbit_open Q hi (d x))
  refine ⟨s, hs, fun y => ?_⟩
  have hy : d y ∈ ⋃ x ∈ s, U x := by
    rw [hsu]
    exact Set.mem_iUnion.mpr ⟨y, 1, Q.action.act_one (d y)⟩
  obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.mp hy
  exact ⟨x, hx, hxy⟩

end OrbitCountability

namespace AdelicPair

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
  {i : I ⟶ G} {R : TorusResolution i} {P : AdelicPair R}

/-- Inversion sends `A x` to the point represented by `x⁻¹ A` in the quotient scheme.
The representative condition ensures descent to the adeles. -/
theorem exists_inverse_coset (Q : HomogeneousQuotient P.a) (x : P.Rep) :
    ∃ d : adelicSpec F ⟶ Q.scheme, scalarExtension F ≫ d = x.val⁻¹ ≫ Q.projection := by
  apply exists_adelicPoint_of_fixed
  intro σ
  rw [← Category.assoc, GrpObj.comp_inv]
  symm
  apply (Q.fibers _ _ _).mpr
  rw [inv_inv]
  exact x.property σ

/-- Left translation of inverse cosets gives right translation by the inverse
adelic element on the original cosets. -/
theorem translate_inverse_coset (Q : HomogeneousQuotient P.a) (x y : P.Rep)
    (d e : adelicSpec F ⟶ Q.scheme)
    (hx : scalarExtension F ≫ d = x.val⁻¹ ≫ Q.projection)
    (hy : scalarExtension F ≫ e = y.val⁻¹ ≫ Q.projection)
    (g : AdelicGroupPoints F P.H) (hg : Q.action.act g d = e) :
    Quotient.mk (QuotientGroup.rightRel (wideMap P.a).range) y.val =
      Quotient.mk _ (x.val * extend P.H (g⁻¹)) := by
  have he : (x.val * extend P.H (g⁻¹))⁻¹ ≫ Q.projection = y.val⁻¹ ≫ Q.projection := by
    rw [← hy, ← hg, SchemeAction.naturality, hx, Q.action_act_lift,
      mul_inv_rev, map_inv, inv_inv, show extend P.H g = scalarExtension F ≫ g from rfl]
  have hm := (Q.fibers _ _ _).mp he
  rw [inv_inv] at hm
  rw [Quotient.eq, QuotientGroup.rightRel_apply]
  exact hm

/-- Countable orbit cover for any connected enlargement. -/
theorem countable_orbit_cover (P : AdelicPair R) :
    ∃ s : Set P.Rep, s.Countable ∧
      ∀ z : P.Fixed, ∃ x ∈ s, ∃ g : AdelicGroupPoints F P.H,
        z.val = Quotient.mk _ (x.val * extend P.H g) := by
  have := P.reductive.smooth
  have := P.reductive.isAffineHom
  obtain ⟨Y, p, hsep, hft, hqc, hsm, hs, hpqc, hf⟩ :=
    smoothSubgroupQuotientExistence F P.H P.A P.a P.closedA P.connected.smooth
  let Q : HomogeneousQuotient P.a := ⟨Y, p, hsep, hft, hqc, hsm, hs, hpqc, hf⟩
  choose d hd using fun x : P.Rep => exists_inverse_coset Q x
  obtain ⟨s, hs, hcover⟩ := OrbitCountability.countable_subfamily Q P.closedA P.connected
    P.reductive (J := P.Rep) (fun x => d x)
  refine ⟨s, hs, fun z => ?_⟩
  obtain ⟨y, hy⟩ := Quotient.exists_rep z.val
  let r : P.Rep := ⟨y, z.property y hy⟩
  obtain ⟨x, hx, g, hg⟩ := hcover r
  exact ⟨x, hx, g⁻¹, hy.symm.trans (translate_inverse_coset Q x r _ _ (hd x) (hd r) g hg)⟩

end AdelicPair

/-- The fixed geometric adelic cosets in a connected enlargement have a countable
cover by orbits of the enlarged adelic group. -/
theorem orbitCountability : OrbitCountabilityStatement.{u} := by
  intro F _ _ G hG θ p _ R P
  exact P.countable_orbit_cover

end Langlands.Stabilization.TwistedElliptic
