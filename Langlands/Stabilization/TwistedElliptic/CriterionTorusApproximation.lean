import Langlands.GroupScheme.Rational.NumberFieldSkewValueApproximation
import Langlands.GroupScheme.Lie.OpenMaximalTorusLieCentralizer
import Langlands.GroupScheme.Lie.ElementCentralizerFieldBaseChange
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeReflection
import Langlands.GroupScheme.Torus.MaximalAmbient
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.Reductive.FieldExtensionProof
import Langlands.Global.AdelicSpaceLocalFields
import Langlands.AlgebraicGeometry.PointTopology.CompleteFieldWeilRestrictionTopology

/-! # Simultaneous approximation of maximal tori -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry NumberField Limits
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global

set_option backward.isDefEq.respectTransparency false

section Local

variable {F : Type u} [Field F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {n : ℕ} (c : Lie.FiniteCoordinates G n)

private def vector (v : Fin n → F) : lieKernel G F :=
  ((c.equiv (.of (CommRingCat.of F) F)).symm v).toMul

set_option maxHeartbeats 800000 in
omit [CharZero F] in
private theorem open_vectors (hG : IsConnectedReductive G)
    {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K] [Algebra F K]
    {S : CommGroupScheme (Spec (CommRingCat.of K))}
    {s : S.toGrp ⟶ (GroupScheme.baseChange (algebraBaseMap F K)).obj G}
    (hs : IsMaximalTorus s) :
    ∃ U : Set (Fin n → K), IsOpen U ∧ U.Nonempty ∧ ∀ v : Fin n → F,
      (fun j => algebraMap F K (v j)) ∈ U →
      ∀ (C : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom C.X.hom] [Smooth C.X.hom]
        (i : C ⟶ G), IsClosedSubgroup i → (Lie.elementCentralizer G (vector c v)).IsRepresentedBy i →
        ∃ (z : (GroupScheme.baseChange (algebraBaseMap F K)).obj (identityComponent C) ≅ S.toGrp)
          (g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G)),
          (GroupScheme.baseChange (algebraBaseMap F K)).map (identityComponentι C ≫ i) =
            z.hom ≫ s ≫ (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso g).hom := by
  have := hG.smooth
  let b := algebraBaseMap F K
  let B := GroupScheme.baseChange b
  let H := B.obj G
  let : IsAffineHom H.X.hom := inferInstanceAs (IsAffineHom (pullback.snd G.X.hom b))
  let cH := c.baseChange F K
  obtain ⟨U,hU,hUn,hcentral⟩ := Lie.exists_open_identityComponent_elementCentralizer_conjugate
    cH s (connectedReductiveFieldExtensionStatement F K G hG) hs
  refine ⟨U,hU,hUn,fun v hv C _ _ i hi hrep => ?_⟩
  let vK := fun j => algebraMap F K (v j)
  let X := vector c v
  let Y := Lie.kernelFieldExtension (K := K) G X
  have hY : cH.equiv (.of (CommRingCat.of K) K) (Additive.ofMul Y) = vK := by
    change (c.baseChange F K).equiv (.of (CommRingCat.of K) K)
      (Additive.ofMul (Lie.kernelFieldExtension (K := K) G X)) = vK
    rw [Lie.FiniteCoordinates.baseChange_equiv_apply, Lie.kernelBaseChangeLinearEquiv_ofMul,
      Lie.kernelFieldExtension, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply]
    have hc := c.naturality (CommAlgCat.ofHom (Algebra.ofId F K)) (Additive.ofMul X)
    change c.equiv (.of (CommRingCat.of F) K)
      (lieKernelMapLinear G (Algebra.ofId F K) (Additive.ofMul X)) = _ at hc
    change c.equiv (.of (CommRingCat.of F) K)
      (lieKernelMapLinear G (Algebra.ofId F K) (Additive.ofMul X)) = vK
    rw [hc]
    simp only [X, vector, ofMul_toMul, LinearEquiv.apply_symm_apply]
    rfl
  let : IsAffineHom (B.obj C).X.hom := inferInstanceAs (IsAffineHom (pullback.snd C.X.hom b))
  let : Smooth (B.obj C).X.hom := inferInstanceAs (Smooth (pullback.snd C.X.hom b))
  have hrepK : (Lie.elementCentralizer H
      ((cH.equiv (.of (CommRingCat.of K) K)).symm vK).toMul).IsRepresentedBy (B.map i) := by
    rw [← hY, LinearEquiv.symm_apply_apply, toMul_ofMul]
    change (Lie.elementCentralizer ((GroupScheme.baseChange (algebraBaseMap F K)).obj G)
      (Lie.kernelFieldExtension (K := K) G X)).IsRepresentedBy (B.map i)
    rw [Lie.elementCentralizer_fieldBaseChange (E := K) X]
    exact hrep.baseChange b
  obtain ⟨g,a,ha⟩ := hcentral vK hv (B.obj C) (B.map i) (hi.baseChange b) hrepK
  refine ⟨IdentityComponent.baseChangeIso C (algebraMap F K) ≪≫ a.symm, g, ?_⟩
  rw [← ha, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  change B.map (identityComponentι C ≫ i) =
    (IdentityComponent.baseChangeIso C (algebraMap F K)).hom ≫
      identityComponentι (B.obj C) ≫ B.map i
  rw [IdentityComponent.baseChangeIso_hom_identityComponentι_assoc, Functor.map_comp]

end Local

/-- Prescribe the local isomorphism classes of a maximal torus at all
infinite places and any finite set of finite places. -/
def SimultaneousTorusApproximationStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))},
    IsConnectedReductive G → ∀ (W : Finset (Global.FinitePlace F))
    (S : ∀ v : NumberField.InfinitePlace F, CommGroupScheme (Spec (CommRingCat.of v.Completion)))
    (s : ∀ v, (S v).toGrp ⟶ (GroupScheme.baseChange (algebraBaseMap F v.Completion)).obj G),
    (∀ v, IsMaximalTorus (s v)) →
    ∀ (R : ∀ v : W, CommGroupScheme (Spec (CommRingCat.of (FiniteCompletion F v.1))))
    (r : ∀ v, (R v).toGrp ⟶ (GroupScheme.baseChange (algebraBaseMap F (FiniteCompletion F v.1))).obj G),
    (∀ v, IsMaximalTorus (r v)) →
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ G), IsMaximalTorus t ∧
      (∀ v : NumberField.InfinitePlace F, Nonempty
        ((CommGroupScheme.baseChange (algebraBaseMap F v.Completion)).obj T ≅ S v)) ∧
      (∀ v : W, Nonempty ((CommGroupScheme.baseChange
        (algebraBaseMap F (FiniteCompletion F v.1))).obj T ≅ R v))

set_option maxHeartbeats 1200000 in
theorem simultaneousTorusApproximation : SimultaneousTorusApproximationStatement.{u} := by
  intro F _ _ G hG W S s hs R r hr
  let := hG.isAffineHom
  let := hG.smooth
  let c := Lie.finiteCoordinates G
  let (v : NumberField.InfinitePlace F) : NontriviallyNormedField v.Completion :=
    Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField v
  have (v : NumberField.InfinitePlace F) : CharZero v.Completion :=
    charZero_of_injective_ringHom (algebraMap F v.Completion).injective
  let (v : W) : NontriviallyNormedField (FiniteCompletion F v.1) :=
    AdelicSpaceLocalFields.normedField (𝓞 F) F v.1
  have (v : W) : CompleteSpace (FiniteCompletion F v.1) :=
    AdelicSpaceLocalFields.completeSpace (𝓞 F) F v.1
  have (v : W) : CharZero (FiniteCompletion F v.1) :=
    charZero_of_injective_ringHom (algebraMap F (FiniteCompletion F v.1)).injective
  choose U hU hUn hu using fun v : NumberField.InfinitePlace F =>
    open_vectors c hG (K := v.Completion) (S := S v) (s := s v) (hs v)
  choose V hV hVn hv using fun v : W =>
    open_vectors c hG (K := FiniteCompletion F v.1) (S := R v) (s := r v) (hr v)
  obtain ⟨x,hx,hy⟩ := exists_numberField_vector_mem_open W U V hU hV hUn hVn
  obtain ⟨C,i,hrep,hi⟩ := Lie.elementCentralizer_isClosedRepresentable G (vector c x)
  let : IsAffineHom C.X.hom := hi.isAffineHom
  let : LocallyOfFiniteType C.X.hom := by
    have : IsClosedImmersion i.hom.hom.left := hi
    rw [← Over.w i.hom.hom]
    infer_instance
  let : Smooth C.X.hom := affineCartierSmooth F C inferInstance inferInstance
  obtain ⟨v⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
  obtain ⟨z,g,hg⟩ := hu v x (hx v) C i hi hrep
  have hT := IsTorus.of_baseChange (K := v.Completion) (T := identityComponent C)
    (IsTorus.of_iso z (hs v).1)
  let T : CommGroupScheme (Spec (CommRingCat.of F)) :=
    { identityComponent C with comm := hT.isCommMonObj }
  let t := identityComponentι C ≫ i
  have ht : IsClosedSubgroup t := (IdentityComponent.isClosedSubgroup_identityComponentι C).comp hi
  refine ⟨T,t,?_,?_,?_⟩
  · apply IsMaximalTorus.of_baseChange (K := v.Completion) ht
    let b := algebraBaseMap F v.Completion
    let TK := (CommGroupScheme.baseChange b).obj T
    change IsMaximalTorus (T := TK) ((GroupScheme.baseChange b).map (identityComponentι C ≫ i))
    rw [hg]
    exact IsMaximalTorus.iso_comp (T' := TK) z ((hs v).comp_iso _)
  · intro a
    obtain ⟨e,_,_⟩ := hu a x (hx a) C i hi hrep
    exact ⟨CommGroupScheme.isoOfGroupIso e⟩
  · intro a
    obtain ⟨e,_,_⟩ := hv a x (hy a) C i hi hrep
    exact ⟨CommGroupScheme.isoOfGroupIso e⟩

end Langlands.Stabilization.TwistedElliptic
