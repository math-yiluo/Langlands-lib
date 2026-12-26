import Langlands.Stabilization.TwistedElliptic.InnerStabilizerClosed
import Langlands.GroupScheme.AffinePointFiniteCoordinates
import Langlands.AlgebraicGeometry.PointTopology.AffineSchemeMapProofs

/-! # Proof that the adelic stabilizer in the inner model is closed -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology TensorProduct
open scoped CategoryTheory.MonObj RestrictedProduct

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic
open Langlands.AlgebraicGeometry.PointTopology

universe u

section TensorZero

variable {F K T A X : Type*} [Field F] [CommRing K] [Algebra F K]
  [CommRing T] [Algebra F T] [CommRing A] [Algebra F A]
  [TopologicalSpace A] [T1Space A] [TopologicalSpace X]

/-- If a family of algebra maps `ev g : T → A` depends continuously on `g`
pointwise, then for every `t : K ⊗ T` the locus where `id ⊗ ev g` kills `t`
is closed. One expands `t` in a basis of `K` over the field `F`. -/
theorem isClosed_setOf_tensorMap_eq_zero (ev : X → T →ₐ[F] A)
    (hev : ∀ m, Continuous fun g => ev g m) (t : K ⊗[F] T) :
    IsClosed {g | Algebra.TensorProduct.map (AlgHom.id K K) (ev g) t = 0} := by
  classical
  let b := Module.Basis.ofVectorSpace F K
  have key : ∀ g, TensorProduct.equivFinsuppOfBasisLeft b
      (Algebra.TensorProduct.map (AlgHom.id K K) (ev g) t) =
        Finsupp.mapRange (ev g) (map_zero _) (TensorProduct.equivFinsuppOfBasisLeft b t) := by
    intro g
    induction t using TensorProduct.inductionOn with
    | tmul k m =>
      ext i
      simp [map_smul]
    | add t₁ t₂ h₁ h₂ =>
      simp only [map_add, h₁, h₂]
      exact (Finsupp.mapRange_add (map_add (ev g)) _ _).symm
  have hset : {g | Algebra.TensorProduct.map (AlgHom.id K K) (ev g) t = 0} =
      ⋂ i, {g | ev g (TensorProduct.equivFinsuppOfBasisLeft b t i) = 0} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [← (TensorProduct.equivFinsuppOfBasisLeft b).map_eq_zero_iff, key, Finsupp.ext_iff]
    simp
  rw [hset]
  exact isClosed_iInter fun i => isClosed_singleton.preimage (hev _)

end TensorZero

section Range

variable {F : Type u} [Field F]

/-- A point lies in the image of a closed subgroup exactly when it kills the
ideal of that closed subgroup. -/
theorem mem_range_affinePointsTarget_iff
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine H.X.left]
    (f : G ⟶ H) [IsClosedImmersion f.hom.hom.left] (A : CommAlgCat.{u} (CommRingCat.of F))
    (y : H.affinePoints A) :
    y ∈ (G.affinePointsTarget f A).range ↔
      ∀ a ∈ RingHom.ker f.hom.hom.left.appTop.hom, H.affinePointEvaluation A y a = 0 := by
  constructor
  · rintro ⟨x, rfl⟩ a ha
    rw [affinePointsTarget_apply, affinePointEvaluation_postcomp]
    rw [RingHom.mem_ker] at ha
    rw [show f.hom.hom.left.appTop a = 0 from ha, map_zero]
  · intro hy
    have hs : Function.Surjective (affineCoordinatePullback F f.hom.hom) :=
      (IsClosedImmersion.isAffine_surjective_of_isAffine f.hom.hom.left).2
    let p := affineSchemePointEquiv F H.X A y
    have hk : RingHom.ker (affineCoordinatePullback F f.hom.hom).toRingHom ≤
        RingHom.ker p.toAlgHom.toRingHom := by
      intro a ha
      have := hy a ha
      rw [RingHom.mem_ker]
      simpa [p, H.affineSchemePointEquiv_evaluation] using this
    let x : RingPoint F G.X A := (affineSchemePointEquiv F G.X A).symm (AlgPoint.ofAlgHom
      ((affineCoordinatePullback F f.hom.hom).liftOfSurjective hs p.toAlgHom hk))
    refine ⟨(x : G.affinePoints A), ?_⟩
    apply (affineSchemePointEquiv F H.X A).injective
    change affineSchemePointEquiv F H.X A (x ≫ f.hom.hom) = p
    rw [affineSchemePointEquiv_natural, Equiv.apply_symm_apply]
    apply AlgPoint.algHomEquiv.symm.injective
    ext a
    exact AlgHom.liftOfSurjective_apply _ hs p.toAlgHom hk a

end Range

section Universal

open NumberField

variable {F : Type u} [Field F] [NumberField F]
  (B : GroupScheme (Spec (CommRingCat.of F))) [IsAffine B.X.left]

/-- Evaluation of global functions at all adelic points at once, with values in
the continuous adele-valued functions on the adelic points. -/
def universalAlg : AffineCoordinateRing F B.X →ₐ[F]
    C(AdelicGroupPoints F B, AdeleRing (𝓞 F) F) where
  toFun a := ⟨fun g => B.affinePointEvaluation (CommAlgCat.of F (AdeleRing (𝓞 F) F)) g a,
    B.continuous_affinePointEvaluation (CommAlgCat.of F (AdeleRing (𝓞 F) F)) a⟩
  map_one' := by
    ext g; exact map_one (B.affinePointEvaluation (CommAlgCat.of F (AdeleRing (𝓞 F) F)) g)
  map_mul' a b := by
    ext g; exact map_mul (B.affinePointEvaluation (CommAlgCat.of F (AdeleRing (𝓞 F) F)) g) a b
  map_zero' := by
    ext g; exact map_zero (B.affinePointEvaluation (CommAlgCat.of F (AdeleRing (𝓞 F) F)) g)
  map_add' a b := by
    ext g; exact map_add (B.affinePointEvaluation (CommAlgCat.of F (AdeleRing (𝓞 F) F)) g) a b
  commutes' r := by
    ext g
    change B.affinePointEvaluation (CommAlgCat.of F (AdeleRing (𝓞 F) F)) g
      (algebraMap F (AffineCoordinateRing F B.X) r) = algebraMap F (AdeleRing (𝓞 F) F) r
    refine (B.affineSchemePointEquiv_evaluation _ g _).symm.trans ?_
    exact (affineSchemePointEquiv _ B.X _ g).toAlgHom.commutes r

/-- The universal adelic point, with coefficients in the continuous adele-valued
functions on the adelic points. -/
def universalPoint :
    Lie.AffinePoints B C(AdelicGroupPoints F B, AdeleRing (𝓞 F) F) :=
  (affineSchemePointEquiv F B.X C(AdelicGroupPoints F B, AdeleRing (𝓞 F) F)).symm
    (AlgPoint.ofAlgHom (universalAlg B))

theorem universalPoint_evaluation (a : AffineCoordinateRing F B.X) :
    B.affinePointEvaluation (CommAlgCat.of F C(AdelicGroupPoints F B, AdeleRing (𝓞 F) F))
      (universalPoint B) a = universalAlg B a := by
  refine (B.affineSchemePointEquiv_evaluation _ _ a).symm.trans ?_
  erw [Equiv.apply_symm_apply]
  rfl

/-- Evaluating the universal point at an adelic point `g` recovers `g`. -/
theorem universalPoint_specialize (g : AdelicGroupPoints F B) :
    Lie.affineMap B (ContinuousMap.evalAlgHom F (AdeleRing (𝓞 F) F) g) (universalPoint B) = g := by
  apply B.affinePointEvaluation_injective (CommAlgCat.of F (AdeleRing (𝓞 F) F))
  funext a
  change B.affinePointEvaluation _ (B.affinePointMap
    (CommAlgCat.ofHom (ContinuousMap.evalAlgHom F (AdeleRing (𝓞 F) F) g)) (universalPoint B)) a = _
  rw [affinePointEvaluation_map]
  exact congrArg (fun t => t g) (universalPoint_evaluation B a)

end Universal

section Wide

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L}

/-- The inner isomorphism applied to points over any algebra over the
algebraic closure. -/
def wideGen (Y : P.Inner D) (S : Type u) [CommRing S] [Algebra (AlgebraicClosure F) S]
    [Algebra F S] [IsScalarTower F (AlgebraicClosure F) S] :
    Lie.AffinePoints Y.B S →* Lie.AffinePoints P.H S :=
  let b := Lie.affineBaseChangeEquiv F (AlgebraicClosure F) Y.B S
  let h := Lie.affineBaseChangeEquiv F (AlgebraicClosure F) P.H S
  let f := (overClosure Y.B).affinePointsTarget Y.e.hom
    (CommAlgCat.of (AlgebraicClosure F) S)
  h.toMonoidHom.comp (f.comp b.symm.toMonoidHom)

theorem wide_eq_wideGen (Y : P.Inner D) : Y.wide = wideGen Y (GeomAdeles F) := rfl

/-- The inner isomorphism commutes with every change of coefficients over the
algebraic closure. -/
theorem wideGen_natural (Y : P.Inner D) {S S' : Type u} [CommRing S]
    [Algebra (AlgebraicClosure F) S] [Algebra F S] [IsScalarTower F (AlgebraicClosure F) S]
    [CommRing S'] [Algebra (AlgebraicClosure F) S'] [Algebra F S']
    [IsScalarTower F (AlgebraicClosure F) S']
    (φ : S →ₐ[AlgebraicClosure F] S') (y : Lie.AffinePoints Y.B S) :
    wideGen Y S' (Lie.affineMap Y.B (φ.restrictScalars F) y) =
      Lie.affineMap P.H (φ.restrictScalars F) (wideGen Y S y) := by
  obtain ⟨y', rfl⟩ := (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) Y.B S).surjective y
  simp only [wideGen, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [← Lie.affineBaseChangeEquiv_naturality, MulEquiv.symm_apply_apply,
    MulEquiv.symm_apply_apply, ← Lie.affineBaseChangeEquiv_naturality]
  congr 1

end Wide

open NumberField IsDedekindDomain in
/-- The adelic stabilizer in the inner model of an enlargement is closed. -/
theorem innerStabilizerClosed : InnerStabilizerClosedStatement.{u} := by
  intro F _ _ G θ L D q M R P Y x
  have := Y.reductive.isAffineHom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have := P.reductive.isAffineHom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have := P.connected.isAffineHom
  have : IsAffine P.I.X.left := isAffine_of_isAffineHom P.I.X.hom
  have : IsClosedImmersion P.i.hom.hom.left := P.closedI
  have : T2Space (InfiniteAdeleRing F) :=
    inferInstanceAs (T2Space ((v : NumberField.InfinitePlace F) → v.Completion))
  have : T2Space (FiniteAdeleRing (𝓞 F) F) :=
    inferInstanceAs (T2Space (Πʳ v : Global.FinitePlace F,
      [FiniteCompletion F v, v.adicCompletionIntegers F]))
  have : T2Space (AdeleRing (𝓞 F) F) :=
    inferInstanceAs (T2Space (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F))
  let X := AdelicGroupPoints F Y.B
  let T := C(X, AdeleRing (𝓞 F) F)
  let K := AlgebraicClosure F
  let c : AdeleRing (𝓞 F) F →ₐ[F] T :=
    { toFun := fun a => ContinuousMap.const X a
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let σ : X → (K ⊗[F] T →ₐ[K] K ⊗[F] AdeleRing (𝓞 F) F) := fun g =>
    Algebra.TensorProduct.map (AlgHom.id K K) (ContinuousMap.evalAlgHom F _ g)
  let x' : Lie.AffinePoints P.H (K ⊗[F] T) :=
    Lie.affineMap P.H (Algebra.TensorProduct.map (AlgHom.id F K) c) x
  let Z : Lie.AffinePoints P.H (K ⊗[F] T) := x' *
    wideGen Y (K ⊗[F] T) (Lie.affineMap Y.B Algebra.TensorProduct.includeRight
      (universalPoint Y.B)) * x'⁻¹
  have hx' : ∀ g, Lie.affineMap P.H ((σ g).restrictScalars F) x' = x := by
    intro g
    have h : ((σ g).restrictScalars F).comp (Algebra.TensorProduct.map (AlgHom.id F K) c) =
        AlgHom.id F _ := by
      apply Algebra.TensorProduct.ext'
      intro a b
      rfl
    simp only [x', ← Lie.affineMap_comp, h]
    exact Lie.affineMap_id P.H x
  have hw : ∀ g, Lie.affineMap P.H ((σ g).restrictScalars F)
      (wideGen Y (K ⊗[F] T) (Lie.affineMap Y.B Algebra.TensorProduct.includeRight
        (universalPoint Y.B))) = Y.wide (extend Y.B g) := by
    intro g
    have h : ((σ g).restrictScalars F).comp Algebra.TensorProduct.includeRight =
        Algebra.TensorProduct.includeRight.comp (ContinuousMap.evalAlgHom F _ g) := by
      ext t
      rfl
    rw [← wideGen_natural, ← Lie.affineMap_comp, h, Lie.affineMap_comp,
      universalPoint_specialize]
    rfl
  have hZ : ∀ g, Lie.affineMap P.H ((σ g).restrictScalars F) Z =
      x * Y.wide (extend Y.B g) * x⁻¹ := by
    intro g
    simp only [Z, map_mul, map_inv, hx', hw]
  have hset : (Y.stabilizer x : Set X) =
      ⋂ a ∈ RingHom.ker P.i.hom.hom.left.appTop.hom,
        {g | σ g (P.H.affinePointEvaluation (CommAlgCat.of F (K ⊗[F] T)) Z a) = 0} := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [Enlargement.Inner.mem_stabilizer, ← hZ g]
    refine (mem_range_affinePointsTarget_iff P.i
      (CommAlgCat.of F (GeomAdeles F)) _).trans ?_
    refine forall_congr' fun a => forall_congr' fun _ => ?_
    exact Iff.of_eq (congrArg (· = 0) (P.H.affinePointEvaluation_map
      (CommAlgCat.ofHom ((σ g).restrictScalars F)) Z a))
  rw [hset]
  exact isClosed_biInter fun a _ => isClosed_setOf_tensorMap_eq_zero
    (fun g => ContinuousMap.evalAlgHom F (AdeleRing (𝓞 F) F) g) (fun m => m.continuous) _

end Langlands.Stabilization.TwistedElliptic
