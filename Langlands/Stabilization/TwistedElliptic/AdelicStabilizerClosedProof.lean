import Langlands.Stabilization.TwistedElliptic.AdelicStabilizerClosed
import Langlands.Stabilization.TwistedElliptic.InnerStabilizerClosedProof

/-! # Proof that the adelic stabilizers of the connected model are closed -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj TensorProduct NumberField NumberField.AdeleRing RestrictedProduct

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic

universe u

variable {F : Type u} [Field F] [NumberField F]

namespace AdelicStabilizer

open NumberField IsDedekindDomain in
/-- For any closed immersion of affine groups, testing its defining equations
on a conjugate of an adelic point gives a closed condition. -/
theorem isClosed_conj_mem_range (H A : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine H.X.left] [IsAffine A.X.left]
    (i : A ⟶ H) [IsClosedImmersion i.hom.hom.left] (x : WidePoints H) :
    IsClosed {g : AdelicGroupPoints F H | x * extend H g * x⁻¹ ∈ (wideMap i).range} := by
  have : T2Space (InfiniteAdeleRing F) :=
    inferInstanceAs (T2Space ((v : NumberField.InfinitePlace F) → v.Completion))
  have : T2Space (FiniteAdeleRing (𝓞 F) F) :=
    inferInstanceAs (T2Space (Πʳ v : Global.FinitePlace F,
      [FiniteCompletion F v, v.adicCompletionIntegers F]))
  have : T2Space (AdeleRing (𝓞 F) F) :=
    inferInstanceAs (T2Space (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F))
  let X := AdelicGroupPoints F H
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
  let x' : Lie.AffinePoints H (K ⊗[F] T) :=
    Lie.affineMap H (Algebra.TensorProduct.map (AlgHom.id F K) c) x
  let Z : Lie.AffinePoints H (K ⊗[F] T) := x' *
    Lie.affineMap H Algebra.TensorProduct.includeRight (universalPoint H) * x'⁻¹
  have hx' : ∀ g, Lie.affineMap H ((σ g).restrictScalars F) x' = x := by
    intro g
    have h : ((σ g).restrictScalars F).comp (Algebra.TensorProduct.map (AlgHom.id F K) c) =
        AlgHom.id F _ := by
      apply Algebra.TensorProduct.ext'
      intro a b
      rfl
    simp only [x', ← Lie.affineMap_comp, h]
    exact Lie.affineMap_id H x
  have hw : ∀ g, Lie.affineMap H ((σ g).restrictScalars F)
      (Lie.affineMap H Algebra.TensorProduct.includeRight (universalPoint H)) = extend H g := by
    intro g
    have h : ((σ g).restrictScalars F).comp Algebra.TensorProduct.includeRight =
        Algebra.TensorProduct.includeRight.comp (ContinuousMap.evalAlgHom F _ g) := by
      ext t
      rfl
    rw [← Lie.affineMap_comp, h, Lie.affineMap_comp,
      universalPoint_specialize]
    rfl
  have hZ : ∀ g, Lie.affineMap H ((σ g).restrictScalars F) Z =
      x * extend H g * x⁻¹ := by
    intro g
    simp only [Z, map_mul, map_inv, hx', hw]
  have hset : {g : X | x * extend H g * x⁻¹ ∈ (wideMap i).range} =
      ⋂ a ∈ RingHom.ker i.hom.hom.left.appTop.hom,
        {g | σ g (H.affinePointEvaluation (CommAlgCat.of F (K ⊗[F] T)) Z a) = 0} := by
    ext g
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rw [← hZ g]
    refine (mem_range_affinePointsTarget_iff i
      (CommAlgCat.of F (GeomAdeles F)) _).trans ?_
    refine forall_congr' fun a => forall_congr' fun _ => ?_
    exact Iff.of_eq (congrArg (· = 0) (H.affinePointEvaluation_map
      (CommAlgCat.ofHom ((σ g).restrictScalars F)) Z a))
  rw [hset]
  exact isClosed_biInter fun a _ => isClosed_setOf_tensorMap_eq_zero
    (fun g => ContinuousMap.evalAlgHom F (AdeleRing (𝓞 F) F) g) (fun m => m.continuous) _

end AdelicStabilizer

namespace AdelicPair

variable {I G : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} {R : TorusResolution i}

/-- The adelic points of each inner form `x⁻¹ A x` form a closed subgroup of the
adelic points of the enlarged group. -/
theorem isClosed_stab (P : AdelicPair R) (x : P.Rep) :
    IsClosed (P.stab x : Set (AdelicGroupPoints F P.H)) := by
  have := P.reductive.isAffineHom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have := P.connected.isAffineHom
  have : IsAffine P.A.X.left := isAffine_of_isAffineHom P.A.X.hom
  have : IsClosedImmersion P.a.hom.hom.left := P.closedA
  exact AdelicStabilizer.isClosed_conj_mem_range P.H P.A P.a x.val

end AdelicPair

/-- The adelic stabilizers of the connected model are closed. -/
theorem adelicStabilizerClosed : AdelicStabilizerClosedStatement.{u} := by
  intro F _ _ I G _ _ i R P x
  exact P.isClosed_stab x

end Langlands.Stabilization.TwistedElliptic
