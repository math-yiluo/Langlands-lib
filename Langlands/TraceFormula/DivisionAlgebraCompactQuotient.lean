import Langlands.GroupScheme.Torus.FiniteAlgebraWeightIdempotents
import Langlands.GroupScheme.Rational.TorusActionPoints
import Langlands.GroupScheme.Rational.MinimalPseudoParabolicConjugacyAssembly
import Langlands.Global.AdelicSpringerCentralCompactnessProof
import Langlands.Global.AdelicNormOneCompactCover

/-! # Compactness of the norm-one automorphic quotient of a division algebra -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints

namespace Langlands.TraceFormula

open FiniteAlgebraUnits FiniteAlgebraTorusWeights SplitTorusRepresentationWeights

section SplitTorus

variable {F A : Type u} [Field F] [DivisionRing A] [Algebra F A]
  {d : ℕ} {b : Module.Basis (Fin d) F A} {I : Type u} [Fintype I] [DecidableEq I]

private theorem exists_inverseUniversalUnit_tmul_one
    (i : splitTorus (Spec (CommRingCat.of F)) I ⟶ groupScheme b) :
    ∃ z : AddMonoidAlgebra F (I → ℤ),
      (((universalUnit i)⁻¹ : (AddMonoidAlgebra F (I → ℤ) ⊗[F] A)ˣ) :
        AddMonoidAlgebra F (I → ℤ) ⊗[F] A) = z ⊗ₜ[F] (1 : A) := by
  classical
  let S := weightSupport (rightRegularRepresentation b) I i
  have hS : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => by
    have hsum := sum_weightElement i
    change ∑ m ∈ S, weightElement i m = 1 at hsum
    rw [h, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  obtain ⟨m, hm⟩ := hS
  have hne : weightElement i m ≠ 0 := weightElement_ne_zero i hm
  have hone : weightElement i m = 1 := by
    apply mul_right_cancel₀ hne
    simpa using weightElement_mul i m m
  have hsingleton : S = {m} := by
    ext k
    simp only [Finset.mem_singleton]
    refine ⟨fun hk => ?_, fun h => h ▸ hm⟩
    by_contra hkm
    have h := weightElement_mul i k m
    rw [ite_eq_right hkm, hone, mul_one] at h
    exact weightElement_ne_zero i hk h
  refine ⟨AddMonoidAlgebra.single m 1, ?_⟩
  rw [universalUnit_inv_eq_sum, show weightSupport (rightRegularRepresentation b) I i = {m}
    from hsingleton, Finset.sum_singleton, hone]

private theorem commute_splitTorus_affinePoint
    (i : splitTorus (Spec (CommRingCat.of F)) I ⟶ groupScheme b)
    (R : CommAlgCat.{u} (CommRingCat.of F))
    (x : (algSpec (CommRingCat.of F)).obj (op R) ⟶ (splitTorus (Spec (CommRingCat.of F)) I).X)
    (y : (algSpec (CommRingCat.of F)).obj (op R) ⟶ (groupScheme b).X) :
    Commute (x ≫ i.hom.hom) y := by
  let e := affinePointsEquiv b R
  apply Corepresented.commute_of_mulEquiv e
  have h : Commute (e (x ≫ i.hom.hom))⁻¹ (e y) := by
    obtain ⟨z, hz⟩ := exists_inverseUniversalUnit_tmul_one i
    let φ : CommAlgCat.of (CommRingCat.of F) (AddMonoidAlgebra F (I → ℤ)) ⟶ R :=
      CommAlgCat.ofHom (splitTorus.evaluateUnits (R := CommRingCat.of F) I
        (splitTorus.algebraPointsEquiv I R x))
    have hx : (algSpec (CommRingCat.of F)).map φ.op ≫
        splitTorus.universalPoint (R := CommRingCat.of F) I = x := by
      simpa only [Lie.affineMap_apply, MulEquiv.symm_apply_apply, φ] using
        splitTorus.universalPoint_evaluateUnits (R := CommRingCat.of F) I
          (splitTorus.algebraPointsEquiv I R x)
    have hval : ((e (x ≫ i.hom.hom))⁻¹ : (R ⊗[F] A)ˣ).val =
        φ.hom z ⊗ₜ[F] (1 : A) := by
      dsimp only [e]
      rw [← hx, Category.assoc, affinePointsEquiv_naturality, ← map_inv]
      change Algebra.TensorProduct.map φ.hom (AlgHom.id F A) _ = _
      rw [show (affinePointsEquiv b _ (_ ≫ i.hom.hom))⁻¹ =
        (universalUnit i)⁻¹ from rfl, hz, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    apply Units.ext
    change ((e (x ≫ i.hom.hom))⁻¹).val * (e y).val =
      (e y).val * ((e (x ≫ i.hom.hom))⁻¹).val
    rw [hval]
    exact Algebra.commutes (R := R) (A := R ⊗[F] A) (φ.hom z) (e y).val
  simpa only [inv_inv] using h.inv_left

/-- Every homomorphism from a split torus to the unit group of a finite-dimensional
division algebra is central. -/
theorem isCentral_splitTorus_divisionAlgebraUnits
    (i : splitTorus (Spec (CommRingCat.of F)) I ⟶ groupScheme b) :
    IsCentral i := by
  intro T x T' a y
  change Commute ((a ≫ x) ≫ i.hom.hom) y
  let R := (algΓ (CommRingCat.of F)).obj T'
  let s := (algΓAlgSpecAdjunction (CommRingCat.of F)).unit.app T'
  have : IsAffineHom (splitTorus (Spec (CommRingCat.of F)) I).X.hom :=
    isAffineHom_splitTorus_spec (CommRingCat.of F) I
  have : IsAffineHom (groupScheme b).X.hom := isAffineHom_of_isAffine _
  let x' := Lie.affinizationFactor (splitTorus (Spec (CommRingCat.of F)) I) (a ≫ x)
  let y' := Lie.affinizationFactor (groupScheme b) y
  have hx : s ≫ x' = a ≫ x := Lie.unit_affinizationFactor _ _
  have hy : s ≫ y' = y := Lie.unit_affinizationFactor _ _
  have h := congrArg (fun z => s ≫ z) (commute_splitTorus_affinePoint i R.unop x' y').eq
  rw [MonObj.comp_mul, MonObj.comp_mul, ← Category.assoc s x', hx, hy] at h
  exact h

end SplitTorus

/-- The norm-one adelic quotient for the units of a finite-dimensional division algebra
over a number field is compact. -/
theorem compactSpace_divisionAlgebraNormOneRationalQuotient (F A : Type u)
    [Field F] [NumberField F] [DivisionRing A] [Algebra F A] [FiniteDimensional F A]
    (hA : IsConnectedReductive (groupScheme (Module.finBasis F A))) :
    CompactSpace (NormOneRationalQuotient F (groupScheme (Module.finBasis F A))) := by
  let G := groupScheme (Module.finBasis F A)
  have : IsAffineHom G.X.hom := isAffineHom_of_isAffine _
  have : Smooth G.X.hom := hA.smooth
  obtain ⟨T, i, hi⟩ := exists_maximalSplitTorus G
  obtain ⟨I, hI, ⟨e⟩⟩ := hi.isSplitSubtorus.1
  let : Fintype I := Fintype.ofFinite I
  classical
  have hc : IsCentral (e.inv ≫ i) := isCentral_splitTorus_divisionAlgebraUnits (e.inv ≫ i)
  have hi' : IsCentral i := by simpa using hc.comp e.hom
  exact (show HasCompactNormOneRationalCover G from
    AdelicSiegelFactors.centralSplitCompactQuotient F G hA T i hi hi').compactSpace

end Langlands.TraceFormula
