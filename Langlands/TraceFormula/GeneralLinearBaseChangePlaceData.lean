import Langlands.TraceFormula.GeneralLinearWeilAdelicLocalizationStatement
import Langlands.TraceFormula.RationalLocalGeneralLinear
import Langlands.Global.AdelicFunctoriality.Inclusion
import Langlands.Global.AdelicGroupPointTopology
import Langlands.Global.AdelicLocalInclusion
import Langlands.Global.AdelicPositiveTorusCompatibility
import Langlands.Global.AdelicNormOneDecomposition
import Langlands.BaseChange.LocalNormCentralizer

/-!
# Place-by-place data for cyclic base change of `GL_n`

For a finite extension `L/K` of number fields and a place `i` of `K`, the ring map
`r_i : 𝔸_L → E_i = K_i ⊗_K L` (inverse of `L ⊗_K 𝔸_K ≃ 𝔸_L`, projection to `K_i`, exchange of
the factors) sends rational adeles of `L` to their images under `L → E_i` and adeles of `K`
included in `𝔸_L` to their `i`-components in `K_i ⊂ E_i`; entrywise on matrices it carries the
adelic comparison of `GL_n` over `K`, followed by `GL_n(𝔸_K) → GL_n(𝔸_L)`, to coefficient
extension of the local component.  At every place, the positive points of a central torus in
`Res_{L/K} GL_n` and in `GL_n` (related by the unit of the Weil restriction) are central scalar
matrices related by coefficient extension, and coefficient extension `GL_n(K_i) → GL_n(E_i)`
is a topological embedding.  See `GeneralLinearBaseChangePlaceData.md`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.PositiveRealTorus Langlands.BaseChange
open Langlands.TraceFormula.AdelicGroupAutomorphism

namespace Langlands.TraceFormula

open scoped Langlands.TraceFormula.PlaceCompletion

set_option linter.unusedSectionVars false

local instance placeDataIsAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance placeDataSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

set_option hygiene false in
/-- The `GL_n` group scheme over `K`, for the bound variables `K` and `n`. -/
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

set_option hygiene false in
/-- The Weil restriction `Res_{L/K} GL_n`, for the bound variables `K`, `L` and `n`. -/
local notation "Wₙ" => weilGroup K L GLₙ

variable (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L]

/-- The ring map `r_i : 𝔸_L → E_i = K_i ⊗_K L` at a place `i` of `K`. -/
def placeRingHom (i : Place K) : Adeles L →+* LocalBaseChangeAlgebra K L i :=
  (localSwap K L i).toRingHom.comp
    ((Algebra.TensorProduct.lTensor (S := L) L (adeleProjection K i)).toRingHom.comp
      (numberFieldAdeleTensorEquiv K L).symm.toRingHom)

theorem numberFieldAdeleTensorEquiv_symm_algebraMap (a : L) :
    (numberFieldAdeleTensorEquiv K L).symm (algebraMap L (Adeles L) a) = a ⊗ₜ[K] 1 := by
  apply (numberFieldAdeleTensorEquiv K L).injective
  rw [AlgEquiv.apply_symm_apply, numberFieldAdeleTensorEquiv_tmul, map_one, mul_one]

theorem numberFieldAdeleTensorEquiv_symm_adeleInclusion (x : Adeles K) :
    (numberFieldAdeleTensorEquiv K L).symm
        (AdelicFunctoriality.adeleInclusion (K := K) (L := L) x) = (1 : L) ⊗ₜ[K] x := by
  apply (numberFieldAdeleTensorEquiv K L).injective
  rw [AlgEquiv.apply_symm_apply, numberFieldAdeleTensorEquiv_tmul, map_one, one_mul]

/-- Rational adeles of `L` go to their images under `L → E_i`. -/
theorem placeRingHom_algebraMap (i : Place K) (a : L) :
    placeRingHom K L i (algebraMap L (Adeles L) a) = upperRationalLocalMap K L i a := by
  change localSwap K L i (Algebra.TensorProduct.lTensor (S := L) L (adeleProjection K i)
    ((numberFieldAdeleTensorEquiv K L).symm (algebraMap L (Adeles L) a))) = _
  rw [numberFieldAdeleTensorEquiv_symm_algebraMap]
  change Algebra.TensorProduct.comm K L (placeCompletion K i) (a ⊗ₜ[K] adeleProjection K i 1) = _
  rw [map_one, Algebra.TensorProduct.comm_tmul]
  rfl

/-- Adeles of `K`, included in `𝔸_L`, go to their `i`-components in `K_i ⊂ E_i`. -/
theorem placeRingHom_adeleInclusion (i : Place K) (x : Adeles K) :
    placeRingHom K L i (AdelicFunctoriality.adeleInclusion (K := K) (L := L) x) =
      algebraMap (placeCompletion K i) (LocalBaseChangeAlgebra K L i) (adeleProjection K i x) := by
  change localSwap K L i (Algebra.TensorProduct.lTensor (S := L) L (adeleProjection K i)
    ((numberFieldAdeleTensorEquiv K L).symm _)) = _
  rw [numberFieldAdeleTensorEquiv_symm_adeleInclusion]
  change localSwap K L i ((1 : L) ⊗ₜ[K] adeleProjection K i x) = _
  exact localSwap_one_tmul K L i _

variable (n : ℕ)

/-- `r_i` on rational matrices. -/
theorem map_placeRingHom_rational (i : Place K) (a : GL (Fin n) L) :
    Matrix.GeneralLinearGroup.map (placeRingHom K L i) (AdelicGL.rational L n a) =
      Matrix.GeneralLinearGroup.map (upperRationalLocalMap K L i).toRingHom a := by
  ext p q
  exact placeRingHom_algebraMap K L i (a p q)

/-- The local component of the adelic comparison of `GL_n`. -/
theorem map_adeleProjection_adelicHomeomorph (i : Place K) (g : AdelicGroupPoints K GLₙ) :
    Matrix.GeneralLinearGroup.map (adeleProjection K i).toRingHom
        (GeneralLinearGroupPoints.adelicHomeomorph K n g) =
      localGLEquiv K n i (atPlace K GLₙ i g) :=
  (GroupScheme.GeneralLinear.affinePointsEquiv_naturality
    (n := Fin n) (R := CommRingCat.of K) (CommAlgCat.ofHom (adeleProjection K i)) g).symm

/-- `r_i` on `GL_n(𝔸_K) → GL_n(𝔸_L)`: coefficient extension of the local component. -/
theorem map_placeRingHom_inclusion (i : Place K) (g : AdelicGroupPoints K GLₙ) :
    Matrix.GeneralLinearGroup.map (placeRingHom K L i)
        (Matrix.GeneralLinearGroup.map (AdelicFunctoriality.adeleInclusion (K := K) (L := L))
          (GeneralLinearGroupPoints.adelicHomeomorph K n g)) =
      baseChange (placeCompletion K i) (LocalBaseChangeAlgebra K L i) n
        (localGLEquiv K n i (atPlace K GLₙ i g)) := by
  have h := map_adeleProjection_adelicHomeomorph K n i g
  ext p q
  have hpq := congrArg (fun A : GL (Fin n) (placeCompletion K i) => A p q) h
  simp only [Matrix.GeneralLinearGroup.map_apply] at hpq
  change placeRingHom K L i (AdelicFunctoriality.adeleInclusion (K := K) (L := L)
    ((GeneralLinearGroupPoints.adelicHomeomorph K n g) p q)) = _
  rw [placeRingHom_adeleInclusion, baseChange_apply_apply]
  exact congrArg _ hpq

/-- The local algebra `E_i` is nontrivial. -/
theorem localBaseChangeAlgebra_nontrivial (i : Place K) :
    Nontrivial (LocalBaseChangeAlgebra K L i) := by
  have hinj : Function.Injective (algebraMap (placeCompletion K i)
      (LocalBaseChangeAlgebra K L i)) := by
    intro a b h
    have h' := congrArg (fun z : LocalBaseChangeAlgebra K L i =>
      localSwap K L i |>.symm z) h
    simp only at h'
    have e1 : (localSwap K L i).symm (algebraMap (placeCompletion K i)
        (LocalBaseChangeAlgebra K L i) a) = (1 : L) ⊗ₜ[K] a := by
      rw [RingEquiv.symm_apply_eq, localSwap_one_tmul]
    have e2 : (localSwap K L i).symm (algebraMap (placeCompletion K i)
        (LocalBaseChangeAlgebra K L i) b) = (1 : L) ⊗ₜ[K] b := by
      rw [RingEquiv.symm_apply_eq, localSwap_one_tmul]
    rw [e1, e2] at h'
    have := Algebra.TensorProduct.includeRight_injective (A := L) (B := placeCompletion K i)
      (algebraMap K L).injective
    exact this h'
  exact hinj.nontrivial

/-- Coefficient extension `GL_n(K_i) → GL_n(E_i)` is a topological embedding. -/
theorem isEmbedding_localBaseChange (i : Place K) :
    Topology.IsEmbedding (baseChange (placeCompletion K i) (LocalBaseChangeAlgebra K L i) n) := by
  have := localBaseChangeAlgebra_nontrivial K L i
  exact isEmbedding_baseChange_of_isModuleTopology n

section Positive

variable (T₀ : CommGroupScheme (Spec (CommRingCat.of K))) (iG : T₀.toGrp ⟶ GLₙ)

/-- The local components of the positive points of `T₀` in `W` and in `GL_n` are related by
coefficient extension. -/
theorem localPointsEquiv_atPlace_positivePointMap (i : Place K)
    (a : intrinsicSubgroup K T₀) :
    localPointsEquiv K L n i
        (atPlace K Wₙ i (positivePointMap K Wₙ T₀ (iG ≫ AffineWeil.unit K L GLₙ) a)) =
      baseChange (placeCompletion K i) (LocalBaseChangeAlgebra K L i) n
        (localGLEquiv K n i (atPlace K GLₙ i (positivePointMap K GLₙ T₀ iG a))) := by
  rw [positivePointMap_apply, positivePointMap_apply, ← map_comp_apply,
    localPointsEquiv_atPlace_unit]

/-- The local components of central positive points are central. -/
theorem localGLEquiv_atPlace_positivePointMap_mem_center (hc : IsCentral iG) (i : Place K)
    (a : intrinsicSubgroup K T₀) :
    localGLEquiv K n i (atPlace K GLₙ i (positivePointMap K GLₙ T₀ iG a)) ∈
      Subgroup.center (GL (Fin n) (placeCompletion K i)) := by
  rw [Subgroup.mem_center_iff]
  intro g
  let y := (localGLEquiv K n i).symm g
  have hcomm := positivePointMap_commute K GLₙ T₀ iG hc a (ofPlace K GLₙ i y)
  have h := (hcomm.map (atPlace K GLₙ i)).map (localGLEquiv K n i)
  rw [atPlace_ofPlace_same, MulEquiv.apply_symm_apply] at h
  exact h.eq.symm

/-- The local components of central positive points are scalar matrices. -/
theorem exists_scalar_atPlace_positivePointMap (hc : IsCentral iG) (i : Place K)
    (a : intrinsicSubgroup K T₀) :
    ∃ t : (placeCompletion K i)ˣ,
      localGLEquiv K n i (atPlace K GLₙ i (positivePointMap K GLₙ T₀ iG a)) =
        Matrix.GeneralLinearGroup.scalar (Fin n) t := by
  have h := localGLEquiv_atPlace_positivePointMap_mem_center K n T₀ iG hc i a
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at h
  obtain ⟨t, ht⟩ := h
  exact ⟨t, ht.symm⟩

/-- The positive points are trivial at the finite places. -/
theorem atPlace_positivePointMap_finite {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffine G.X.left] (j : T₀.toGrp ⟶ G) (hT : IsSplitTorus T₀.toGrp)
    (v : Langlands.Global.FinitePlace K) (a : intrinsicSubgroup K T₀) :
    atPlace K G (.inr v) (positivePointMap K G T₀ j a) = 1 := by
  have ha : atPlace K T₀.toGrp (.inr v) a.val = 1 := atFinitePlace_intrinsic K T₀ hT v a
  rw [positivePointMap_apply, atPlace_map, ha, map_one]

end Positive

end Langlands.TraceFormula
