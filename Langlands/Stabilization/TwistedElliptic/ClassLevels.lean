import Langlands.Stabilization.TwistedElliptic.AdelicCohomology
import Langlands.Stabilization.Elliptic.FirstObstructionHasse
import Langlands.GroupScheme.Torus.SplittingAssembly
import Langlands.GroupScheme.Torus.FiniteSeparableSplitting
import Langlands.GroupScheme.Torus.SplittingDescentHelpers
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence

/-! # Finite levels of the adelic classes of a torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Diagonal

variable {k K A : Type u} [Field k] [Field K] [Algebra k K] [CommRing A] [Algebra k A]

/-- If `k → A` is injective, an element of `K` whose image in `K ⊗[k] A` comes from
`E ⊗[k] A` lies in `E`. -/
theorem mem_of_levelMap_eq_includeLeft (hA : Function.Injective (algebraMap k A))
    (E : IntermediateField k K) (y : K) (z : E ⊗[k] A)
    (h : Elliptic.levelMap E z = (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] A) y) :
    y ∈ E := by
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap k A)
    (LinearMap.ker_eq_bot.mpr hA)
  have h1 : φ 1 = 1 := by simpa using LinearMap.congr_fun hφ 1
  let P : K ⊗[k] A →ₗ[k] K := (TensorProduct.rid k K).toLinearMap ∘ₗ φ.lTensor K
  let PE : E ⊗[k] A →ₗ[k] E := (TensorProduct.rid k E).toLinearMap ∘ₗ φ.lTensor E
  have hP : P ∘ₗ (Elliptic.levelMap (A := A) E).toLinearMap = E.val.toLinearMap ∘ₗ PE := by
    apply TensorProduct.ext'
    intro e a
    simp [P, PE, Elliptic.levelMap]
  have hy : P ((Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] A) y) = y := by
    simp [P, h1]
  rw [← hy, ← h]
  have hz := LinearMap.congr_fun hP z
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply] at hz
  rw [hz]
  exact (PE z).2

variable (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left]

/-- A point over `E ⊗[k] A` whose image over `K ⊗[k] A` is diagonal is the image of a point
over `E`. -/
theorem exists_eq_of_levelMap_eq_includeLeft (hA : Function.Injective (algebraMap k A))
    (E : IntermediateField k K) (p : Lie.AffinePoints G (E ⊗[k] A)) (q : Lie.AffinePoints G K)
    (h : Lie.affineMap G (Elliptic.levelMap E) p =
      Lie.affineMap G (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] A) q) :
    ∃ q₀ : Lie.AffinePoints G E, Lie.affineMap G E.val q₀ = q ∧
      Lie.affineMap G (Algebra.TensorProduct.includeLeft : E →ₐ[k] E ⊗[k] A) q₀ = p := by
  have hc : ∀ c, (CocharacterDatum.coord q).hom c ∈ E.val.range := by
    intro c
    have hc := congrArg (fun x => (CocharacterDatum.coord x).hom c) h
    simp only [CocharacterDatum.coord_affineMap, CommAlgCat.hom_comp, CommAlgCat.hom_ofHom,
      AlgHom.comp_apply] at hc
    exact ⟨⟨_, mem_of_levelMap_eq_includeLeft hA E _ _ hc⟩, rfl⟩
  obtain ⟨q₀, hq₀⟩ := CocharacterDatum.exists_affineMap_eq (G := G) E.val E.val.injective q hc
  refine ⟨q₀, hq₀, ?_⟩
  apply CocharacterDatum.affineMap_injective _ (Elliptic.levelMap_injective (A := A) E)
  rw [Elliptic.affineMap_levelMap_includeLeft, hq₀, h]

end Diagonal

/-- A torus over a field is locally of finite type, being smooth. -/
theorem locallyOfFiniteType_of_isTorus {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} (hG : IsTorus G) :
    LocallyOfFiniteType G.X.hom := by
  have : Smooth G.X.hom := hG.smooth
  infer_instance

/-- A torus over a field of characteristic zero is split over every finite Galois subextension
of an algebraic closure containing a suitable one. -/
theorem exists_finiteGalois_isSplitTorus {F : Type u} [Field F] [CharZero F]
    (U : CommGroupScheme (Spec (CommRingCat.of F))) (hU : IsTorus U.toGrp) :
    ∃ L₀ : FiniteGaloisIntermediateField F (AlgebraicClosure F),
      ∀ L : FiniteGaloisIntermediateField F (AlgebraicClosure F), L₀ ≤ L →
        IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj U).toGrp := by
  classical
  have : QuasiCompact U.toGrp.X.hom := hU.quasiCompact
  have : QuasiSeparated U.toGrp.X.hom := hU.quasiSeparated
  have hK := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure
    (E := AlgebraicClosure F) U hU
  obtain ⟨E, hE⟩ := IsSplitTorus.exists_finiteIntermediateField_of_algebraic F
    (AlgebraicClosure F) U.toGrp hK
  have : FiniteDimensional F E.1 := E.2
  let b := Module.finBasis F E.1
  let s : Set (AlgebraicClosure F) := Set.range fun i => (b i : AlgebraicClosure F)
  refine ⟨FiniteGaloisIntermediateField.adjoin F s, fun L hL => ?_⟩
  have hs : s ⊆ L.toIntermediateField :=
    (FiniteGaloisIntermediateField.subset_adjoin F s).trans hL
  have hEL : E.1 ≤ L.toIntermediateField := by
    intro x hx
    have hx' : x = ∑ i, (b.repr ⟨x, hx⟩ i) • (b i : AlgebraicClosure F) := by
      calc x = ((∑ i, (b.repr ⟨x, hx⟩ i) • b i : E.1) : AlgebraicClosure F) := by
            rw [b.sum_repr]
        _ = _ := by simp only [IntermediateField.coe_sum, IntermediateField.coe_smul]
    rw [hx']
    exact sum_mem fun i _ => L.toIntermediateField.smul_mem (hs ⟨i, rfl⟩)
  let : Algebra E.1 L := (IntermediateField.inclusion hEL).toRingHom.toAlgebra
  have : IsScalarTower F E.1 L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact IsSplitTorus.baseChange_fieldTower F E.1 L U.toGrp hE

namespace Adelic

variable {F : Type u} [Field F] [NumberField F] (U : CommGroupScheme (Spec (CommRingCat.of F)))

/-- The adelic class of a point of `U` over `E ⊗_F 𝔸_F`, for a subfield `E` of `F̄`. -/
def levelClass (E : IntermediateField F (AlgebraicClosure F)) :
    Points U (E ⊗[F] 𝔸[F]) →* Classes U :=
  (proj U).comp (Lie.affineMap U.toGrp (Elliptic.levelMap E))

theorem levelClass_apply (E : IntermediateField F (AlgebraicClosure F))
    (p : Points U (E ⊗[F] 𝔸[F])) :
    levelClass U E p = proj U (Lie.affineMap U.toGrp (Elliptic.levelMap E) p) := rfl

/-- The kernel of `levelClass` consists of the points over `E`. -/
theorem levelClass_eq_one_iff [IsAffine U.toGrp.X.left] (E : IntermediateField F (AlgebraicClosure F))
    (p : Points U (E ⊗[F] 𝔸[F])) :
    levelClass U E p = 1 ↔ p ∈ (Lie.affineMap U.toGrp
      (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] 𝔸[F])).range := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := (QuotientGroup.eq_one_iff _).mp h
    obtain ⟨q₀, -, hq₀⟩ := exists_eq_of_levelMap_eq_includeLeft U.toGrp
      (NumberField.AdeleRing.algebraMap_injective (𝓞 F) F) E p q hq.symm
    exact ⟨q₀, hq₀⟩
  · rintro ⟨q₀, rfl⟩
    refine (QuotientGroup.eq_one_iff _).mpr ⟨Lie.affineMap U.toGrp E.val q₀, ?_⟩
    exact (Elliptic.affineMap_levelMap_includeLeft U.toGrp E q₀).symm

/-- Two points over `E ⊗_F 𝔸_F` have the same class exactly when they differ by a point
over `E`. -/
theorem levelClass_eq_iff [IsAffine U.toGrp.X.left] (E : IntermediateField F (AlgebraicClosure F))
    (p p' : Points U (E ⊗[F] 𝔸[F])) :
    levelClass U E p = levelClass U E p' ↔ p / p' ∈ (Lie.affineMap U.toGrp
      (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] 𝔸[F])).range := by
  rw [← levelClass_eq_one_iff, map_div, div_eq_one]

/-- `levelClass` intertwines the Galois action on `Classes U` with the action of the
restriction to a normal `E` on the left tensor factor. -/
theorem classAction_levelClass (E : IntermediateField F (AlgebraicClosure F)) [Normal F E]
    (σ : Gal F) (p : Points U (E ⊗[F] 𝔸[F])) :
    classAction U σ (levelClass U E p) =
      levelClass U E (TensorGaloisPoint.conjugate F E 𝔸[F] U.toGrp (σ.restrictNormal E) p) := by
  change proj U (action U.toGrp σ (Lie.affineMap U.toGrp (Elliptic.levelMap E) p)) = _
  rw [levelClass_apply, Elliptic.affineMap_levelMap_conjugate]
  rfl

/-- Classes coming from `E ⊗_F 𝔸_F` are fixed by the fixing subgroup of `E`. -/
theorem classAction_levelClass_of_mem (E : IntermediateField F (AlgebraicClosure F))
    (σ : Gal F) (hσ : σ ∈ E.fixingSubgroup) (p : Points U (E ⊗[F] 𝔸[F])) :
    classAction U σ (levelClass U E p) = levelClass U E p := by
  change proj U (action U.toGrp σ (Lie.affineMap U.toGrp (Elliptic.levelMap E) p)) = _
  rw [levelClass_apply]
  exact congrArg (proj U) (Elliptic.conjugate_levelMap_of_mem_fixingSubgroup U.toGrp E σ hσ p)

/-- Enlarging the level does not change the class. -/
theorem levelClass_inclusion {E E' : IntermediateField F (AlgebraicClosure F)} (h : E ≤ E')
    (p : Points U (E ⊗[F] 𝔸[F])) :
    levelClass U E' (Lie.affineMap U.toGrp
      (Algebra.TensorProduct.map (IntermediateField.inclusion h) (AlgHom.id F 𝔸[F])) p) =
      levelClass U E p := by
  have hc : (Elliptic.levelMap (A := 𝔸[F]) E').comp
      (Algebra.TensorProduct.map (IntermediateField.inclusion h) (AlgHom.id F 𝔸[F])) =
        Elliptic.levelMap E :=
    Algebra.TensorProduct.ext' fun _ _ => rfl
  rw [levelClass_apply, levelClass_apply, ← Lie.affineMap_comp, hc]

/-- Every class comes from a finite Galois level. -/
theorem exists_levelClass_eq [IsAffine U.toGrp.X.left] [LocallyOfFiniteType U.toGrp.X.hom]
    (x : Classes U) :
    ∃ (L : FiniteGaloisIntermediateField F (AlgebraicClosure F)) (p : Points U (L ⊗[F] 𝔸[F])),
      levelClass U L p = x := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨E, hfin, hgal, y₀, hy₀⟩ := Elliptic.exists_levelMap_eq (A := 𝔸[F]) U.toGrp y
  exact ⟨{ toIntermediateField := E }, y₀, congrArg (proj U) hy₀⟩

/-- Finitely many classes come from a common finite Galois level above a given one. -/
theorem exists_levelClass_finset [IsAffine U.toGrp.X.left] [LocallyOfFiniteType U.toGrp.X.hom]
    (L₀ : FiniteGaloisIntermediateField F (AlgebraicClosure F)) (s : Finset (Classes U)) :
    ∃ L : FiniteGaloisIntermediateField F (AlgebraicClosure F), L₀ ≤ L ∧
      ∀ x ∈ s, ∃ p : Points U (L ⊗[F] 𝔸[F]), levelClass U L p = x := by
  classical
  choose Lx px hpx using exists_levelClass_eq U
  refine ⟨L₀ ⊔ s.sup Lx, le_sup_left, fun x hx => ?_⟩
  have hle : (Lx x).toIntermediateField ≤ (L₀ ⊔ s.sup Lx).toIntermediateField :=
    show Lx x ≤ L₀ ⊔ s.sup Lx from le_sup_of_le_right (Finset.le_sup (f := Lx) hx)
  exact ⟨_, (levelClass_inclusion U hle (px x)).trans (hpx x)⟩

end Adelic

end Langlands.Stabilization.TwistedElliptic
