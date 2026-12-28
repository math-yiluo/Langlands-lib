import Langlands.Stabilization.TwistedElliptic.ClassLevels
import Langlands.Stabilization.TwistedElliptic.LeftExtension
import Langlands.Endoscopy.Rigid.AnisotropicTorusH2
import Langlands.Cohomology.Tate.FreeTensorCupProof
import Langlands.GaloisCohomology.Local.EllipticTensorH2
import Langlands.GroupScheme.Torus.CocharacterFieldTransport

/-! # Vanishing of the second cohomology of adelic classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section TateH2

open Langlands.Tate (IntegralScalar)
open scoped MonoidalCategory

/-- If `a` is a Tate class for `A`, and `D` is a representation on a free integral module
without nonzero invariants, then `H²(G, A ⊗ D)` vanishes. -/
theorem tensor_h2_subsingleton {G : Type u} [Group G] [Fintype G]
    (A D : Rep.{u} IntegralScalar.{u} G) [Module.Free IntegralScalar.{u} D]
    (a : groupCohomology A 2) (ha : Langlands.Tate.IsTateClass A a)
    (hD : ∀ x : D, (∀ g, D.ρ g x = x) → x = 0) :
    Subsingleton (groupCohomology (A ⊗ D) 2) := by
  have hbij := Langlands.Tate.freeTensorCup G A D a ha 0
  have := GaloisCohomology.Local.tateCohomology_zero_subsingleton D hD
  have hsub : Subsingleton (tateCohomology (A ⊗ D) (2 + 0)) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨x', rfl⟩ := hbij.2 x
    obtain ⟨y', rfl⟩ := hbij.2 y
    rw [Subsingleton.elim x' y']
  rw [add_zero] at hsub
  refine ⟨fun x y => ?_⟩
  let e := ((TateCohomology.isoGroupCohomology 2).app (A ⊗ D)).toLinearEquiv
  apply e.symm.injective
  exact Subsingleton.elim _ _

end TateH2

section Descent

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]
  {M : Type u} [CommGroup M] [MulDistribMulAction (K ≃ₐ[F] K) M]

/-- Let `V` be a representation of `Gal(L/F)` with vanishing second cohomology, embedded
equivariantly in `M`. A 2-cocycle of `Gal(K/F)` in `M` with values in the image of `V`,
right invariant in both variables under the fixing subgroup of `L`, is the coboundary of a
1-cochain right invariant under that subgroup. -/
theorem exists_coboundary_of_rep (L : FiniteGaloisIntermediateField F K) {k : Type u}
    [CommRing k] (V : Rep.{u} k (L ≃ₐ[F] L)) (hV : Subsingleton (groupCohomology V 2))
    (Φ : V.V →+ Additive M) (hΦ : Function.Injective Φ)
    (hequiv : ∀ (σ : K ≃ₐ[F] K) (v : V.V),
      Φ (V.ρ (AlgEquiv.restrictNormalHom L σ) v) = Additive.ofMul (σ • (Φ v).toMul))
    (a : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) → M)
    (hv : ∀ σ τ, Additive.ofMul (a (σ, τ)) ∈ Φ.range)
    (hfin : ∀ σ τ, ∀ n ∈ L.toIntermediateField.fixingSubgroup,
      a (σ * n, τ) = a (σ, τ) ∧ a (σ, τ * n) = a (σ, τ))
    (hcoc : ∀ σ τ υ, σ • a (τ, υ) * a (σ, τ * υ) = a (σ * τ, υ) * a (σ, τ)) :
    ∃ f : (K ≃ₐ[F] K) → M, (∀ σ, ∀ n ∈ L.toIntermediateField.fixingSubgroup, f (σ * n) = f σ) ∧
      ∀ σ τ, (σ • f τ) * f σ / f (σ * τ) = a (σ, τ) := by
  classical
  let res := AlgEquiv.restrictNormalHom (F := F) (K₁ := K) L.toIntermediateField
  let s := GaloisCohomology.Local.restrictSection (F := F) (K := K) L.toIntermediateField
  have hs : ∀ g, res (s g) = g :=
    GaloisCohomology.Local.restrictNormalHom_restrictSection L.toIntermediateField
  choose c' hc' using fun p : (L ≃ₐ[F] L) × (L ≃ₐ[F] L) => hv (s p.1) (s p.2)
  have hinv : ∀ {σ σ' τ τ' : K ≃ₐ[F] K}, res σ = res σ' → res τ = res τ' →
      a (σ, τ) = a (σ', τ') := fun hσ hτ =>
    GaloisCohomology.Local.eq_of_restrictNormal_eq hfin L.toIntermediateField le_rfl hσ hτ
  have hcoc' : c' ∈ groupCohomology.cocycles₂ V := by
    rw [groupCohomology.mem_cocycles₂_iff]
    intro g h j
    apply hΦ
    have e3 : Φ (V.ρ g (c' (h, j))) = Additive.ofMul (s g • a (s h, s j)) := by
      conv_lhs => rw [← hs g]
      rw [hequiv, hc']
      rfl
    have e1 : a (s (g * h), s j) = a (s g * s h, s j) :=
      hinv (by rw [hs, map_mul, hs, hs]) rfl
    have e2 : a (s g, s (h * j)) = a (s g, s h * s j) :=
      hinv rfl (by rw [hs, map_mul, hs, hs])
    rw [map_add, map_add, e3, hc' (g * h, j), hc' (g, h), hc' (g, h * j)]
    dsimp only
    rw [e1, e2, ← ofMul_mul, ← ofMul_mul]
    exact congrArg Additive.ofMul (hcoc (s g) (s h) (s j)).symm
  have hzero : groupCohomology.H2π V ⟨c', hcoc'⟩ = 0 := Subsingleton.elim _ _
  rw [groupCohomology.H2π_eq_zero_iff] at hzero
  obtain ⟨f', hf'⟩ := hzero
  have hf'' : ∀ g h, V.ρ g (f' h) - f' (g * h) + f' g = c' (g, h) := fun g h =>
    congrFun hf' (g, h)
  refine ⟨fun σ => (Φ (f' (res σ))).toMul, fun σ n hn => ?_, fun σ τ => ?_⟩
  · have hn' : res n = 1 := by
      rw [← MonoidHom.mem_ker, IntermediateField.restrictNormalHom_ker L.toIntermediateField]
      exact hn
    simp only [map_mul, hn', mul_one]
  · rw [hinv (σ' := s (res σ)) (τ' := s (res τ)) (hs _).symm (hs _).symm]
    apply Additive.ofMul.injective
    rw [← hc' (res σ, res τ), ← hf'', ofMul_div, ofMul_mul, ← hequiv, ofMul_toMul, ofMul_toMul,
      map_mul, map_add, map_sub]
    abel

end Descent

section Levels

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {M : Type u} [CommGroup M] [MulDistribMulAction (K ≃ₐ[F] K) M]

/-- Let `M` be exhausted by an increasing family of subgroups indexed by finite Galois
subextensions. If, above some level `L₀`, every 2-cocycle with values in the subgroup of a
level `L` and right invariant under the fixing subgroup of `L` is the coboundary of a
1-cochain right invariant under that subgroup, then every locally constant 2-cocycle is the
coboundary of a locally constant 1-cochain. -/
theorem vanishesTwo_of_levels (R : FiniteGaloisIntermediateField F K → Subgroup M)
    (hmono : ∀ L L', L ≤ L' → R L ≤ R L')
    (hex : ∀ x, ∃ L, x ∈ R L) (L₀ : FiniteGaloisIntermediateField F K)
    (h : ∀ L, L₀ ≤ L → ∀ a : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) → M, (∀ σ τ, a (σ, τ) ∈ R L) →
      (∀ σ τ, ∀ n ∈ L.toIntermediateField.fixingSubgroup,
        a (σ * n, τ) = a (σ, τ) ∧ a (σ, τ * n) = a (σ, τ)) →
      (∀ σ τ υ, σ • a (τ, υ) * a (σ, τ * υ) = a (σ * τ, υ) * a (σ, τ)) →
      ∃ f : (K ≃ₐ[F] K) → M,
        (∀ σ, ∀ n ∈ L.toIntermediateField.fixingSubgroup, f (σ * n) = f σ) ∧
        ∀ σ τ, (σ • f τ) * f σ / f (σ * τ) = a (σ, τ)) :
    CoeffComplex.VanishesTwo (K ≃ₐ[F] K) M := by
  classical
  intro a ha hcoc
  obtain ⟨L₁, hL₁⟩ := Endoscopy.Rigid.AnisotropicTorusH2.exists_finiteGalois_rightInvariant₂ F K ha
  have hfin : (Set.range a).Finite := ha.range_finite
  choose Lx hLx using hex
  let L := L₀ ⊔ L₁ ⊔ hfin.toFinset.sup Lx
  have hval : ∀ σ τ, a (σ, τ) ∈ R L := fun σ τ =>
    hmono _ _ (le_sup_of_le_right (Finset.le_sup (f := Lx)
      (hfin.mem_toFinset.mpr ⟨(σ, τ), rfl⟩))) (hLx _)
  have h₁ : L₁.toIntermediateField ≤ L.toIntermediateField :=
    show L₁ ≤ L from le_sup_of_le_left le_sup_right
  obtain ⟨f, hf, hδ⟩ := h L (le_sup_of_le_left le_sup_left) a hval
    (fun σ τ n hn => hL₁ σ τ n (IntermediateField.fixingSubgroup_le h₁ hn)) hcoc
  exact ⟨⟨f, GaloisCohomology.Local.isLocallyConstant_of_rightInvariant F K f
    L.toIntermediateField hf⟩, hδ⟩

end Levels

section Lattice

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

/-- For an anisotropic torus `T` split over a normal subextension `L` of a separable closure,
a cocharacter of `T_L` fixed by `Gal(L/F)` vanishes. -/
theorem levelCocharacter_eq_zero_of_fixed (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) (hTa : IsAnisotropic T.toGrp) (L : IntermediateField F K) [Normal F L]
    (hL : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp)
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T))
    (hx : ∀ g : L ≃ₐ[F] L, cocharacterLattice.galoisRepresentation F L T g x = x) : x = 0 := by
  have hinj := (cocharacterLattice.towerExtension_bijective F L K T hL).1
  apply hinj
  rw [map_zero]
  apply Endoscopy.Rigid.AnisotropicTorusH2.cocharacter_eq_zero_of_fixed F K T hT hTa
  intro σ
  rw [← cocharacterLattice.towerExtension_galois F L K T hL (σ.restrictNormal L) σ
    (fun y => (AlgEquiv.restrictNormal_commutes σ L y).symm), hx]

/-- The cocharacter lattice of an anisotropic torus at a normal splitting level `L` has no
nonzero vector invariant under `Gal(L/F)`. -/
theorem latticeRepresentation_eq_zero_of_fixed (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) (hTa : IsAnisotropic T.toGrp) (L : IntermediateField F K) [Normal F L]
    (hL : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp)
    (x : TorusPointsTensorGalois.latticeRepresentation F L T)
    (hx : ∀ g, (TorusPointsTensorGalois.latticeRepresentation F L T).ρ g x = x) :
    x = 0 :=
  levelCocharacter_eq_zero_of_fixed T hT hTa L hL x hx

end Lattice

namespace Adelic

open scoped Adelic
open Langlands.Tate (IntegralScalar)

variable {F : Type u} [Field F] [NumberField F] (U : CommGroupScheme (Spec (CommRingCat.of F)))

/-- If above some finite Galois level `L₀`, the classes of level `L` lie in the image of an
injective equivariant map from a representation of `Gal(L/F)` with vanishing second cohomology,
then the adelic classes of `U` have vanishing continuous second cohomology. -/
theorem vanishesTwo_of_reps [IsAffine U.toGrp.X.left] [LocallyOfFiniteType U.toGrp.X.hom]
    (L₀ : FiniteGaloisIntermediateField F (AlgebraicClosure F))
    (hrep : ∀ L : FiniteGaloisIntermediateField F (AlgebraicClosure F), L₀ ≤ L →
      ∃ (V : Rep.{u} IntegralScalar.{u} (L ≃ₐ[F] L)) (Φ : V.V →+ Additive (Classes U)),
        Subsingleton (groupCohomology V 2) ∧ Function.Injective Φ ∧
        (∀ (σ : Gal F) (v : V.V), Φ (V.ρ (AlgEquiv.restrictNormalHom L σ) v) =
          Additive.ofMul (σ • (Φ v).toMul)) ∧
        ∀ p, Additive.ofMul (levelClass U L p) ∈ Φ.range) :
    CoeffComplex.VanishesTwo (Gal F) (Classes U) := by
  refine vanishesTwo_of_levels (fun L => (levelClass U L).range) ?_ ?_ L₀ ?_
  · rintro L L' hLL' _ ⟨p, rfl⟩
    exact ⟨_, levelClass_inclusion U (E := L.toIntermediateField)
      (E' := L'.toIntermediateField) hLL' p⟩
  · intro x
    obtain ⟨L, p, hp⟩ := exists_levelClass_eq U x
    exact ⟨L, p, hp⟩
  · intro L hL a hval hfin hcoc
    obtain ⟨V, Φ, hV, hΦ, hequiv, hrange⟩ := hrep L hL
    refine exists_coboundary_of_rep L V hV Φ hΦ hequiv a (fun σ τ => ?_) hfin hcoc
    obtain ⟨p, hp⟩ := hval σ τ
    rw [← hp]
    exact hrange p

end Adelic

end Langlands.Stabilization.TwistedElliptic
