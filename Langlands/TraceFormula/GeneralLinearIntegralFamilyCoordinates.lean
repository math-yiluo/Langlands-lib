import Langlands.TraceFormula.GeneralLinearBaseChangeLocal
import Langlands.Global.AdelicGroupCoordinateOpen

/-!
# Coordinates on the points of `Res_{L/K} GL_n`

Let `L/K` be a finite extension of fields and `W = Res_{L/K} GL_n`.  This module identifies
`W(A)` with `GL_n(A ⊗_K L)` naturally in the `K`-algebra `A` (`weilPointsEquiv`), and, for a
`K`-basis `b` of `L`, writes elements of `A ⊗_K L` in the `A`-basis `1 ⊗ b_j`
(`Algebra.TensorProduct.basis`), naturally in `A`.

When `K` and `L` are number fields and every `b_j` is an algebraic integer, at almost every
finite place `v` of `K` an element of `E_v = K_v ⊗_K L` lies in the integers `O_{E_v}`
(`localIntegers`) exactly when its coordinates lie in `O_v`
(`eventually_mem_localIntegers_iff`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField Filter IsDedekindDomain
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.AdelicGroupAutomorphism

local instance generalLinearIntegralFamilyCoordinatesIsAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance generalLinearIntegralFamilyCoordinatesSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

set_option hygiene false in
/-- The `GL_n` group scheme over `K`, for the bound variables `K` and `n`. -/
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

set_option hygiene false in
/-- The Weil restriction `Res_{L/K} GL_n`, for the bound variables `K`, `L` and `n`. -/
local notation "Wₙ" => weilGroup K L GLₙ

namespace GeneralLinearIntegralFamily

set_option backward.isDefEq.respectTransparency false

section Points

variable (K : Type u) [Field K] (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L]
  (n : ℕ)

/-- The points of `W = Res_{L/K} GL_n` over a `K`-algebra `A` as `GL_n(A ⊗_K L)`: the
Library's identification `W(A) ≃ GL_n(L ⊗_K A)` followed by the exchange of the factors. -/
def weilPointsEquiv (A : CommAlgCat.{u} (CommRingCat.of K)) :
    (Wₙ).affinePoints A ≃* GL (Fin n) (A ⊗[K] L) :=
  (AffineWeil.unitGroundPointsEquiv K L GLₙ A).trans
    ((GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of K)
        (CommAlgCat.of K (L ⊗[K] A))).trans
      (Units.mapEquiv (Algebra.TensorProduct.comm K L A).toRingEquiv.mapMatrix.toMulEquiv))

/-- At a completion `K_i`, `weilPointsEquiv` is `localPointsEquiv`. -/
theorem weilPointsEquiv_placeCompletion [NumberField K] (i : Place K)
    (p : PlaceGroupPoints K Wₙ i) :
    weilPointsEquiv K L n (placeCompletion K i) p = localPointsEquiv K L n i p :=
  rfl

/-- The Library's identification `W(A) ≃ GL_n(L ⊗_K A)` (`AffineWeil.unitGroundPointsEquiv`)
is natural in the `K`-algebra `A`: a homomorphism `a : A → B` acts on the right through
`id_L ⊗ a`. -/
theorem unitGroundPointsEquiv_naturality
    {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (a : A →ₐ[K] B) (q : (Wₙ).affinePoints (CommAlgCat.of K A)) :
    AffineWeil.unitGroundPointsEquiv K L GLₙ (CommAlgCat.of K B)
        ((Wₙ).affinePointMap (CommAlgCat.ofHom a) q) =
      (GLₙ).affinePointMap (CommAlgCat.ofHom
        ((Algebra.TensorProduct.lTensor (S := L) L a).restrictScalars K))
        (AffineWeil.unitGroundPointsEquiv K L GLₙ (CommAlgCat.of K A) q) := by
  let eB := affinePointsBaseChangeMulEquiv K L (L ⊗[K] B) GLₙ
  apply eB.injective
  have h := AffineWeil.pointsEquiv_naturality K L (AffineWeil.unitBaseChange K L GLₙ) a q
  change eB (eB.symm (AffineWeil.pointsEquiv K L (AffineWeil.unitBaseChange K L GLₙ)
    (CommAlgCat.of K B) ((Wₙ).affinePointMap (CommAlgCat.ofHom a) q))) = _
  rw [MulEquiv.apply_symm_apply]
  change _ = affinePointsBaseChangeMulEquiv K L (L ⊗[K] B) GLₙ _
  rw [← affinePointsBaseChangeMulEquiv_naturality]
  simpa only [AffineWeil.unitGroundPointsEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
    using h

/-- `weilPointsEquiv` is natural: a `K`-algebra homomorphism `f : A → B` acts on
`GL_n(A ⊗_K L)` entrywise through `f ⊗ id_L`. -/
theorem weilPointsEquiv_naturality
    {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (p : (Wₙ).affinePoints (CommAlgCat.of K A)) (a c : Fin n) :
    weilPointsEquiv K L n (CommAlgCat.of K B) ((Wₙ).affinePointMap (CommAlgCat.ofHom f) p) a c =
      Algebra.TensorProduct.map f (AlgHom.id K L)
        (weilPointsEquiv K L n (CommAlgCat.of K A) p a c) := by
  simp only [weilPointsEquiv, MulEquiv.trans_apply]
  rw [unitGroundPointsEquiv_naturality]
  change (Algebra.TensorProduct.comm K L B) (GroupScheme.GeneralLinear.affinePointsEquiv (Fin n)
      (CommRingCat.of K) (CommAlgCat.of K (L ⊗[K] B)) ((algSpec (CommRingCat.of K)).map
        (CommAlgCat.ofHom ((Algebra.TensorProduct.lTensor (S := L) L f).restrictScalars K)).op ≫
          _) a c) = _
  rw [GroupScheme.GeneralLinear.affinePointsEquiv_naturality]
  change (Algebra.TensorProduct.comm K L B)
      (Algebra.TensorProduct.lTensor (S := L) L f _) =
    Algebra.TensorProduct.map f (AlgHom.id K L) ((Algebra.TensorProduct.comm K L A) _)
  generalize GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of K)
    (CommAlgCat.of K (L ⊗[K] A)) (AffineWeil.unitGroundPointsEquiv K L GLₙ (CommAlgCat.of K A) p)
    a c = z
  induction z using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `weilPointsEquiv` is natural, for the inverse matrix. -/
theorem weilPointsEquiv_inv_naturality
    {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (p : (Wₙ).affinePoints (CommAlgCat.of K A)) (a c : Fin n) :
    (weilPointsEquiv K L n (CommAlgCat.of K B)
        ((Wₙ).affinePointMap (CommAlgCat.ofHom f) p))⁻¹ a c =
      Algebra.TensorProduct.map f (AlgHom.id K L)
        ((weilPointsEquiv K L n (CommAlgCat.of K A) p)⁻¹ a c) := by
  simpa only [map_inv] using weilPointsEquiv_naturality K L n f p⁻¹ a c

end Points

section Basis

variable (K : Type u) [Field K] (L : Type u) [Field L] [Algebra K L]
  {J : Type u} (b : Module.Basis J K L)

/-- The coordinates of `A ⊗_K L` in the `A`-basis `1 ⊗ b_j` are natural in `A`. -/
theorem basis_repr_map {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (z : A ⊗[K] L) (j : J) :
    (Algebra.TensorProduct.basis B b).repr (Algebra.TensorProduct.map f (AlgHom.id K L) z) j =
      f ((Algebra.TensorProduct.basis A b).repr z j) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.basis_repr_tmul, Finsupp.smul_apply, Finsupp.mapRange_apply,
      smul_eq_mul, map_mul, AlgHom.commutes]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

end Basis

section Integral

variable (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
  [Algebra K L]

/-- `L` has a `K`-basis made of algebraic integers. -/
theorem exists_basis_integral :
    ∃ (J : Type u) (_ : Fintype J) (b : Module.Basis J K L), ∀ j, ∃ y : 𝓞 L, (y : L) = b j := by
  obtain ⟨s, hs, hspan, hli⟩ := exists_linearIndependent K (Set.range (integralBasis L))
  have htop : Submodule.span K (Set.range (integralBasis L)) = ⊤ :=
    Submodule.span_eq_top_of_span_eq_top ℚ K _ (integralBasis L).span_eq
  have hfin : s.Finite := (Set.finite_range _).subset hs
  refine ⟨s, hfin.fintype, Module.Basis.mk hli (by rw [Subtype.range_coe, hspan, htop]),
    fun j => ?_⟩
  obtain ⟨m, hm⟩ := hs j.2
  refine ⟨RingOfIntegers.basis L m, ?_⟩
  rw [Module.Basis.mk_apply, ← hm, integralBasis_apply]

variable {K L} {J : Type u} [Fintype J] (b : Module.Basis J K L)

/-- Every element of the integers `O_{E_v}` is an `O_v`-linear combination of the `1 ⊗ β_m`,
for the `ℤ`-basis `β = RingOfIntegers.basis L` of `𝓞 L`. -/
theorem localIntegers_eq_range (v : Global.FinitePlace K) :
    ∀ z ∈ localIntegers K L v, ∃ c : Module.Free.ChooseBasisIndex ℤ (𝓞 L) →
        v.adicCompletionIntegers K,
      z = ∑ m, (show placeCompletion K (.inr v) from (c m : v.adicCompletion K)) •
        (show LocalBaseChangeAlgebra K L (.inr v) from
          (1 : placeCompletion K (.inr v)) ⊗ₜ[K] ((RingOfIntegers.basis L m : 𝓞 L) : L)) := by
  let R := placeCompletion K (.inr v)
  let E := LocalBaseChangeAlgebra K L (.inr v)
  let O : Subring R := (v.adicCompletionIntegers K).toSubring
  let : Algebra O E := Algebra.compHom E O.subtype
  let g : 𝓞 L →ₐ[ℤ] E :=
    ((Algebra.TensorProduct.includeRight (R := K) (A := R) (B := L)).toRingHom.comp
      (algebraMap (𝓞 L) L)).toIntAlgHom
  let β := RingOfIntegers.basis L
  let a : Module.Free.ChooseBasisIndex ℤ (𝓞 L) → E := fun j => g (β j)
  let fO := Fintype.linearCombination O a
  have hspan : g.range.toSubmodule = Submodule.span ℤ (Set.range a) := by
    calc
      g.range.toSubmodule = (⊤ : Submodule ℤ (𝓞 L)).map g.toLinearMap := by
        rw [Submodule.map_top]
        rfl
      _ = _ := by
        rw [← β.span_eq, Submodule.map_span, ← Set.range_comp]
        rfl
  have hadjoin : (Algebra.adjoin O (g.range : Set E)).toSubring = localIntegers K L v := by
    rw [Algebra.adjoin_eq_ring_closure]
    rfl
  have hrange : (localIntegers K L v : Set E) = (LinearMap.range fO : Set E) := by
    rw [Fintype.range_linearCombination, ← g.range.adjoin_eq_span_of_eq_span O hspan]
    exact congrArg (fun S : Subring E => (S : Set E)) hadjoin.symm
  intro z hz
  have hz' : z ∈ (LinearMap.range fO : Set E) := hrange ▸ hz
  obtain ⟨c, rfl⟩ := hz'
  refine ⟨fun m => ⟨(c m : R), (c m).property⟩, ?_⟩
  simp only [fO, Fintype.linearCombination_apply]
  rfl

/-- At almost every finite place `v`, the coordinates in the basis `1 ⊗ b_j` of every element
of `O_{E_v}` lie in `O_v`. -/
theorem eventually_repr_mem_of_mem_localIntegers :
    ∀ᶠ v : Global.FinitePlace K in cofinite, ∀ z ∈ localIntegers K L v, ∀ j,
      (Algebra.TensorProduct.basis (placeCompletion K (.inr v)) b).repr z j ∈
        v.adicCompletionIntegers K := by
  have hc : ∀ᶠ v : Global.FinitePlace K in cofinite, ∀ m : Module.Free.ChooseBasisIndex ℤ (𝓞 L),
      ∀ j, (algebraMap K (placeCompletion K (.inr v))
        (b.repr ((RingOfIntegers.basis L m : 𝓞 L) : L) j)) ∈ v.adicCompletionIntegers K := by
    refine eventually_all.mpr fun m => eventually_all.mpr fun j => ?_
    exact (algebraMap K (FiniteAdeles K) (b.repr ((RingOfIntegers.basis L m : 𝓞 L) : L) j)).2
  refine hc.mono fun v hv z hz j => ?_
  let O : Subring (placeCompletion K (.inr v)) := (v.adicCompletionIntegers K).toSubring
  change _ ∈ O
  obtain ⟨c, rfl⟩ := localIntegers_eq_range v z hz
  rw [map_sum, Finset.sum_apply']
  refine sum_mem fun m _ => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  refine mul_mem (c m).property ?_
  change (Algebra.TensorProduct.basis (placeCompletion K (.inr v)) b).repr
    ((1 : placeCompletion K (.inr v)) ⊗ₜ[K] ((RingOfIntegers.basis L m : 𝓞 L) : L)) j ∈ _
  rw [Algebra.TensorProduct.basis_repr_tmul, Finsupp.smul_apply, Finsupp.mapRange_apply,
    one_smul]
  exact hv m j

omit [NumberField L] in
/-- If every `b_j` is an algebraic integer, an element of `E_v` whose coordinates in the basis
`1 ⊗ b_j` lie in `O_v` lies in `O_{E_v}`. -/
theorem mem_localIntegers_of_repr_mem (hb : ∀ j, ∃ y : 𝓞 L, (y : L) = b j)
    (v : Global.FinitePlace K)
    (z : LocalBaseChangeAlgebra K L (.inr v))
    (hz : ∀ j, (Algebra.TensorProduct.basis (placeCompletion K (.inr v)) b).repr z j ∈
      v.adicCompletionIntegers K) :
    z ∈ localIntegers K L v := by
  rw [← (Algebra.TensorProduct.basis (placeCompletion K (.inr v)) b).sum_repr z]
  refine sum_mem fun j _ => ?_
  rw [Algebra.smul_def]
  obtain ⟨y, hy⟩ := hb j
  refine mul_mem (Subring.subset_closure (Or.inl ⟨⟨_, hz j⟩, rfl⟩))
    (Subring.subset_closure (Or.inr ⟨y, ?_⟩))
  rw [Algebra.TensorProduct.basis_apply]
  show (1 : placeCompletion K (.inr v)) ⊗ₜ[K] ((y : 𝓞 L) : L) = _
  rw [hy]

/-- At almost every finite place `v`, if every `b_j` is an algebraic integer, an element of
`E_v` lies in `O_{E_v}` exactly when its coordinates in the basis `1 ⊗ b_j` lie in `O_v`. -/
theorem eventually_mem_localIntegers_iff (hb : ∀ j, ∃ y : 𝓞 L, (y : L) = b j) :
    ∀ᶠ v : Global.FinitePlace K in cofinite, ∀ z : LocalBaseChangeAlgebra K L (.inr v),
      z ∈ localIntegers K L v ↔ ∀ j,
        (Algebra.TensorProduct.basis (placeCompletion K (.inr v)) b).repr z j ∈
          v.adicCompletionIntegers K :=
  (eventually_repr_mem_of_mem_localIntegers b).mono fun v hv z =>
    ⟨fun hz => hv z hz, mem_localIntegers_of_repr_mem b hb v z⟩

end Integral

end GeneralLinearIntegralFamily

end Langlands.TraceFormula
