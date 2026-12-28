import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.TensorProduct.Nontrivial
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Common complex specializations of two dominant families. -/
noncomputable section
open scoped Classical TensorProduct
namespace Langlands.Stabilization.StandardModel.CommonSpecialization

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  [Algebra ℂ R] [Algebra ℂ A] [Algebra ℂ B]

theorem point (S : Type) [CommRing S] [Algebra ℂ S] [Algebra.FiniteType ℂ S]
    [Nontrivial S] : Nonempty (S →ₐ[ℂ] ℂ) := by
  obtain ⟨I,hI⟩ := Ideal.exists_maximal S
  let _ : Field (S ⧸ I) := Ideal.Quotient.field I
  let _ : Module.Finite ℂ (S ⧸ I) := finite_of_finite_type_of_isJacobsonRing _ _
  let φ : (S ⧸ I) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  exact ⟨φ.comp (Ideal.Quotient.mkₐ ℂ I)⟩

theorem prime [IsDomain R] (f : R →ₐ[ℂ] A) (hf : Function.Injective f) :
    ∃ I : Ideal A, I.IsPrime ∧ Function.Injective ((Ideal.Quotient.mkₐ ℂ I).comp f) := by
  let M := (⊥ : Ideal R).primeCompl.map f
  have hd : Disjoint ((⊥ : Ideal A) : Set A) (M : Set A) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨r,hr,rfl⟩
    exact hr (Ideal.mem_bot.mpr (hf ((Ideal.mem_bot.mp h).trans (map_zero f).symm)))
  obtain ⟨I,hI,_,h⟩ := Ideal.exists_le_prime_disjoint _ M hd
  refine ⟨I,hI,(injective_iff_map_eq_zero _).mpr ?_⟩
  intro r hr
  have hm : f r ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hr
  by_contra hn
  exact Set.disjoint_left.mp h hm ⟨r,fun h => hn (Ideal.mem_bot.mp h),rfl⟩

variable [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ B]

private theorem domains [IsDomain A] [IsDomain B]
    (f : R →ₐ[ℂ] A) (g : R →ₐ[ℂ] B) (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ (a : A →ₐ[ℂ] ℂ) (b : B →ₐ[ℂ] ℂ), ∀ r, a (f r) = b (g r) := by
  let _ := f.toRingHom.toAlgebra
  let _ := g.toRingHom.toAlgebra
  let _ := IsScalarTower.of_algHom f
  let _ := IsScalarTower.of_algHom g
  have : Algebra.FiniteType R B := .of_restrictScalars_finiteType ℂ R B
  have : Nontrivial (A ⊗[R] B) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain R A B hf hg
  have : Algebra.FiniteType ℂ (A ⊗[R] B) :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℂ A)
      (inferInstance : Algebra.FiniteType A (A ⊗[R] B))
  obtain ⟨φ⟩ := point (A ⊗[R] B)
  let l : A →ₐ[R] A ⊗[R] B := Algebra.TensorProduct.includeLeft
  let r : B →ₐ[R] A ⊗[R] B := Algebra.TensorProduct.includeRight
  refine ⟨φ.comp (l.restrictScalars ℂ),φ.comp (r.restrictScalars ℂ),fun x => ?_⟩
  exact congrArg φ ((l.commutes x).trans (r.commutes x).symm)

theorem overlap [IsDomain R] (f : R →ₐ[ℂ] A) (g : R →ₐ[ℂ] B)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ (a : A →ₐ[ℂ] ℂ) (b : B →ₐ[ℂ] ℂ), ∀ r, a (f r) = b (g r) := by
  obtain ⟨I,hI,hi⟩ := prime f hf
  obtain ⟨J,hJ,hj⟩ := prime g hg
  obtain ⟨a,b,h⟩ := domains _ _ hi hj
  exact ⟨a.comp (Ideal.Quotient.mkₐ ℂ I),b.comp (Ideal.Quotient.mkₐ ℂ J),h⟩

end Langlands.Stabilization.StandardModel.CommonSpecialization
