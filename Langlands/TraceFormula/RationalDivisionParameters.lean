import Langlands.Algebra.CentralSimple.NumberFieldLocalGlobalEmbeddingProof
import Langlands.Algebra.ReducedNormScalarExtension
import Langlands.CommutativeAlgebra.FiniteSeparableLiftedPolynomialModel
import Langlands.Global.CompletionPadic
import Langlands.JacquetLanglands.CorrespondenceInputs.RegularEllipticCorrespondenceProof

/-! # Realizing rational regular parameters in a division algebra -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1800
set_option maxHeartbeats 1600000

open CategoryTheory Polynomial NumberField
open scoped TensorProduct

namespace Langlands.TraceFormula

open Langlands.CentralSimple Langlands.CentralDivision Langlands.JacquetLanglands
open Langlands.Global Langlands.CommutativeAlgebra

section BaseChange

variable {F K A : Type} [Field F] [Field K] [Algebra F K] [Ring A] [Algebra F A]
  {n : ℕ} {P : F[X]}

/-- The regular representation of a monic quotient of degree `n` embeds its
scalar extension into an `n` by `n` matrix chart. -/
theorem exists_adjoinRootLocalEmbedding_of_split
    (hP : P.Monic) (hd : P.natDegree = n)
    (t : K ⊗[F] A ≃ₐ[K] Matrix (Fin n) (Fin n) K) :
    ∃ f : K ⊗[F] AdjoinRoot P →ₐ[K] K ⊗[F] A, Function.Injective f := by
  classical
  let basis := (AdjoinRoot.powerBasis' hP).basis
  let reindex := Matrix.reindexAlgEquiv K K (finCongr hd)
  let m := Algebra.leftMulMatrix (basis.baseChange K)
  exact ⟨t.symm.toAlgHom.comp (reindex.toAlgHom.comp m),
    t.symm.injective.comp (reindex.injective.comp
      (Algebra.leftMulMatrix_injective (basis.baseChange K)))⟩

/-- At a division place, an irreducible local characteristic polynomial of full
degree produces an embedding of the completed root field. -/
theorem exists_adjoinRootLocalEmbedding_of_elliptic
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (Δ : Type) [DivisionRing Δ] [Algebra K Δ] [FiniteDimensional K Δ] [Algebra.IsCentral K Δ]
    (t : K ⊗[F] A ≃ₐ[K] Δ) (hd : Module.finrank K Δ = n ^ 2)
    (g : GeneralLinear n K) (hg : IsRegularElliptic g)
    (hP : P.map (algebraMap F K) = (g : Matrix (Fin n) (Fin n) K).charpoly) :
    ∃ f : K ⊗[F] AdjoinRoot P →ₐ[K] K ⊗[F] A, Function.Injective f := by
  obtain ⟨u, hu⟩ := regularEllipticCorrespondence K Δ n hd g hg
  let p := P.map (algebraMap F K)
  let : Fact (Irreducible p) := ⟨show Irreducible (P.map (algebraMap F K)) from hP.symm ▸ hg.2⟩
  have hroot : aeval (u : Δ) p = 0 := by
    change aeval (u : Δ) (P.map (algebraMap F K)) = 0
    rw [hP, hu.2.2]
    exact aeval_reducedCharpoly _
  let R := Algebra.adjoin K ({u.val} : Set Δ)
  let x : R := ⟨u.val, Algebra.self_mem_adjoin_singleton K u.val⟩
  have hx : aeval x p = 0 := by
    apply (show Function.Injective R.val from Subtype.val_injective)
    rw [← aeval_algHom_apply, map_zero]
    exact hroot
  let j : AdjoinRoot p →ₐ[K] R := AdjoinRoot.liftAlgHom p (Algebra.ofId K R) x hx
  let e := adjoinRootBaseChangeEquiv F K P
  exact ⟨t.symm.toAlgHom.comp (R.val.comp (j.comp e.toAlgHom)),
    t.symm.injective.comp (Subtype.val_injective.comp (j.injective.comp e.injective))⟩

/-- An irreducible localization of a monic separable polynomial with nonzero
constant term gives the same embedding through its companion matrix. -/
theorem exists_adjoinRootLocalEmbedding_of_irreducible
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (Δ : Type) [DivisionRing Δ] [Algebra K Δ] [FiniteDimensional K Δ] [Algebra.IsCentral K Δ]
    (t : K ⊗[F] A ≃ₐ[K] Δ) (hd : Module.finrank K Δ = n ^ 2)
    (hm : P.Monic) (hs : P.Separable) (hdeg : P.natDegree = n) (h0 : P.coeff 0 ≠ 0)
    (hi : Irreducible (P.map (algebraMap F K))) :
    ∃ f : K ⊗[F] AdjoinRoot P →ₐ[K] K ⊗[F] A, Function.Injective f := by
  let p := P.map (algebraMap F K)
  have hp0 : p.coeff 0 ≠ 0 := by
    rw [show p.coeff 0 = algebraMap F K (P.coeff 0) from Polynomial.coeff_map _ _]
    exact (_root_.map_ne_zero (algebraMap F K)).2 h0
  obtain ⟨g, hg⟩ := exists_generalLinear_charpoly_eq p (hm.map _)
    ((hm.natDegree_map _).trans hdeg) hp0
  have hge : IsRegularElliptic g := by
    change ((g : Matrix (Fin n) (Fin n) K).charpoly.Separable ∧
      Irreducible (g : Matrix (Fin n) (Fin n) K).charpoly)
    rw [hg]
    exact ⟨hs.map, hi⟩
  exact exists_adjoinRootLocalEmbedding_of_elliptic Δ t hd g hge hg.symm

end BaseChange

section Infinite

variable {F A : Type} [Field F] [NumberField F] [Ring A] [Algebra F A] {n : ℕ}

/-- Evaluating the infinite adelic matrix chart at a place gives its local chart. -/
def infiniteCompletionMatrixChart
    (t : InfiniteAdeleRing F ⊗[F] A ≃ₐ[InfiniteAdeleRing F]
      Matrix (Fin n) (Fin n) (InfiniteAdeleRing F))
    (v : NumberField.InfinitePlace F) : v.Completion ⊗[F] A ≃ₐ[v.Completion]
      Matrix (Fin n) (Fin n) v.Completion := by
  let R := InfiniteAdeleRing F
  let K := v.Completion
  let : Algebra R K := (Pi.evalRingHom (fun w : NumberField.InfinitePlace F => w.Completion) v).toAlgebra
  let : IsScalarTower F R K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let base : K ⊗[F] A ≃ₐ[K] K ⊗[R] (R ⊗[F] A) :=
    AlgEquiv.ofLinearEquiv (TensorProduct.AlgebraTensorModule.cancelBaseChange F R K K A).symm
      (by simp [Algebra.TensorProduct.one_def])
      (LinearMap.map_mul_of_map_mul_tmul fun _ _ _ _ => by simp)
  let extended := Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) t
  let matrix : K ⊗[R] Matrix (Fin n) (Fin n) R ≃ₐ[K] Matrix (Fin n) (Fin n) K :=
    AlgEquiv.ofRingEquiv (f := (matrixEquivTensor (Fin n) R K).symm.toRingEquiv) fun k => by
      change (matrixEquivTensor (Fin n) R K).symm (k ⊗ₜ[R] (1 : Matrix (Fin n) (Fin n) R)) =
        algebraMap K (Matrix (Fin n) (Fin n) K) k
      rw [matrixEquivTensor_apply_symm,
        Matrix.map_one _ (map_zero (algebraMap R K)) (map_one (algebraMap R K)),
        Algebra.algebraMap_eq_smul_one]
  exact base.trans (extended.trans matrix)

end Infinite

section Global

variable {F A : Type} [Field F] [NumberField F] [DivisionRing A] [Algebra F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  {n : ℕ} {P : F[X]}

/-- Local embeddings of the completed root fields realize the rational polynomial
as a reduced characteristic polynomial. -/
theorem exists_rational_reducedCharpoly_of_localEmbeddings
    (hdim : Module.finrank F A = n ^ 2) (hP : P.Monic) (hirr : Irreducible P)
    (hd : P.natDegree = n)
    (hloc : ∀ v : Place F,
      ∃ f : placeCompletion F v ⊗[F] AdjoinRoot P →ₐ[placeCompletion F v] placeCompletion F v ⊗[F] A,
        Function.Injective f) :
    ∃ a : A, reducedCharpoly F A a = P := by
  let : Fact (Irreducible P) := ⟨hirr⟩
  let L := AdjoinRoot P
  let pb := AdjoinRoot.powerBasis' hP
  let : FiniteDimensional F L := pb.finite
  have hdL : Module.finrank F L = n := pb.finrank.trans hd
  obtain ⟨ι⟩ := numberFieldLocalGlobalEmbedding F F A L (hdL.symm ▸ hdim) (by
    intro v
    obtain ⟨f, hf⟩ := hloc v
    refine ⟨f, hf, fun c => ?_⟩
    let K := placeCompletion F v
    have hScalar (B : Type) [Ring B] [Algebra F B] :
        (1 : K) ⊗ₜ[F] algebraMap F B c = algebraMap K (K ⊗[F] B) (algebraMap F K c) := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one c,
        ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, Algebra.algebraMap_self_apply]
    change f ((1 : K) ⊗ₜ[F] algebraMap F L c) = (1 : K) ⊗ₜ[F] algebraMap F A c
    rw [hScalar L, hScalar A, AlgHom.commutes])
  let a := ι (AdjoinRoot.root P)
  have hmin : minpoly F a = P := by
    rw [minpoly.algHom_eq ι ι.injective, AdjoinRoot.minpoly_root hP.ne_zero,
      hP.leadingCoeff, inv_one, map_one, mul_one]
  have hdim' : Module.finrank F A = n * n := hdim.trans (sq n)
  have hred : reducedDegree F A = n :=
    Nat.mul_self_inj.mp ((finrank_eq_reducedDegree_mul_self F A).symm.trans hdim')
  have heq := Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (Algebra.IsIntegral.isIntegral a)) (reducedCharpoly_monic F A a)
    (minpoly_dvd_reducedCharpoly F A a) (by rw [reducedCharpoly_natDegree, hmin, hd, hred])
  exact ⟨a, heq.trans hmin⟩

variable {v w : Langlands.Global.FinitePlace F} {Δ₁ Δ₂ : Type} [DivisionRing Δ₁] [DivisionRing Δ₂]
  [Algebra (FiniteCompletion F v) Δ₁] [Algebra (FiniteCompletion F w) Δ₂]
  [FiniteDimensional (FiniteCompletion F v) Δ₁] [FiniteDimensional (FiniteCompletion F w) Δ₂]
  [Algebra.IsCentral (FiniteCompletion F v) Δ₁] [Algebra.IsCentral (FiniteCompletion F w) Δ₂]

/-- An irreducible regular polynomial that remains irreducible at both division
places occurs in the rational division algebra. -/
theorem exists_rational_reducedCharpoly_of_irreducible_at_division_places
    (hdim : Module.finrank F A = n ^ 2) (hm : P.Monic) (hi : Irreducible P)
    (hs : P.Separable) (hd : P.natDegree = n) (h0 : P.coeff 0 ≠ 0)
    (t₁ : FiniteCompletion F v ⊗[F] A ≃ₐ[FiniteCompletion F v] Δ₁)
    (t₂ : FiniteCompletion F w ⊗[F] A ≃ₐ[FiniteCompletion F w] Δ₂)
    (h₁ : Irreducible (P.map (algebraMap F (FiniteCompletion F v))))
    (h₂ : Irreducible (P.map (algebraMap F (FiniteCompletion F w))))
    (s : ∀ p : Langlands.Global.FinitePlace F, p ≠ v → p ≠ w →
      FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p] Matrix (Fin n) (Fin n) (FiniteCompletion F p))
    (sInf : InfiniteAdeleRing F ⊗[F] A ≃ₐ[InfiniteAdeleRing F]
      Matrix (Fin n) (Fin n) (InfiniteAdeleRing F)) :
    ∃ a : A, reducedCharpoly F A a = P := by
  refine exists_rational_reducedCharpoly_of_localEmbeddings hdim hm hi hd ?_
  have hDiv (p : Langlands.Global.FinitePlace F) (Δ : Type)
      [DivisionRing Δ] [Algebra (FiniteCompletion F p) Δ]
      [FiniteDimensional (FiniteCompletion F p) Δ] [Algebra.IsCentral (FiniteCompletion F p) Δ]
      (t : FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p] Δ)
      (hir : Irreducible (P.map (algebraMap F (FiniteCompletion F p)))) :
      ∃ f : FiniteCompletion F p ⊗[F] AdjoinRoot P →ₐ[FiniteCompletion F p]
        FiniteCompletion F p ⊗[F] A, Function.Injective f := by
    let : ValuativeRel (FiniteCompletion F p) := (CompletionPadic.topologicalData p).valuativeRel
    let : IsNonarchimedeanLocalField (FiniteCompletion F p) :=
      (CompletionPadic.topologicalData p).localField
    have hn : Module.finrank (FiniteCompletion F p) Δ = n ^ 2 :=
      t.toLinearEquiv.finrank_eq.symm.trans (Module.finrank_baseChange.trans hdim)
    exact exists_adjoinRootLocalEmbedding_of_irreducible Δ t hn hm hs hd h0 hir
  intro p
  rcases p with p | p
  · exact exists_adjoinRootLocalEmbedding_of_split (K := p.Completion) hm hd
      (infiniteCompletionMatrixChart sInf p)
  · by_cases hv : p = v
    · subst p
      exact hDiv v Δ₁ t₁ h₁
    by_cases hw : p = w
    · subst p
      exact hDiv w Δ₂ t₂ h₂
    exact exists_adjoinRootLocalEmbedding_of_split (K := FiniteCompletion F p) hm hd (s p hv hw)

end Global

end Langlands.TraceFormula
