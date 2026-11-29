import Langlands.TraceFormula.GeneralLinearIntegralFamilyTopologyStatement
import Langlands.TraceFormula.GeneralLinearIntegralFamilyCoordinates
import Langlands.GroupScheme.GeneralLinearPointTopology

/-!
# Proof of `GeneralLinearIntegralFamilyTopologyStatement`

Let `L/K` be a finite extension of number fields, `GLₙ = GL_n` over `K` and
`Wₙ = Res_{L/K} GL_n`.  The theorem `generalLinearIntegralFamilyTopology` proves
`GeneralLinearIntegralFamilyTopologyStatement` from three results of this module:

* `isOpen_glIntegral`: the adelic points of `GLₙ` with components in `GL_n(O_v)` outside a
  set `T` of places form an open set.  At every finite place, `GL_n(O_v)` is cut out by
  integrality of the regular functions "matrix entry" and "inverse matrix entry", so
  `AdelicGroupPoints.isOpen_forall_atPlace_mem` applies.
* `isOpen_weilIntegral`: the same for `Wₙ` and `GL_n(O_{E_v})`.  For a `K`-basis `b` of `L`
  made of algebraic integers, the coordinates in the basis `1 ⊗ b_m` of the entries of a
  matrix in `GL_n(A ⊗_K L) = Wₙ(A)` and of its inverse are natural in `A`, hence evaluations
  of regular functions of `Wₙ` (`exists_weilCoordinate`).  At almost every finite place they
  cut out `GL_n(O_{E_v})` (`eventually_mem_localIntegers_iff`).
* `isUniformlyIntegral_localIntegralFamily`: every regular function of `Wₙ` is integral on
  `GL_n(O_{E_v})` at almost every finite place `v`.  Let `R ⊆ ∏_{(v, k)} K_v`, over the pairs
  of a finite place `v` and `k ∈ GL_n(O_{E_v})`, be the `K`-algebra of families that lie in
  `O_v` at almost every `v` for all `k` (`uniformSubalgebra`).  The coordinates of all the
  `k` and `k⁻¹` together are elements of `R`; they give a point `Q ∈ Wₙ(R)` whose image under
  every evaluation `R → K_v` at `(v, k)` is `k` (`exists_uniformPoint`).  For a regular
  function `a`, the value `a(Q) ∈ R` is the family `(a(k))_{(v, k)}`, which therefore lies in
  `O_v` for all `k` at almost every `v`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField Filter IsDedekindDomain
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.AdelicGroupAutomorphism

local instance generalLinearIntegralFamilyProofIsAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance generalLinearIntegralFamilyProofSmooth (K : Type u) [Field K] (n : ℕ) :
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
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 400000

section GeneralLinear

variable (K : Type u) [Field K] [NumberField K] (n : ℕ)

/-- The entry and inverse-entry coordinate functions of `GL_n`. -/
def glCoordinate (j : Bool × Fin n × Fin n) : Γ((GLₙ).X.left, ⊤) :=
  if j.1 then GroupScheme.GeneralLinear.entrySection (Fin n) (CommRingCat.of K) j.2.1 j.2.2
  else GroupScheme.GeneralLinear.inverseEntrySection (Fin n) (CommRingCat.of K) j.2.1 j.2.2

/-- The adelic points of `GL_n` integral outside a set `T` of places form an open set. -/
theorem isOpen_glIntegral (T : Set (Place K)) :
    IsOpen {x : AdelicGroupPoints K GLₙ |
      ∀ i : Place K, i ∉ T → atPlace K GLₙ i x ∈ glIntegralFamily K n i} := by
  refine isOpen_forall_atPlace_mem K GLₙ (fun i => (glIntegralFamily K n i : Set _)) ?_
    (glCoordinate K n) ?_ T
  · rintro (w | v)
    · exact isOpen_univ
    · exact isOpen_glIntegralSubgroup K n v
  · refine Eventually.of_forall fun v k => ?_
    change localGLEquiv K n (.inr v) k ∈ Langlands.GeneralLinearGroup.integralSubgroup (Fin n)
      (show Subring (placeCompletion K (.inr v)) from (v.adicCompletionIntegers K).toSubring) ↔ _
    rw [Langlands.GeneralLinearGroup.mem_integralSubgroup]
    simp only [Prod.forall, Bool.forall_bool, glCoordinate, ↓reduceIte, Bool.false_eq_true,
      localGLEquiv, ← GroupScheme.GeneralLinear.affinePointsEquiv_entry_evaluation,
      ← GroupScheme.GeneralLinear.affinePointsEquiv_inverseEntry_evaluation]
    exact and_comm

end GeneralLinear

section WeilOpen

variable (K : Type u) [Field K] (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L]
  (n : ℕ) {J : Type u} (b : Module.Basis J K L)

/-- The coordinates of a point of `W(A) = GL_n(A ⊗_K L)`: for `j = (e, a, c, m)`, the
`m`-th coordinate in the `A`-basis `1 ⊗ b_m` of the `(a, c)` entry of the matrix (`e = true`)
or of its inverse (`e = false`). -/
def weilCoordinateMap (j : Bool × Fin n × Fin n × J) (A : CommAlgCat.{u} (CommRingCat.of K))
    (p : (Wₙ).affinePoints A) : A :=
  (Algebra.TensorProduct.basis A b).repr
    (if j.1 then weilPointsEquiv K L n A p j.2.1 j.2.2.1
      else (weilPointsEquiv K L n A p)⁻¹ j.2.1 j.2.2.1) j.2.2.2

/-- The coordinate maps `weilCoordinateMap` are natural in the algebra. -/
theorem weilCoordinateMap_natural (j : Bool × Fin n × Fin n × J)
    (A B : CommAlgCat.{u} (CommRingCat.of K)) (f : A ⟶ B) (p : (Wₙ).affinePoints A) :
    weilCoordinateMap K L n b j B ((Wₙ).affinePointMap f p) =
      f (weilCoordinateMap K L n b j A p) := by
  rcases j with ⟨_ | _, a, c, m⟩
  · exact (congrArg (fun z => (Algebra.TensorProduct.basis B b).repr z m)
      (weilPointsEquiv_inv_naturality K L n f.hom p a c)).trans
      (basis_repr_map K L b f.hom _ m)
  · exact (congrArg (fun z => (Algebra.TensorProduct.basis B b).repr z m)
      (weilPointsEquiv_naturality K L n f.hom p a c)).trans
      (basis_repr_map K L b f.hom _ m)

/-- The coordinate maps `weilCoordinateMap` are evaluations of regular functions of `W`. -/
theorem exists_weilCoordinate :
    ∃ a : Bool × Fin n × Fin n × J → Γ((Wₙ).X.left, ⊤),
      ∀ j (A : CommAlgCat.{u} (CommRingCat.of K)) (p : (Wₙ).affinePoints A),
        (Wₙ).affinePointEvaluation A p (a j) = weilCoordinateMap K L n b j A p := by
  choose a ha using fun j => exists_regularFunction_of_natural Wₙ
    (weilCoordinateMap K L n b j) (weilCoordinateMap_natural K L n b j)
  exact ⟨a, ha⟩

/-- The adelic points of `W` integral outside a set `T` of places form an open set. -/
theorem isOpen_weilIntegral [NumberField K] [NumberField L] (T : Set (Place K)) :
    IsOpen {x : AdelicGroupPoints K Wₙ |
      ∀ i : Place K, i ∉ T → atPlace K Wₙ i x ∈ localIntegralFamily K L n i} := by
  obtain ⟨J, _, b, hb⟩ := exists_basis_integral K L
  obtain ⟨a, ha⟩ := exists_weilCoordinate K L n b
  refine isOpen_forall_atPlace_mem K Wₙ (fun i => (localIntegralFamily K L n i : Set _)) ?_ a
    ?_ T
  · rintro (w | v)
    · exact isOpen_univ
    · exact isOpen_localIntegralSubgroup K L n v
  · refine (eventually_mem_localIntegers_iff b hb).mono fun v hv k => ?_
    change localPointsEquiv K L n (.inr v) k ∈
      Langlands.GeneralLinearGroup.integralSubgroup (Fin n) (localIntegers K L v) ↔ _
    rw [Langlands.GeneralLinearGroup.mem_integralSubgroup]
    simp only [Prod.forall, Bool.forall_bool, ha, weilCoordinateMap, ↓reduceIte,
      Bool.false_eq_true, weilPointsEquiv_placeCompletion, hv]
    exact and_comm

end WeilOpen

section Lift

/-! A point of `W` over a `K`-algebra `R` with prescribed images under jointly injective
`K`-algebra homomorphisms `π_x : R → B_x`, given the basis coordinates of the matrices and
their inverses in `R`. -/

variable {K : Type u} [Field K] {L : Type u} [Field L] [Algebra K L] {J : Type u} [Fintype J]
  (b : Module.Basis J K L) {R : Type u} [CommRing R] [Algebra K R] {X : Type*}
  {B : X → Type u} [∀ x, CommRing (B x)] [∀ x, Algebra K (B x)] (π : ∀ x, R →ₐ[K] B x)

omit [Fintype J] in
include b in
/-- If the `π_x` are jointly injective, so are the `π_x ⊗ id_L`. -/
theorem eq_of_tensorMap_eq (hπ : ∀ r s : R, (∀ x, π x r = π x s) → r = s) {z w : R ⊗[K] L}
    (h : ∀ x, Algebra.TensorProduct.map (π x) (AlgHom.id K L) z =
      Algebra.TensorProduct.map (π x) (AlgHom.id K L) w) : z = w := by
  apply (Algebra.TensorProduct.basis R b).repr.injective
  ext m
  refine hπ _ _ fun x => ?_
  have hx := congrArg (fun y => (Algebra.TensorProduct.basis (B x) b).repr y m) (h x)
  simpa only [basis_repr_map] using hx

/-- The element of `R ⊗_K L` with coordinates `r` in the basis `1 ⊗ b_m`. -/
def ofCoordinates (r : J → R) : R ⊗[K] L :=
  (Algebra.TensorProduct.basis R b).equivFun.symm r

/-- `π_x ⊗ id_L` acts on coordinates through `π_x`. -/
theorem tensorMap_ofCoordinates (r : J → R) (x : X) :
    Algebra.TensorProduct.map (π x) (AlgHom.id K L) (ofCoordinates b r) =
      ofCoordinates b (fun m => π x (r m)) := by
  apply (Algebra.TensorProduct.basis (B x) b).repr.injective
  ext m
  rw [basis_repr_map, ofCoordinates, ofCoordinates, ← Module.Basis.equivFun_apply,
    ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Every element of `R ⊗_K L` is the element with its own coordinates. -/
theorem ofCoordinates_repr (z : R ⊗[K] L) :
    ofCoordinates b (fun m => (Algebra.TensorProduct.basis R b).repr z m) = z := by
  rw [ofCoordinates, ← Module.Basis.equivFun_apply]
  exact LinearEquiv.symm_apply_apply _ z

variable {n : ℕ}

/-- Matrices over the `B_x ⊗_K L` with coordinates in `R` lift to an invertible matrix over
`R ⊗_K L`. -/
theorem exists_matrix_lift (hπ : ∀ r s : R, (∀ x, π x r = π x s) → r = s)
    (g : ∀ x, GL (Fin n) (B x ⊗[K] L)) (r : Bool → Fin n → Fin n → J → R)
    (hr : ∀ x a c m,
      π x (r true a c m) = (Algebra.TensorProduct.basis (B x) b).repr (g x a c) m ∧
      π x (r false a c m) = (Algebra.TensorProduct.basis (B x) b).repr ((g x)⁻¹ a c) m) :
    ∃ M : GL (Fin n) (R ⊗[K] L), ∀ x a c,
      Algebra.TensorProduct.map (π x) (AlgHom.id K L) (M a c) = g x a c := by
  let N : Bool → Matrix (Fin n) (Fin n) (R ⊗[K] L) := fun e a c => ofCoordinates b (r e a c)
  have hN : ∀ e x, (Algebra.TensorProduct.map (π x) (AlgHom.id K L)).mapMatrix (N e) =
      ((if e then g x else (g x)⁻¹ : GL (Fin n) (B x ⊗[K] L)) : Matrix _ _ _) := by
    intro e x
    ext a c
    rw [AlgHom.mapMatrix_apply, Matrix.map_apply, tensorMap_ofCoordinates]
    cases e
    · simp only [(hr x a c _).2, ofCoordinates_repr, Bool.false_eq_true, ↓reduceIte]
    · simp only [(hr x a c _).1, ofCoordinates_repr, ↓reduceIte]
  have hmul : ∀ e, N e * N (!e) = 1 := by
    intro e
    ext a c
    refine eq_of_tensorMap_eq b π hπ fun x => ?_
    have h := congrArg (fun P => P a c)
      (map_mul (Algebra.TensorProduct.map (π x) (AlgHom.id K L)).mapMatrix (N e) (N (!e)))
    have h1 := congrArg (fun P => P a c)
      (map_one (Algebra.TensorProduct.map (π x) (AlgHom.id K L)).mapMatrix)
    simp only [hN, AlgHom.mapMatrix_apply, Matrix.map_apply] at h h1
    rw [h, h1]
    cases e <;> simp
  refine ⟨⟨N true, N false, hmul true, hmul false⟩, fun x a c => ?_⟩
  have := congrArg (fun P => P a c) (hN true x)
  simpa only [AlgHom.mapMatrix_apply, Matrix.map_apply, ↓reduceIte] using this

end Lift

section PointLift

variable (K : Type u) [Field K] (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L]
  (n : ℕ) {J : Type u} [Fintype J] (b : Module.Basis J K L) {R : Type u} [CommRing R]
  [Algebra K R] {X : Type*} {A : X → CommAlgCat.{u} (CommRingCat.of K)}
  (π : ∀ x, R →ₐ[K] A x)

/-- Points of `W` over the `A_x` whose coordinates lie in `R` lift to a point of `W(R)`. -/
theorem exists_point_lift (hπ : ∀ r s : R, (∀ x, π x r = π x s) → r = s)
    (g : ∀ x, (Wₙ).affinePoints (A x)) (r : Bool → Fin n → Fin n → J → R)
    (hr : ∀ x a c m,
      π x (r true a c m) = (Algebra.TensorProduct.basis (A x) b).repr
        (weilPointsEquiv K L n (A x) (g x) a c) m ∧
      π x (r false a c m) = (Algebra.TensorProduct.basis (A x) b).repr
        ((weilPointsEquiv K L n (A x) (g x))⁻¹ a c) m) :
    ∃ Q : (Wₙ).affinePoints (CommAlgCat.of K R), ∀ x,
      (Wₙ).affinePointMap (CommAlgCat.ofHom (π x) : CommAlgCat.of K R ⟶ A x) Q = g x := by
  obtain ⟨M, hM⟩ := exists_matrix_lift (B := fun x => A x) b π hπ
    (fun x => weilPointsEquiv K L n (A x) (g x)) r hr
  refine ⟨(weilPointsEquiv K L n (CommAlgCat.of K R)).symm M, fun x => ?_⟩
  apply (weilPointsEquiv K L n (A x)).injective
  ext a c
  refine (weilPointsEquiv_naturality K L n (π x) _ a c).trans ?_
  rw [MulEquiv.apply_symm_apply]
  exact hM x a c

end PointLift

section Uniform

variable (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (n : ℕ)

/-- The pairs `(v, k)` of a finite place `v` of `K` and an element `k` of `GL_n(O_{E_v})`. -/
abbrev IntegralIndex : Type u :=
  Σ v : Global.FinitePlace K, localIntegralSubgroup K L n v

/-- The `K`-algebra of families `(f_{(v, k)})` in `∏_{(v, k)} K_v` such that, at almost every
finite place `v`, `f_{(v, k)} ∈ O_v` for every `k ∈ GL_n(O_{E_v})`. -/
def uniformSubalgebra :
    Subalgebra K (∀ x : IntegralIndex K L n, placeCompletion K (.inr x.1)) where
  carrier := {f | ∀ᶠ v : Global.FinitePlace K in cofinite,
    ∀ k : localIntegralSubgroup K L n v, f ⟨v, k⟩ ∈ v.adicCompletionIntegers K}
  mul_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq] at hf hg ⊢
    exact (hf.and hg).mono fun _ h k => mul_mem (h.1 k) (h.2 k)
  add_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq] at hf hg ⊢
    exact (hf.and hg).mono fun _ h k => add_mem (h.1 k) (h.2 k)
  algebraMap_mem' r := by
    simp only [Set.mem_ofPred_eq]
    exact (algebraMap K (FiniteAdeles K) r).2.mono fun _ hv _ => hv

/-- Evaluation of `uniformSubalgebra` at an index `(v, k)`. -/
def uniformEval (x : IntegralIndex K L n) :
    uniformSubalgebra K L n →ₐ[K] placeCompletion K (.inr x.1) :=
  (Pi.evalAlgHom K (fun x : IntegralIndex K L n => placeCompletion K (.inr x.1)) x).comp
    (uniformSubalgebra K L n).val

variable {J : Type u} [Fintype J] (b : Module.Basis J K L)

/-- The basis coordinates of the entries of `k` (`e = true`) or of `k⁻¹` (`e = false`), for
the indices `(v, k)`, as an element of `uniformSubalgebra`. -/
def uniformCoordinate (e : Bool) (a c : Fin n) (m : J) : uniformSubalgebra K L n :=
  ⟨fun x => (Algebra.TensorProduct.basis (placeCompletion K (.inr x.1)) b).repr
      (if e then weilPointsEquiv K L n (placeCompletion K (.inr x.1)) x.2 a c
        else (weilPointsEquiv K L n (placeCompletion K (.inr x.1)) x.2)⁻¹ a c) m, by
    refine (eventually_repr_mem_of_mem_localIntegers b).mono fun v hv k => hv _ ?_ m
    have hk := (Langlands.GeneralLinearGroup.mem_integralSubgroup _ _ _).mp k.2
    cases e
    · exact hk.2 a c
    · exact hk.1 a c⟩

/-- At `(v, k)`, the families `uniformCoordinate` evaluate to the coordinates of the entries
of `k` and of `k⁻¹`. -/
theorem uniformEval_uniformCoordinate (x : IntegralIndex K L n) (a c : Fin n) (m : J) :
    uniformEval K L n x (uniformCoordinate K L n b true a c m) =
        (Algebra.TensorProduct.basis (placeCompletion K (.inr x.1)) b).repr
          (weilPointsEquiv K L n (placeCompletion K (.inr x.1)) x.2 a c) m ∧
      uniformEval K L n x (uniformCoordinate K L n b false a c m) =
        (Algebra.TensorProduct.basis (placeCompletion K (.inr x.1)) b).repr
          ((weilPointsEquiv K L n (placeCompletion K (.inr x.1)) x.2)⁻¹ a c) m :=
  ⟨rfl, rfl⟩

/-- The evaluation of `uniformSubalgebra` at `(v, k)`, as a morphism of `K`-algebras. -/
def uniformEvalHom (x : IntegralIndex K L n) :
    CommAlgCat.of K (uniformSubalgebra K L n) ⟶ placeCompletion K (.inr x.1) :=
  CommAlgCat.ofHom (uniformEval K L n x)

include b in
/-- A point of `W(R)`, for `R = uniformSubalgebra`, whose image at every index `(v, k)`
is `k`. -/
theorem exists_uniformPoint :
    ∃ Q : (Wₙ).affinePoints (CommAlgCat.of K (uniformSubalgebra K L n)),
      ∀ x : IntegralIndex K L n,
        (Wₙ).affinePointMap (uniformEvalHom K L n x) Q =
          (x.2 : PlaceGroupPoints K Wₙ (.inr x.1)) :=
  @exists_point_lift K _ L _ _ _ n J _ b (uniformSubalgebra K L n) _ _ (IntegralIndex K L n)
    (fun x => placeCompletion K (.inr x.1)) (uniformEval K L n)
    (fun _ _ h => Subtype.ext (funext h))
    (fun x => (x.2 : PlaceGroupPoints K Wₙ (.inr x.1))) (uniformCoordinate K L n b)
    (uniformEval_uniformCoordinate K L n b)

/-- `GL_n(O_{E_v})` is a uniformly integral family. -/
theorem isUniformlyIntegral_localIntegralFamily :
    IsUniformlyIntegral K Wₙ (localIntegralFamily K L n) := by
  intro a
  obtain ⟨J, _, b, -⟩ := exists_basis_integral K L
  obtain ⟨Q, hQ⟩ := exists_uniformPoint K L n b
  have hint : ∀ᶠ v : Global.FinitePlace K in cofinite, ∀ k : localIntegralSubgroup K L n v,
      ((Wₙ).affinePointEvaluation (CommAlgCat.of K (uniformSubalgebra K L n)) Q a).1 ⟨v, k⟩ ∈
        v.adicCompletionIntegers K :=
    ((Wₙ).affinePointEvaluation (CommAlgCat.of K (uniformSubalgebra K L n)) Q a).2
  refine hint.mono fun v hv k hk => ?_
  have hx := hQ ⟨v, ⟨k, hk⟩⟩
  change (Wₙ).affinePointMap _ Q = k at hx
  rw [← hx, affinePointEvaluation_map]
  exact hv ⟨k, hk⟩

end Uniform

end GeneralLinearIntegralFamily

/-- Proof of `GeneralLinearIntegralFamilyTopologyStatement`. -/
theorem generalLinearIntegralFamilyTopology : GeneralLinearIntegralFamilyTopologyStatement.{u} :=
  fun K _ _ L _ _ _ _ n =>
    ⟨GeneralLinearIntegralFamily.isUniformlyIntegral_localIntegralFamily K L n, fun T =>
      ⟨GeneralLinearIntegralFamily.isOpen_weilIntegral K L n T,
        GeneralLinearIntegralFamily.isOpen_glIntegral K n T⟩⟩

end Langlands.TraceFormula
