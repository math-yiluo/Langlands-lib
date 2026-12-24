import Langlands.Stabilization.Vanishing.DivisionLeviProof
import Langlands.GroupScheme.CentralSimpleNormOneSplitting
import Langlands.GroupScheme.Dynamic.GeneralLinearRepresentability
import Langlands.GroupScheme.Dynamic.GeometricUnipotentRadicalProof
import Langlands.GroupScheme.Rational.AffineGeometricUnipotentRadical
import Langlands.GroupScheme.Absolute.DynamicParabolicRecognition
import Langlands.GroupScheme.Reductive.GeneralLinearDiagonal

/-! # Proof of the missing Levi for the diagonal torus of `GL₂` against `GL₁(D)` -/

noncomputable section

open CategoryTheory CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.Global Langlands.Stabilization.Geometric
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Vanishing

universe u

section BaseChange

open CentralSimpleUnits.Splitting (coefficients)

attribute [local instance] CentralSimpleUnits.Splitting.sectionsAlgebra
  CentralSimpleUnits.Splitting.sectionsScalarTower

set_option backward.isDefEq.respectTransparency false

variable {K : Type u} [Field K] {A : Type u} [Ring A] [Algebra K A] {d : ℕ}
  (b : Module.Basis (Fin d) K A) (L : Type u) [Field L] [Algebra K L]

/-- The identification `E ⊗[K] A ≃ E ⊗[L] (L ⊗[K] A)` for an `L`-algebra `E`, sending
`e ⊗ a` to `e ⊗ (1 ⊗ a)`. -/
def tensorCancel (E : Type u) [CommRing E] [Algebra K E] [Algebra L E] [IsScalarTower K L E] :
    E ⊗[K] A ≃ₐ[E] E ⊗[L] (L ⊗[K] A) :=
  AlgEquiv.ofLinearEquiv (TensorProduct.AlgebraTensorModule.cancelBaseChange K L E E A).symm
    (by simp [Algebra.TensorProduct.one_def])
    (LinearMap.map_mul_of_map_mul_tmul (fun _ _ _ _ => by
      simp [Algebra.TensorProduct.tmul_mul_tmul]))

@[simp] theorem tensorCancel_tmul (E : Type u) [CommRing E] [Algebra K E] [Algebra L E]
    [IsScalarTower K L E] (e : E) (a : A) :
    tensorCancel (A := A) L E (e ⊗ₜ[K] a) = e ⊗ₜ[L] ((1 : L) ⊗ₜ[K] a) :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul K L E e a

/-- Naturality of `tensorCancel` for a map of `K`-algebras with the same underlying function as a
map of `L`-algebras. -/
theorem tensorCancel_naturality {E E' : Type u} [CommRing E] [Algebra K E] [Algebra L E]
    [IsScalarTower K L E] [CommRing E'] [Algebra K E'] [Algebra L E'] [IsScalarTower K L E']
    (g : E →ₐ[K] E') (f : E →ₐ[L] E') (h : ∀ e, g e = f e) (x : E ⊗[K] A) :
    tensorCancel (A := A) L E' (Algebra.TensorProduct.map g (AlgHom.id K A) x) =
      Algebra.TensorProduct.map f (AlgHom.id L (L ⊗[K] A)) (tensorCancel L E x) := by
  induction x using TensorProduct.inductionOn with
  | tmul e a => simp [h]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Points of the base change of `GL₁(A)` to `L` are units of `Γ ⊗[L] (L ⊗[K] A)`. -/
def unitsBaseChangePointsEquiv (T : Over (Spec (CommRingCat.of L))) :
    (T ⟶ ((GroupScheme.baseChange (algebraBaseMap K L)).obj
        (FiniteAlgebraUnits.groupScheme b)).X) ≃*
      (((algΓ (CommRingCat.of L)).obj T).unop ⊗[L] (L ⊗[K] A))ˣ :=
  let e₁ := (GroupScheme.baseChangePointsEquiv (algebraBaseMap K L)
      (FiniteAlgebraUnits.groupScheme b) T).trans
    ((FiniteAlgebraUnits.pointsEquiv b ((Over.map (algebraBaseMap K L)).obj T)).trans
      (Units.mapEquiv (tensorCancel (A := A) L (coefficients (K := K) T)).toMulEquiv))
  e₁

theorem unitsBaseChangePointsEquiv_val (T : Over (Spec (CommRingCat.of L)))
    (x : T ⟶ ((GroupScheme.baseChange (algebraBaseMap K L)).obj
        (FiniteAlgebraUnits.groupScheme b)).X) :
    ((unitsBaseChangePointsEquiv b L T x : (((algΓ (CommRingCat.of L)).obj T).unop ⊗[L]
        (L ⊗[K] A))ˣ) : ((algΓ (CommRingCat.of L)).obj T).unop ⊗[L] (L ⊗[K] A)) =
      tensorCancel (A := A) L (coefficients (K := K) T)
        ((FiniteAlgebraUnits.pointsEquiv b ((Over.map (algebraBaseMap K L)).obj T)
          (GroupScheme.baseChangePointsEquiv (algebraBaseMap K L)
            (FiniteAlgebraUnits.groupScheme b) T x)).val) := rfl

theorem unitsBaseChangePointsEquiv_naturality {T T' : Over (Spec (CommRingCat.of L))}
    (a : T' ⟶ T) (x : T ⟶ ((GroupScheme.baseChange (algebraBaseMap K L)).obj
        (FiniteAlgebraUnits.groupScheme b)).X) :
    unitsBaseChangePointsEquiv b L T' (a ≫ x) =
      Units.map (Algebra.TensorProduct.map ((algΓ (CommRingCat.of L)).map a).unop.hom
        (AlgHom.id L (L ⊗[K] A))).toMonoidHom (unitsBaseChangePointsEquiv b L T x) := by
  apply Units.ext
  rw [unitsBaseChangePointsEquiv_val, GroupScheme.baseChangePointsEquiv_naturality,
    FiniteAlgebraUnits.pointsEquiv_naturality, Units.coe_map, Units.coe_map,
    unitsBaseChangePointsEquiv_val]
  exact tensorCancel_naturality L
    ((algΓ (CommRingCat.of K)).map ((Over.map (algebraBaseMap K L)).map a)).unop.hom
    ((algΓ (CommRingCat.of L)).map a).unop.hom (fun _ => rfl) _

/-- The base change of `GL₁(A)` from `K` to `L` is `GL₁(L ⊗[K] A)`. -/
def unitsBaseChangeIso :
    (GroupScheme.baseChange (algebraBaseMap K L)).obj (FiniteAlgebraUnits.groupScheme b) ≅
      FiniteAlgebraUnits.groupScheme (b.baseChange L) :=
  isoOfPointModels
    (fun T : Over (Spec (CommRingCat.of L)) =>
      (((algΓ (CommRingCat.of L)).obj T).unop ⊗[L] (L ⊗[K] A))ˣ)
    (fun a => Units.map (Algebra.TensorProduct.map ((algΓ (CommRingCat.of L)).map a).unop.hom
      (AlgHom.id L (L ⊗[K] A))).toMonoidHom)
    (unitsBaseChangePointsEquiv b L) (FiniteAlgebraUnits.pointsEquiv (b.baseChange L))
    (fun a x => unitsBaseChangePointsEquiv_naturality b L a x)
    (fun a y => FiniteAlgebraUnits.pointsEquiv_naturality (b.baseChange L) a y)

end BaseChange

/-- A central algebra of dimension four is not commutative. -/
theorem exists_mul_ne_of_central {F : Type u} [Field F] {D : Type u} [Ring D] [Algebra F D]
    [Algebra.IsCentral F D] (b : Module.Basis (Fin 4) F D) :
    ∃ x y : D, x * y ≠ y * x := by
  have : Nontrivial D := ⟨⟨b 0, 0, b.ne_zero 0⟩⟩
  by_contra h
  push Not at h
  have hsub : (⊤ : Submodule F D) ≤ Submodule.span F {(1 : D)} := by
    intro x _
    have hx : x ∈ Subalgebra.center F D := Subalgebra.mem_center_iff.2 fun y => (h y x)
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 (Algebra.IsCentral.out hx)
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
  have h1 := Submodule.finrank_mono hsub
  rw [finrank_top, finrank_span_singleton one_ne_zero, Module.finrank_eq_card_basis b] at h1
  simp at h1

/-- The base change of a noncommutative algebra to a field extension is noncommutative. -/
theorem exists_mul_ne_baseChange {F : Type u} [Field F] {D : Type u} [Ring D] [Algebra F D]
    (hdiv : ∀ x : D, x ≠ 0 → IsUnit x) (hnc : ∃ x y : D, x * y ≠ y * x)
    (L : Type u) [Field L] [Algebra F L] :
    ∃ x y : L ⊗[F] D, x * y ≠ y * x := by
  obtain ⟨a₁, a₂, ha⟩ := exists_units_ne_of_noncomm (K := F) hdiv hnc L
  exact ⟨a₁, a₂, fun h => ha (Units.ext h)⟩

/-- Every local component of a global K-group whose components are `GL₁(D)` is `GL₁(F_v ⊗ D)`. -/
theorem unitsComponents_local {F : Type u} [Field F] [NumberField F] {D : Type u} [Ring D]
    [Algebra F D] {d : ℕ} (b : Module.Basis (Fin d) F D) (G : GlobalKGroup F)
    (hG : UnitsComponents G.toMultipleGroup b) (v : Place F) :
    UnitsComponents (G.localGroup v).toMultipleGroup (b.baseChange (AtPlace F v)) := by
  intro j
  have hv : v ∈ ({v} : Finset (Place F)) := Finset.mem_singleton_self v
  obtain ⟨i, hi⟩ := G.onto {v} (fun w => cast
    (congrArg (fun x => (G.localGroup x).Index) (Finset.mem_singleton.1 w.2).symm) j)
  have hij : (G.localization v).index i = j := (congrFun hi ⟨v, hv⟩).trans (cast_eq _ _)
  subst hij
  obtain ⟨e⟩ := hG i
  exact ⟨((G.localization v).component i).iso.symm ≪≫
    (GroupScheme.baseChange (algebraBaseMap F (AtPlace F v))).mapIso e ≪≫
    unitsBaseChangeIso b (AtPlace F v)⟩

section DiagonalLevi

open GeneralLinear

variable (F : Type u) [Field F]

/-- The regular weight `k ↦ k` on the two diagonal coordinates of `GL₂`. -/
def regularWeight : Fin 2 → ℤ := fun k => ((k : ℕ) : ℤ)

theorem regularWeight_injective : Function.Injective regularWeight := by
  intro a b h
  apply Fin.ext
  have h' : ((a : ℕ) : ℤ) = ((b : ℕ) : ℤ) := h
  exact_mod_cast h'

/-- For an injective weight, the block Levi subgroup functor consists of the diagonal points. -/
theorem range_diagonalTorus_eq_blockLevi {e : Fin 2 → ℤ} (he : Function.Injective e) :
    SubgroupFunctor.range (diagonalTorus (Fin 2) (CommRingCat.of F)) =
      blockLevi (Fin 2) (CommRingCat.of F) e := by
  apply SubgroupFunctor.ext
  intro T
  apply Subgroup.ext
  intro x
  rw [SubgroupFunctor.mem_range, mem_blockLevi]
  constructor
  · rintro ⟨y, rfl⟩ i j hij
    rw [pointsEquiv_diagonalTorus_val, Matrix.diagonal_apply_ne _ (fun h => hij (congrArg e h))]
  · intro hx
    have hd : IsDiagonalGL (pointsEquiv (Fin 2) (CommRingCat.of F) T x) :=
      fun i j hij => hx i j (fun h => hij (he h))
    refine ⟨(splitTorus.pointsEquiv (ULift.{u} (Fin 2)) T).symm (diagUnits.{u} hd), ?_⟩
    apply (pointsEquiv (Fin 2) (CommRingCat.of F) T).injective
    rw [pointsEquiv_diagonalTorus, MulEquiv.apply_symm_apply, diagonalTorusUnits_diagUnits]

/-- The diagonal torus of `GL₂` is a rational Levi subgroup of a rational parabolic subgroup. -/
theorem isLeviIn_diagonalTorus [CharZero F] :
    ∃ (P : GroupScheme (Spec (CommRingCat.of F)))
      (p : P ⟶ groupScheme (Fin 2) (CommRingCat.of F))
      (l : (splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift.{u} (Fin 2))).toGrp ⟶ P),
      IsParabolicSubgroup p ∧ IsRationalLeviSubgroup l ∧
        l ≫ p = diagonalTorus (Fin 2) (CommRingCat.of F) ∧
        SubgroupFunctor.range p =
          Dynamic.parabolic (diagonalCocharacter (Fin 2) (CommRingCat.of F) regularWeight) := by
  let e := regularWeight
  have hP := isRepresentedBy_parabolic_diagonalCocharacter (Fin 2) (CommRingCat.of F) e
  have hU := isRepresentedBy_unipotent_diagonalCocharacter (Fin 2) (CommRingCat.of F) e
  have hZ : (Dynamic.centralizer (diagonalCocharacter (Fin 2) (CommRingCat.of F) e)).IsRepresentedBy
      (diagonalTorus (Fin 2) (CommRingCat.of F)) :=
    ⟨inferInstance, by
      rw [centralizer_diagonalCocharacter, range_diagonalTorus_eq_blockLevi F regularWeight_injective]⟩
  have hB := isRepresentedBy_blockParabolic (Fin 2) (CommRingCat.of F) e
  let l := hB.factorHom (diagonalTorus (Fin 2) (CommRingCat.of F)) (by
    rw [range_diagonalTorus_eq_blockLevi F regularWeight_injective]
    intro T x hx
    exact (mem_blockParabolic e).mpr fun i j hij => (mem_blockLevi e).mp hx i j hij.ne)
  let r := hB.factorHom (blockUnipotentHom (Fin 2) (CommRingCat.of F) e) (by
    rw [(isRepresentedBy_blockUnipotent (Fin 2) (CommRingCat.of F) e).2]
    intro T x hx
    exact (mem_blockParabolic e).mpr fun i j hij => by
      have h := (mem_blockUnipotent e).mp hx i j hij.le
      rw [h, Matrix.one_apply_ne (ne_of_apply_ne _ hij.ne)])
  have hl : l ≫ blockParabolicHom (Fin 2) (CommRingCat.of F) e =
      diagonalTorus (Fin 2) (CommRingCat.of F) :=
    SubgroupFunctor.IsRepresentedBy.factorHom_comp _ _ _
  have hr : r ≫ blockParabolicHom (Fin 2) (CommRingCat.of F) e =
      blockUnipotentHom (Fin 2) (CommRingCat.of F) e :=
    SubgroupFunctor.IsRepresentedBy.factorHom_comp _ _ _
  have hrad : IsGeometricUnipotentRadical r :=
    dynamicGeometricUnipotentRadical F (groupScheme (Fin 2) (CommRingCat.of F))
      (isConnectedReductive_generalLinear F (Fin 2)) _ _ _ _ r hP (by rw [hr]; exact hU)
  have hZred : IsConnectedReductive
      (splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift.{u} (Fin 2))).toGrp :=
    IsSplitTorus.isConnectedReductive (isSplitTorus_splitTorus _)
  refine ⟨_, blockParabolicHom (Fin 2) (CommRingCat.of F) e, l,
    isParabolicSubgroup_of_range_eq_dynamicParabolic (isConnectedReductive_generalLinear F (Fin 2))
      _ (isClosedSubgroup_blockParabolicHom (Fin 2) (CommRingCat.of F) e) _ hP.2,
    Dynamic.isRationalLeviSubgroup_of_geometricUnipotentRadical hP hZ hU l r hl hr hZred hrad,
    hl, hP.2⟩

/-- The diagonal torus placed in a quasi-split component identified with `GL₂` is a Levi
subgroup of a rational parabolic subgroup. -/
theorem isLeviIn_diagonalLevi [CharZero F] {M : MultipleGroup F} (t : QuasiSplitTwist M)
    (e : t.star.G ≅ groupScheme (Fin 2) (CommRingCat.of F)) :
    IsLeviIn (diagonalLevi t e) := by
  obtain ⟨P, p, l, hp, hl, hlp, hrange⟩ := isLeviIn_diagonalTorus F
  have hcomp : ∀ {T : Over (Spec (CommRingCat.of F))} (y : T ⟶ t.star.G.X),
      (y ≫ e.hom.hom.hom) ≫ e.inv.hom.hom = y := by
    intro T y
    rw [Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id]
  have hpar := Dynamic.parabolic_eq_comap_of_iso
    (diagonalCocharacter (Fin 2) (CommRingCat.of F) regularWeight) e.symm
  rw [Iso.symm_hom] at hpar
  have hclosed : IsClosedSubgroup (p ≫ e.inv) := by
    have h0 := hp.isClosedSubgroup.comp (IsClosedSubgroup.of_iso e.symm)
    rwa [Iso.symm_hom] at h0
  refine ⟨P, p ≫ e.inv, l, ?_, hl, by rw [← Category.assoc, hlp]; rfl⟩
  refine isParabolicSubgroup_of_range_eq_dynamicParabolic t.star.reductive _ hclosed
    (diagonalCocharacter (Fin 2) (CommRingCat.of F) regularWeight ≫ e.inv) ?_
  apply SubgroupFunctor.ext
  intro T
  apply Subgroup.ext
  intro y
  rw [SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨w, rfl⟩
    have hw : w ≫ p.hom.hom ∈ (SubgroupFunctor.range p).carrier T :=
      SubgroupFunctor.mem_range.2 ⟨w, rfl⟩
    rw [hrange, hpar] at hw
    rw [SubgroupFunctor.mem_comap] at hw
    rw [Grp.comp_hom_hom, ← Category.assoc]
    exact hw
  · intro hy
    have hx : y ≫ e.hom.hom.hom ∈ (SubgroupFunctor.range p).carrier T := by
      rw [hrange, hpar, SubgroupFunctor.mem_comap, hcomp]
      exact hy
    obtain ⟨w, hw⟩ := SubgroupFunctor.mem_range.1 hx
    refine ⟨w, ?_⟩
    rw [Grp.comp_hom_hom, ← Category.assoc, hw, hcomp]

end DiagonalLevi

/-- Proof of `QuaternionLeviStatement`. -/
theorem quaternionLevi : QuaternionLeviStatement.{u} := by
  intro F _ _ D _ _ _ b hdiv G hG t e
  have hnc := exists_mul_ne_of_central b
  refine ⟨isLeviIn_diagonalLevi F t.toQuasiSplitTwist e, ?_, ?_⟩
  · exact divisionLevi F D 4 b hdiv hnc G.toMultipleGroup hG t.toQuasiSplitTwist _ _
  · intro v hv R r
    exact divisionLevi (AtPlace F v) (AtPlace F v ⊗[F] D) 4 (b.baseChange (AtPlace F v)) hv
      (exists_mul_ne_baseChange hdiv hnc (AtPlace F v)) (G.localGroup v).toMultipleGroup
      (unitsComponents_local b G hG v) (t.localTwist v) R r

end Langlands.Stabilization.Vanishing
