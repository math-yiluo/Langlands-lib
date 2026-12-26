import Langlands.Stabilization.StandardModel.MatrixTorusConjugacy
import Langlands.GroupScheme.Absolute.RationalPointClosureProof
import Langlands.GroupScheme.CorepresentedClosedSubgroup
import Langlands.GroupScheme.MatrixRepresentationRationalPoints
import Langlands.GroupScheme.FlagCoreTorus
import Langlands.GroupScheme.GeneralLinearSmoothProof
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Closure group schemes of subgroups of `GL_n(ℂ)` -/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.StandardModel.MatrixClosure

open Endoscopy.Parameter

set_option autoImplicit false

variable (n : ℕ)

/-- The general linear group scheme `GL_n` over `Spec ℂ`. -/
abbrev glScheme : GroupScheme (Spec (CommRingCat.of ℂ)) :=
  GeneralLinear.groupScheme (Fin n) (CommRingCat.of ℂ)

/-- The base `Spec ℂ` as a scheme over itself; maps out of it are the `ℂ`-points. -/
abbrev base : Over (Spec (CommRingCat.of ℂ)) := Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))

/-- The matrix of a `ℂ`-point of `GL_n`. -/
abbrev ratMat : (base ⟶ (glScheme n).X) →* ComplexGL n :=
  (MatrixRepresentation.standard (Fin n) (CommRingCat.of ℂ)).rationalMatrix

/-- The test algebra `ℂ` over itself. -/
abbrev baseAlg : CommAlgCat (CommRingCat.of ℂ) := RationalPointClosure.baseAlgebra ℂ

variable {n} in
/-- The matrix of a `ℂ`-point is the affine matrix of the corresponding point of the affine
test of `ℂ`. -/
theorem ratMat_eq (x : base ⟶ (glScheme n).X) :
    ratMat n x = GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of ℂ) baseAlg
      (FlagCore.baseAffineTestIso.inv ≫ x) := by
  have h := FlagCore.rationalMatrix_baseAffineTestIso
    (MatrixRepresentation.standard (Fin n) (CommRingCat.of ℂ))
    (FlagCore.baseAffineTestIso.inv ≫ x)
  rw [Iso.hom_inv_id_assoc, MatrixRepresentation.standard_affineMatrix] at h
  exact h

theorem ratMat_bijective : Function.Bijective (ratMat n) := by
  have : Mono (MatrixRepresentation.standard (Fin n) (CommRingCat.of ℂ)).hom.hom := by
    change Mono (𝟙 _)
    infer_instance
  refine ⟨MatrixRepresentation.rationalMatrix_injective _, fun g => ?_⟩
  refine ⟨FlagCore.baseAffineTestIso.hom ≫
    (GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of ℂ) baseAlg).symm g, ?_⟩
  rw [ratMat_eq, Iso.inv_hom_id_assoc, MulEquiv.apply_symm_apply]

/-- The `ℂ`-points of `GL_n` are the invertible complex matrices. -/
def ratMatEquiv : (base ⟶ (glScheme n).X) ≃* ComplexGL n :=
  MulEquiv.ofBijective (ratMat n) (ratMat_bijective n)

@[simp] theorem ratMatEquiv_apply (x : base ⟶ (glScheme n).X) : ratMatEquiv n x = ratMat n x :=
  rfl

/-- The coordinate algebra of `GL_n` over `ℂ` corepresents the functor `GL_n`. -/
abbrev coordRep := GeneralLinear.corepresentableBy (Fin n) (CommRingCat.of ℂ)

variable {n}

/-- A subgroup of `GL_n(ℂ)`, viewed in the value of the functor `GL_n` at `ℂ`. -/
abbrev functorSubgroup (Γ : Subgroup (ComplexGL n)) :
    Subgroup ((GeneralLinear.functor (Fin n) (CommRingCat.of ℂ)).obj baseAlg) := Γ

/-- The ideal of the coordinate ring of `GL_n` of the functions vanishing on `Γ`. -/
abbrev vanishing (Γ : Subgroup (ComplexGL n)) :
    Ideal (GeneralLinear.CoordinateRing (Fin n) (CommRingCat.of ℂ)) :=
  RationalPointClosure.vanishingIdeal (coordRep n) (functorSubgroup Γ)

theorem isCutOutBy (Γ : Subgroup (ComplexGL n)) :
    Corepresented.IsCutOutBy (coordRep n)
      (RationalPointClosure.closureSubgroup (coordRep n) (functorSubgroup Γ)) (vanishing Γ) :=
  RationalPointClosure.isCutOutBy_closureSubgroup _ _

/-- The closure group scheme of `Γ`: the closed subgroup scheme of `GL_n` cut out by the
functions vanishing on `Γ`. -/
abbrev scheme (Γ : Subgroup (ComplexGL n)) : GroupScheme (Spec (CommRingCat.of ℂ)) :=
  Corepresented.cutGroupScheme (isCutOutBy Γ)

/-- The inclusion of the closure group scheme of `Γ` into `GL_n`. -/
abbrev incl (Γ : Subgroup (ComplexGL n)) : scheme Γ ⟶ glScheme n :=
  Corepresented.cutHom (isCutOutBy Γ)

/-- The Zariski closure of `Γ` in `GL_n(ℂ)`: the matrices at which every function vanishing
on `Γ` vanishes. -/
def closure (Γ : Subgroup (ComplexGL n)) : Subgroup (ComplexGL n) :=
  RationalPointClosure.closureSubgroup (coordRep n) (functorSubgroup Γ) baseAlg

theorem mem_closure_iff {Γ : Subgroup (ComplexGL n)} {g : ComplexGL n} :
    g ∈ closure Γ ↔ ∀ b ∈ vanishing Γ,
      ((coordRep n).homEquiv.symm (show (GeneralLinear.functor (Fin n)
        (CommRingCat.of ℂ)).obj baseAlg from g)).hom b = 0 :=
  Iff.rfl

theorem le_closure (Γ : Subgroup (ComplexGL n)) : Γ ≤ closure Γ :=
  fun _ hx => RationalPointClosure.mem_cutSet_of_mem (e := coordRep n)
    (Γ := functorSubgroup Γ) hx

/-- The `ℂ`-points of the closure group scheme of `Γ` are the points of the Zariski closure of
`Γ`. -/
theorem mem_range_incl_iff (Γ : Subgroup (ComplexGL n)) (x : base ⟶ (glScheme n).X) :
    x ∈ (SubgroupFunctor.range (incl Γ)).carrier base ↔ ratMat n x ∈ closure Γ := by
  rw [SubgroupFunctor.mem_range, ratMat_eq]
  constructor
  · rintro ⟨z, rfl⟩
    have h := Corepresented.groupSchemeMap_affinePoints
      (Corepresented.cutCorepresentableBy (isCutOutBy Γ)) (coordRep n)
      (Corepresented.cutInclusion (isCutOutBy Γ)) (FlagCore.baseAffineTestIso.inv ≫ z)
    rw [← Category.assoc]
    refine (congrArg (· ∈ closure Γ) h).mpr ?_
    exact (Corepresented.affinePointsEquiv (Corepresented.cutFunctor (isCutOutBy Γ))
      (Corepresented.cutCorepresentableBy (isCutOutBy Γ)) baseAlg
      (FlagCore.baseAffineTestIso.inv ≫ z)).2
  · intro h
    let w : (Corepresented.cutFunctor (isCutOutBy Γ)).obj baseAlg := ⟨_, h⟩
    let z := (Corepresented.affinePointsEquiv _ (Corepresented.cutCorepresentableBy
      (isCutOutBy Γ)) baseAlg).symm w
    have hz : Corepresented.affinePointsEquiv _ (Corepresented.cutCorepresentableBy
        (isCutOutBy Γ)) baseAlg z = w :=
      MulEquiv.apply_symm_apply _ _
    refine ⟨FlagCore.baseAffineTestIso.hom ≫ z, ?_⟩
    rw [Category.assoc, ← Iso.eq_inv_comp]
    apply (GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of ℂ) baseAlg).injective
    have h' := Corepresented.groupSchemeMap_affinePoints
      (Corepresented.cutCorepresentableBy (isCutOutBy Γ)) (coordRep n)
      (Corepresented.cutInclusion (isCutOutBy Γ)) z
    refine h'.trans ?_
    rw [hz]
    rfl

theorem closure_mono {Γ Γ' : Subgroup (ComplexGL n)} (h : Γ ≤ Γ') : closure Γ ≤ closure Γ' := by
  intro g hg b hb
  refine hg b ?_
  rw [RationalPointClosure.mem_vanishingIdeal] at hb ⊢
  exact fun x hx => hb x (h hx)

/-- The function on `GL_n` given by a polynomial in the matrix entries. -/
def entryFunction (p : MvPolynomial (Fin n × Fin n) ℂ) :
    GeneralLinear.CoordinateRing (Fin n) (CommRingCat.of ℂ) :=
  GeneralLinear.quotient (Fin n) (CommRingCat.of ℂ)
    (MvPolynomial.rename (fun ij : Fin n × Fin n => GeneralLinear.Coordinate.entry ij.1 ij.2) p)

theorem homEquiv_symm_entryFunction (g : ComplexGL n) (p : MvPolynomial (Fin n × Fin n) ℂ) :
    ((coordRep n).homEquiv.symm (show (GeneralLinear.functor (Fin n)
      (CommRingCat.of ℂ)).obj baseAlg from g)).hom (entryFunction p) =
      MvPolynomial.eval (fun ij => g.val ij.1 ij.2) p := by
  rw [GeneralLinear.corepresentableBy_homEquiv_symm, CommAlgCat.hom_ofHom, entryFunction,
    GeneralLinear.classify_quotient, MvPolynomial.aeval_rename]
  rfl

/-- Every polynomial equation in the entries satisfied on `Γ` is satisfied on its closure. -/
theorem eval_eq_zero_of_mem_closure {Γ : Subgroup (ComplexGL n)} {g : ComplexGL n}
    (hg : g ∈ closure Γ) (p : MvPolynomial (Fin n × Fin n) ℂ)
    (hp : ∀ y ∈ Γ, MvPolynomial.eval (fun ij => y.val ij.1 ij.2) p = 0) :
    MvPolynomial.eval (fun ij => g.val ij.1 ij.2) p = 0 := by
  rw [← homEquiv_symm_entryFunction]
  refine mem_closure_iff.1 hg _ ?_
  rw [RationalPointClosure.mem_vanishingIdeal]
  intro y hy
  exact (homEquiv_symm_entryFunction y p).trans (hp y hy)

/-- A Zariski-closed subgroup is its own closure. -/
theorem closure_eq_of_algebraic {G : Subgroup (ComplexGL n)} (hG : Algebraic G) :
    closure G = G :=
  le_antisymm (fun g hg => hG g (eval_eq_zero_of_mem_closure hg)) (le_closure G)

instance isAffine_scheme (Γ : Subgroup (ComplexGL n)) : IsAffine (scheme Γ).X.left :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of
    (GeneralLinear.CoordinateRing (Fin n) (CommRingCat.of ℂ) ⧸ vanishing Γ))))

instance isAffineHom_scheme (Γ : Subgroup (ComplexGL n)) : IsAffineHom (scheme Γ).X.hom :=
  isAffineHom_of_isAffine _

instance isReduced_scheme (Γ : Subgroup (ComplexGL n)) : IsReduced (scheme Γ).X.left := by
  have : _root_.IsReduced (GeneralLinear.CoordinateRing (Fin n) (CommRingCat.of ℂ) ⧸
      vanishing Γ) :=
    RationalPointClosure.isReduced_quotient (coordRep n) (functorSubgroup Γ)
  exact inferInstanceAs (IsReduced (Spec (CommRingCat.of
    (GeneralLinear.CoordinateRing (Fin n) (CommRingCat.of ℂ) ⧸ vanishing Γ))))

instance smooth_glScheme : Smooth (glScheme n).X.hom :=
  GeneralLinear.smoothStatement (Fin n) _

instance locallyOfFiniteType_scheme (Γ : Subgroup (ComplexGL n)) :
    LocallyOfFiniteType (scheme Γ).X.hom := by
  rw [← Over.w (incl Γ).hom.hom]
  infer_instance

/-- The closure group scheme of a subgroup of `GL_n(ℂ)` is smooth. -/
instance smooth_scheme (Γ : Subgroup (ComplexGL n)) : Smooth (scheme Γ).X.hom := by
  have : GrpObj (Over.mk (scheme Γ).X.hom) := inferInstanceAs (GrpObj (scheme Γ).X)
  exact RationalPointClosure.smooth_of_grpObj_of_isAlgClosed (scheme Γ).X.hom

theorem isClosedSubgroup_incl (Γ : Subgroup (ComplexGL n)) : IsClosedSubgroup (incl Γ) :=
  Corepresented.isClosedSubgroup_cutHom _

/-- The spectrum of a nontrivial ring whose only idempotents are `0` and `1` is connected. -/
theorem connectedSpace_primeSpectrum {A : Type*} [CommRing A] [Nontrivial A]
    (h : ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1) : ConnectedSpace (PrimeSpectrum A) := by
  have : PreconnectedSpace (PrimeSpectrum A) := by
    rw [preconnectedSpace_iff_clopen]
    intro s hs
    obtain ⟨⟨e, he⟩, hc⟩ := PrimeSpectrum.isIdempotentElemEquivClopens.surjective
      (⟨s, hs⟩ : TopologicalSpace.Clopens (PrimeSpectrum A))
    have hs' : s = (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum A)) :=
      (congrArg (fun c : TopologicalSpace.Clopens (PrimeSpectrum A) =>
        (c : Set (PrimeSpectrum A))) hc).symm.trans
        (PrimeSpectrum.coe_isIdempotentElemEquivClopens_apply ⟨e, he⟩)
    rcases h e he with rfl | rfl
    · left
      rw [hs', PrimeSpectrum.basicOpen_zero]
      rfl
    · right
      rw [hs', PrimeSpectrum.basicOpen_one]
      rfl
  exact { toNonempty := inferInstance }

/-- The value at a matrix `g` of the function on `GL_n` classified by a polynomial in the
entries and the entries of the inverse depends continuously on `g`. -/
theorem continuous_homEquiv_symm (b : GeneralLinear.CoordinateRing (Fin n) (CommRingCat.of ℂ)) :
    Continuous fun g : ComplexGL n => ((coordRep n).homEquiv.symm
      (show (GeneralLinear.functor (Fin n) (CommRingCat.of ℂ)).obj baseAlg from g)).hom b := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hv : Continuous fun g : ComplexGL n =>
      (GeneralLinear.values (show GL (Fin n) ℂ from g) : GeneralLinear.Coordinate (Fin n) → ℂ) := by
    refine continuous_pi fun c => ?_
    cases c with
    | entry i j =>
      exact (Units.continuous_val.matrix_elem i j)
    | inverseEntry i j =>
      exact (Units.continuous_coe_inv.matrix_elem i j)
  exact (MvPolynomial.continuous_eval q).comp hv

/-- The closure group scheme of a subgroup of `GL_n(ℂ)` that is connected in the classical
topology is connected. -/
theorem connectedSpace_scheme {Γ : Subgroup (ComplexGL n)}
    (hΓ : IsConnected (Γ : Set (ComplexGL n))) : ConnectedSpace (scheme Γ).X.left := by
  let Q := GeneralLinear.CoordinateRing (Fin n) (CommRingCat.of ℂ) ⧸ vanishing Γ
  change ConnectedSpace (PrimeSpectrum Q)
  have hQ : Nontrivial Q := by
    let χ := RationalPointClosure.lift (e := coordRep n) (Γ := functorSubgroup Γ)
      (A := baseAlg) 1 (RationalPointClosure.one_mem_cutSet _)
    exact RingHom.domain_nontrivial χ.hom.toRingHom
  refine connectedSpace_primeSpectrum fun e he => ?_
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective e
  let f : ComplexGL n → ℂ := fun g => ((coordRep n).homEquiv.symm
    (show (GeneralLinear.functor (Fin n) (CommRingCat.of ℂ)).obj baseAlg from g)).hom b
  have hf : Continuous f := continuous_homEquiv_symm b
  have hbb : b * b - b ∈ vanishing Γ :=
    Ideal.Quotient.eq.1 (((Ideal.Quotient.mk (vanishing Γ)).map_mul b b).trans he)
  have hmaps : Set.MapsTo f Γ ({0, 1} : Set ℂ) := by
    intro y hy
    have h0 := (RationalPointClosure.mem_vanishingIdeal _ _).1 hbb y hy
    rw [map_sub, map_mul, sub_eq_zero] at h0
    rcases (IsIdempotentElem.iff_eq_zero_or_one).1 h0 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
  have hconst : ∀ y ∈ Γ, f y = f 1 := fun y hy =>
    hΓ.isPreconnected.constant_of_mapsTo (Set.Finite.isDiscrete (by simp)) hf.continuousOn
      hmaps hy Γ.one_mem
  have hc : b - algebraMap _ _ (f 1) ∈ vanishing Γ := by
    rw [RationalPointClosure.mem_vanishingIdeal]
    intro y hy
    rw [map_sub, AlgHom.commutes]
    exact sub_eq_zero.2 (hconst y hy)
  have hmk : Ideal.Quotient.mk (vanishing Γ) b =
      Ideal.Quotient.mk (vanishing Γ) (algebraMap _ _ (f 1)) :=
    Ideal.Quotient.eq.2 hc
  rcases hmaps Γ.one_mem with h1 | h1
  · left
    rw [hmk, h1, (algebraMap _ _).map_zero, (Ideal.Quotient.mk (vanishing Γ)).map_zero]
  · right
    rw [hmk, h1, (algebraMap _ _).map_one, (Ideal.Quotient.mk (vanishing Γ)).map_one]

end Langlands.Stabilization.StandardModel.MatrixClosure
