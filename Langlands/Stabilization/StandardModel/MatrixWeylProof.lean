import Langlands.Stabilization.StandardModel.MatrixWeylTransport
import Langlands.GroupScheme.Reductive.RootDatumExistenceIndependent
import Langlands.GroupScheme.Reductive.RootDatumWeylProof
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Rational.TorusNormalizer

/-! # Weyl groups of connected reductive matrix groups in chart coordinates -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Stabilization.StandardModel
open Endoscopy.Parameter Coefficient

namespace MatrixWeyl
local notation "CBase" => Spec (CommRingCat.of ℂ)

variable {n : ℕ} {G : GroupScheme CBase} {S : CommGroupScheme CBase}
  (i : S.toGrp ⟶ G) (ρ : MatrixRepresentation G (Fin n)) [Mono ρ.hom.hom]
  {H T : Subgroup (ComplexGL n)}

theorem normalizer_equiv (hr : ρ.rationalMatrix.range = H)
    (hn : ∀ x : rationalPoints G, x ∈ normalizerPoints i ↔
      ρ.rationalMatrix x ∈ Subgroup.normalizer (T : Set _)) :
    ∃ E : ↥(H ⊓ Subgroup.normalizer (T : Set _)) ≃* normalizerPoints i,
      ∀ g, ρ.rationalMatrix (E g).val = g.val := by
  let N := H ⊓ Subgroup.normalizer (T : Set _)
  let f : normalizerPoints i →* N :=
    (ρ.rationalMatrix.comp (normalizerPoints i).subtype).codRestrict N fun g =>
      ⟨by rw [← hr]; exact ⟨g.val,rfl⟩, (hn _).mp g.property⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun x y h => Subtype.ext (ρ.rationalMatrix_injective (congrArg Subtype.val h))
    · intro g
      have hg : g.val ∈ ρ.rationalMatrix.range := hr.symm ▸ g.property.1
      obtain ⟨x,hx⟩ := hg
      refine ⟨⟨x,(hn x).mpr ?_⟩, Subtype.ext hx⟩
      rw [hx]
      exact g.property.2
  let F := MulEquiv.ofBijective f hf
  exact ⟨F.symm,fun g => congrArg Subtype.val (F.apply_symm_apply g)⟩

variable (c : TorusChart T) (e : (Fin c.rank → ℂˣ) ≃* rationalPoints S.toGrp)
  (he : ∀ z, ρ.rationalMatrix (rationalPoints.map i (e z)) = (c.coord z).val)
include he

theorem mem_torus (hG : IsConnectedReductive G) (hi : IsMaximalTorus i)
    (x : rationalPoints G) : x ∈ centralizerPoints i ↔ ρ.rationalMatrix x ∈ T := by
  rw [← torusCentralizer_carrier_base, maximalTorusCentralizer ℂ G hG S i hi,
    SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := e.surjective y
    change ρ.rationalMatrix (rationalPoints.map i (e z)) ∈ T
    rw [he]
    exact (c.coord z).property
  · intro hx
    obtain ⟨z,hz⟩ := c.coord.surjective ⟨_,hx⟩
    exact ⟨e z,ρ.rationalMatrix_injective ((he z).trans (congrArg Subtype.val hz))⟩

theorem action_eval [Mono i.hom.hom.left]
    (X : (Fin c.rank → ℤ) ≃ₗ[ℤ] characterLattice S)
    (hX : ∀ α z, (rationalCharacterEval ((rationalCharacters.equivCharacterLattice S).symm
      (X α)) (e z) : ℂ) = torusCharacter α z)
    (u : normalizerPoints i) (α : Fin c.rank → ℤ) (z z' : Fin c.rank → ℂˣ)
    (h : ρ.rationalMatrix u.val * (c.coord z').val = (c.coord z).val * ρ.rationalMatrix u.val) :
    torusCharacter (conj X (weylAction i u) α) z = torusCharacter α z' := by
  let σ := normalizingAut i u
  let f := CommGroupScheme.groupHom σ.inv
  have hpoint : rationalPoints.map f (e z) = e z' := by
    have : Mono i.hom.hom := Over.mono_of_mono_left _
    apply (cancel_mono i.hom.hom).mp
    apply ρ.rationalMatrix_injective
    have hconj := (isNormalizingPoint_normalizingAut i u).inv.conj_comp (Over.mk (𝟙 CBase)) (e z)
    rw [constantPoint_self,inv_inv] at hconj
    change ρ.rationalMatrix ((e z ≫ f.hom.hom) ≫ i.hom.hom) =
      ρ.rationalMatrix (rationalPoints.map i (e z'))
    change _ = (e z ≫ f.hom.hom) ≫ i.hom.hom at hconj
    rw [← hconj,map_mul,map_mul,map_inv,he]
    change _ * ρ.rationalMatrix (rationalPoints.map i (e z)) * _ = _
    rw [he,mul_assoc,← h,inv_mul_cancel_left]
  rw [← hX, ← hX, conj_apply, LinearEquiv.apply_symm_apply, weylAction_apply]
  exact congrArg (fun x : ℂˣ => (x : ℂ))
    ((rationalCharacterEval_characterRestrict f
      ((rationalCharacters.equivCharacterLattice S).symm (X α)) (e z)).trans
        (congrArg _ hpoint))

end MatrixWeyl

open MatrixWeyl in
set_option maxHeartbeats 800000 in
theorem matrixWeyl : MatrixWeylStatement := by
  intro hm hr n H hH hc B
  obtain ⟨G,ρ,hG,hρ,hrange,ht⟩ := hm H hH hc
  obtain ⟨S,i,hS,hi',hmax,hn,e,X,he,hX⟩ := ht B.T B.chart (B.le.trans hc.le)
  have hi := hmax (fun U hl hu => B.maximal U hl (by rw [hc]; exact hu))
  have := hG.isAffineHom
  have : IsClosedImmersion i.hom.hom.left := hi.2.1
  have : IsClosedImmersion ρ.hom.hom.left := hρ
  have : Mono ρ.hom.hom := Over.mono_of_mono_left _
  have hroot := (hr H B.T B.chart G ρ hG hρ hrange S i hS hi' e X he hX).1
  obtain ⟨J,hJ,P,hP,hred⟩ := rootDatumExistenceIndependent ℂ G hG S hS i hi
  obtain ⟨hw,hker⟩ := GroupScheme.weylGroup ℂ G hG S hS i hi J P hP
  let Q := datum P X
  have hQ : Q.IsReduced := reduced P X
  have hroots (α) : α ∈ Set.range Q.root ↔ IsRoot H B.chart α := by
    rw [MatrixWeyl.roots P X,hP.2.1,hroot]
  obtain ⟨b,hb⟩ := positive hc B Q hroots
  obtain ⟨E,hE⟩ := normalizer_equiv i ρ hrange (T := B.T) fun x => (hn x).1
  let a := (conj X).comp ((weylAction i).comp E.toMonoidHom)
  refine ⟨J,hJ,Q,b,a,hQ,pairing P X,hroots,hb,?_,?_,?_⟩
  · intro g α z z' h
    apply action_eval i ρ B.chart e he X hX (E g) α z z'
    rw [hE]
    exact h
  · ext g
    change conj X (weylAction i (E g)) = 1 ↔ g.val ∈ B.T
    rw [map_eq_one_iff _ (conj_injective X),← MonoidHom.mem_ker,hker]
    change (E g).val ∈ centralizerPoints i ↔ _
    rw [mem_torus i ρ B.chart e he hG hi,hE]
  · rw [← map_weyl P X,← hw]
    ext y
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨_,⟨E g,rfl⟩,rfl⟩
    · rintro ⟨_,⟨u,rfl⟩,rfl⟩
      obtain ⟨g,rfl⟩ := E.surjective u
      exact ⟨g,rfl⟩

end Langlands.Stabilization.StandardModel
