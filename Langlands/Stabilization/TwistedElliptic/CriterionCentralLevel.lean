import Langlands.Stabilization.TwistedElliptic.CriterionDefectRealization
import Langlands.GroupScheme.Rational.FiniteQuotientCompactness
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof

/-! # Finite fields of definition for central factor sets -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open GroupScheme GroupScheme.GaloisCocycle Global

set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F

/-- A single exponent kills all geometric central points, and a single
finite Galois extension suffices for them in every maximal torus. -/
theorem central_level (hG : IsSemisimple G) :
    ∃ (n : ℕ) (D : FiniteGaloisIntermediateField F K), n ≠ 0 ∧
      (∀ x : Geom G, IsCentralPoint x → x ^ n = 1) ∧
      ∀ (E : FiniteGaloisIntermediateField F K), D ≤ E →
      ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ G), IsMaximalTorus t →
      ∀ x : Geom G, IsCentralPoint x → ∃ y : Lie.AffinePoints T.toGrp E,
        coverMap F E K ≫ y ≫ t.hom.hom = x := by
  classical
  have := hG.isConnectedReductive.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have := hG.isConnectedReductive.smooth
  obtain ⟨Z, i, hi, hZ⟩ := hG.hasFiniteCenter
  have : Finite (Geom Z) := finite_ringPoint_of_isFinite F Z.X K
  let j := Z.affinePointsTarget i (CommAlgCat.of F K)
  have hg (x : Geom G) (hx : IsCentralPoint x) : ∃ u : Geom Z, j u = x := by
    unfold IsCentralPoint at hx
    rw [← hi.2] at hx
    exact SubgroupFunctor.mem_range.mp hx
  have hex (u : Geom Z) : ∃ D : FiniteGaloisIntermediateField F K,
      ∃ y : Lie.AffinePoints G D, coverMap F D K ≫ y = j u := by
    obtain ⟨D, b, hb⟩ := factor_geom (G := G) (fun _ => j u) (IsLocallyConstant.const _)
    exact ⟨D, _, hb 1⟩
  choose A y hy using hex
  obtain ⟨D,hD⟩ := (Set.finite_range A).bddAbove
  refine ⟨Nat.card (Geom Z), D, Nat.card_pos.ne', ?_, ?_⟩
  · intro x hx
    obtain ⟨u,rfl⟩ := hg x hx
    rw [← map_pow, pow_card_eq_one', map_one]
  intro E hE T t ht x hx
  obtain ⟨u,hu⟩ := hg x hx
  have h : (A u).1 ≤ E.1 := (hD (Set.mem_range_self u)).trans hE
  let : Algebra (A u) E := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower F (A u) E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let xE := coverMap F (A u) E ≫ y u
  have hv : coverMap F E K ≫ xE = x := by
    have eq : coverMap F E K ≫ coverMap F (A u) E = coverMap F (A u) K := by
      unfold coverMap
      rw [← Functor.map_comp]
      rfl
    unfold xE
    rw [← Category.assoc, eq, hy, hu]
  have : Flat (coverMap F E K).left := (fieldExtension_fpqc E K).2.1
  have : Surjective (coverMap F E K).left := (fieldExtension_fpqc E K).1
  have hz : xE ∈ (center G).carrier (GaloisCocycle.cover F E) := by
    apply mem_center_of_flat_surjective (coverMap F E K)
    rw [hv]
    exact hx
  have hr : center G ≤ SubgroupFunctor.range t := by
    rw [← maximalTorusCentralizer F G hG.isConnectedReductive T t ht]
    exact center_le_torusCentralizer t
  obtain ⟨p,hp⟩ := SubgroupFunctor.mem_range.mp (hr _ hz)
  exact ⟨p, by rw [hp, hv]⟩

section Defect

variable (hG : IsSemisimple G)
  (z : Gal F → Gal F → Geom G) (hz : ∀ σ τ, IsCentralPoint (z σ τ))
  (m : Gal F → WidePoints G) (hm : IsLocallyConstant m)
  (hd : ∀ σ τ, m σ * action G σ (m τ) * (m (σ * τ))⁻¹ = diagonal G (z σ τ))

include hG in
private theorem diagonal_injective : Function.Injective (diagonal G) := by
  have := hG.isConnectedReductive.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  exact CocharacterDatum.affineMap_injective (G := G) _
    (Algebra.TensorProduct.includeLeft_injective
      (NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers F) F))

private theorem defect_identity {M : Type*} [Group M] (a b c d e f z t : M)
    (hz : b * c * d⁻¹ = z) (ht : a * b * e⁻¹ = t)
    (hza : Commute z a) (htc : Commute t (e * c * f⁻¹)) :
    z * (a * d * f⁻¹) = e * c * f⁻¹ * t := by
  rw [← htc.eq, ← mul_assoc, ← mul_assoc, hza.eq, ← hz, ← ht]
  group

include hG hz hd in
/-- The defect equation over the geometric adeles forces the geometric
factor set to satisfy the two-cocycle equation. -/
theorem central_cocycle (σ τ j : Gal F) :
    (σ • z τ j) * z σ (τ * j) = z (σ * τ) j * z σ τ := by
  have hc (s t : Gal F) (x : WidePoints G) : Commute (diagonal G (z s t)) x :=
    GroupScheme.commute_of_mem_center
      ((center G).comp_mem (ringTestMap F
        (Algebra.TensorProduct.includeLeft : K →ₐ[F] GeomAdeles F)) (hz s t)) _
  have hcomm := (hc τ j (action G σ⁻¹ (m σ))).map (action G σ)
  have hσ : action G σ (action G σ⁻¹ (m σ)) = m σ := by
    change (action G σ * action G σ⁻¹) (m σ) = _
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [hσ] at hcomm
  apply diagonal_injective hG
  rw [map_mul, map_mul, ← action_diagonal_smul, ← hd σ (τ * j), ← hd (σ * τ) j, mul_assoc σ]
  have he := congrArg (action G σ) (hd τ j)
  rw [map_mul, map_mul, map_inv] at he
  have ee : action G σ (action G τ (m j)) = action G (σ * τ) (m j) := by
    rw [map_mul]; rfl
  rw [ee] at he
  exact defect_identity _ _ _ _ _ _ _ _ he (hd σ τ) hcomm (hc σ τ _)

open scoped NumberField.AdeleRing in
set_option maxHeartbeats 700000 in
include hG hm hd in
/-- The argument field may be taken from any finite level carrying the
adelic cochain, without choosing a torus. -/
theorem central_arguments :
    ∃ L : FiniteGaloisIntermediateField F K,
      ∀ σ τ σ' τ' : Gal F, σ.restrictNormal L = σ'.restrictNormal L →
        τ.restrictNormal L = τ'.restrictNormal L → z σ τ = z σ' τ' := by
  have := hG.isConnectedReductive.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have := hG.isConnectedReductive.smooth
  obtain ⟨L, b, hb⟩ := factor_cochain (G := G) (A := 𝔸[F]) m hm
  refine ⟨L, fun σ τ σ' τ' hσ hτ => diagonal_injective hG ?_⟩
  rw [← hd, ← hd, ← hb σ, ← hb τ, ← hb (σ * τ), ← hb σ', ← hb τ', ← hb (σ' * τ')]
  change _ * TensorGaloisPoint.conjugate F K 𝔸[F] G σ _ * _ =
    _ * TensorGaloisPoint.conjugate F K 𝔸[F] G σ' _ * _
  have e (s t : Gal F) : (s * t).restrictNormal L = s.restrictNormal L * t.restrictNormal L :=
    map_mul (AlgEquiv.restrictNormalHom L) s t
  rw [← Elliptic.affineMap_levelMap_conjugate, ← Elliptic.affineMap_levelMap_conjugate,
    e, e, hσ, hτ]

end Defect

section Realization

/-- Solvability over the larger field for torsion factor sets whose
arguments factor through the smaller one. -/
def SolvesFactorSets (F L E : Type u) [Field F] [Field L] [Field E]
    [Algebra F L] [Algebra F E] [Algebra L E] [IsScalarTower F L E] [Normal F L]
    (B : Rep.{u} (ULift.{u} ℤ) Gal(E/F)) : Prop :=
  ∀ z : Gal(E/F) → Gal(E/F) → B,
    (∀ g h j, B.ρ g (z h j) + z g (h * j) = z (g * h) j + z g h) →
    (∀ g h g' h' : Gal(E/F), g.restrictNormal L = g'.restrictNormal L →
      h.restrictNormal L = h'.restrictNormal L → z g h = z g' h') →
    ∀ {n : ℕ}, n ≠ 0 → (∀ g h, n • z g h = 0) →
    ∃ b : Gal(E/F) → B, ∀ g h, b g + B.ρ g (b h) - b (g * h) = z g h

variable (L E : FiniteGaloisIntermediateField F (AlgebraicClosure F))
  [Algebra L E] [IsScalarTower F L E] [IsScalarTower L E (AlgebraicClosure F)]
  (B : Rep.{u} (ULift.{u} ℤ) Gal(E/F))

include L E in
set_option maxHeartbeats 600000 in
/-- Transport a geometric cocycle to an injectively embedded finite-level
coefficient module, solve there, and inflate the resulting cochain. -/
theorem realize_on_module (p : Multiplicative B →* Geom G) (hi : Function.Injective p)
    (he : ∀ (σ : Gal F) (x : B),
      p (Multiplicative.ofAdd (B.ρ (σ.restrictNormal E) x)) =
        σ • p (Multiplicative.ofAdd x))
    (hs : SolvesFactorSets F L E B)
    (z : Gal F → Gal F → Geom G)
    (h : ∀ σ τ, z σ τ ∈ p.range)
    (hz : ∀ σ τ j, (σ • z τ j) * z σ (τ * j) = z (σ * τ) j * z σ τ)
    (hl : ∀ σ τ σ' τ' : Gal F, σ.restrictNormal L = σ'.restrictNormal L →
      τ.restrictNormal L = τ'.restrictNormal L → z σ τ = z σ' τ')
    {n : ℕ} (hn : n ≠ 0) (ht : ∀ σ τ, z σ τ ^ n = 1) :
    ∃ b : Gal F → Geom G, IsLocallyConstant b ∧ ∀ σ τ, defect b σ τ = z σ τ := by
  let d : Gal F →* Gal(E/F) := AlgEquiv.restrictNormalHom E
  let r : Gal(E/F) →* Gal(L/F) := AlgEquiv.restrictNormalHom L
  have hd : Function.Surjective d := AlgEquiv.restrictNormalHom_surjective _
  have hr (σ : Gal F) : σ.restrictNormal L = r (d σ) :=
    IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply L E σ
  choose f hf using fun g j : Gal(E/F) => h (g.liftNormal K) (j.liftNormal K)
  let c : Gal(E/F) → Gal(E/F) → B := fun g j => (f g j).toAdd
  let P := fun x : B => p (Multiplicative.ofAdd x)
  have inj : Function.Injective P := fun _ _ e => congrArg Multiplicative.toAdd (hi e)
  have hP (x y : B) : P (x + y) = P x * P y := map_mul p _ _
  have hc (σ τ : Gal F) : P (c (d σ) (d τ)) = z σ τ := by
    refine (hf _ _).trans (hl _ _ _ _ ?_ ?_)
    · rw [hr, hr σ, show d ((d σ).liftNormal K) = d σ from (d σ).restrict_liftNormal K]
    · rw [hr, hr τ, show d ((d τ).liftNormal K) = d τ from (d τ).restrict_liftNormal K]
  have ha (σ : Gal F) (x : B) : P (B.ρ (d σ) x) = σ • P x := he σ x
  have h₂ (g j k : Gal(E/F)) : B.ρ g (c j k) + c g (j*k) = c (g*j) k + c g j := by
    obtain ⟨σ,rfl⟩ := hd g
    obtain ⟨τ,rfl⟩ := hd j
    obtain ⟨a,rfl⟩ := hd k
    apply inj
    rw [hP, hP, ha, ← map_mul d, ← map_mul d, hc, hc, hc, hc, hz]
  have hfib (g j g' j' : Gal(E/F)) (eg : r g = r g') (ej : r j = r j') :
      c g j = c g' j' := by
    obtain ⟨σ,rfl⟩ := hd g
    obtain ⟨τ,rfl⟩ := hd j
    obtain ⟨a,rfl⟩ := hd g'
    obtain ⟨b,rfl⟩ := hd j'
    apply inj
    rw [hc, hc]
    exact hl _ _ _ _ (by rw [hr, hr, eg]) (by rw [hr, hr, ej])
  have htor (g j : Gal(E/F)) : n • c g j = 0 := by
    obtain ⟨σ,rfl⟩ := hd g
    obtain ⟨τ,rfl⟩ := hd j
    apply inj
    change p (Multiplicative.ofAdd (c (d σ) (d τ)) ^ n) = p 1
    rw [map_pow, map_one]
    exact (congrArg (· ^ n) (hc σ τ)).trans (ht σ τ)
  obtain ⟨b,hb⟩ := hs c h₂ hfib hn htor
  have hloc : IsLocallyConstant (fun σ : Gal F => d σ) :=
    (IsLocallyConstant.iff_continuous _).mpr (InfiniteGalois.restrictNormalHom_continuous E.1)
  refine ⟨fun σ => P (b (d σ)), hloc.comp (P ∘ b), fun σ τ => ?_⟩
  have hsub (x y : B) : P (x - y) = P x * (P y)⁻¹ := by
    rw [sub_eq_add_neg, hP]
    exact congrArg (P x * ·) (map_inv p (Multiplicative.ofAdd y))
  have e := congrArg P (hb (d σ) (d τ))
  rw [hsub, hP, ha, ← map_mul d, hc] at e
  exact e

end Realization

end Langlands.Stabilization.TwistedElliptic.Adelic
