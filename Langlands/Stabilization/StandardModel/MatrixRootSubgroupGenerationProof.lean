import Langlands.Stabilization.StandardModel.MatrixRootSubgroupGenerationStatement
import Langlands.Stabilization.Coefficient.SemisimpleCentralizerProof
import Langlands.Geometry.Manifold.LinearLieGroup.ProductCoordinates

/-! # Generation of a connected reductive matrix group by a torus and root curves -/

noncomputable section

set_option autoImplicit false

open Matrix Multiplicative
open Langlands.LinearLieGroup hiding lieAlgebra
open Langlands.Group.AlgebraicMatrixPowers Langlands.Group.MatrixGroupLieAlgebra
open Langlands.Group.MatrixTorusFixingInner Langlands.Group.DiagonalTorusLie
open Langlands.Algebra.HarishChandra
open scoped Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.Stabilization.StandardModel

namespace RootSubgroupGeneration

/-- A subgroup containing one-parameter subgroups in a spanning set of directions
contains the entire connected linear Lie group. -/
theorem eq_top_of_span {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] [FiniteDimensional ℝ A] {G : Subgroup Aˣ}
    {L : Submodule ℝ A} (h : IsExpLieAlgebra G L) (K : Subgroup G) (hcG : ConnectedSpace G)
    (hspan : Submodule.span ℝ {v : L | ∀ t : ℝ, h.expG (t • v) ∈ K} = ⊤) : K = ⊤ := by
  classical
  obtain ⟨s, hs, hsp, hli⟩ := exists_linearIndependent ℝ
    {v : L | ∀ t : ℝ, h.expG (t • v) ∈ K}
  let : Fintype s := hli.setFinite.fintype
  let b₀ : Module.Basis s ℝ L := Module.Basis.mk hli (by rw [Subtype.range_coe, hsp, hspan])
  have hb₀ (i : s) : b₀ i = i.val := Module.Basis.mk_apply _ _ _
  let b := b₀.reindex (Fintype.equivFin s)
  have hb (i : Fin (Fintype.card s)) (t : ℝ) : h.expG (t • b i) ∈ K := by
    simp only [b, Module.Basis.reindex_apply, hb₀]
    exact hs ((Fintype.equivFin s).symm i).property t
  have hprod (u : Fin (Fintype.card s) → ℝ) : h.prodExp b u ∈ K := by
    unfold IsExpLieAlgebra.prodExp
    apply K.list_prod_mem
    intro g hg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    exact hb i (u i)
  obtain ⟨S, T, ψ, -, hT, h0, hST, hTS, -, hright, -, hnear⟩ := h.exists_prodExp_coord b
  have hopen : IsOpen (K : Set G) := by
    apply K.isOpen_of_mem_nhds (g := 1)
    have hlog : ContinuousOn (logCoord b) h.nhdOne :=
      (contDiffOn_logCoord b).continuousOn.mono h.nhdOne_subset_target
    have hU := (hlog.isOpen_inter_preimage h.isOpen_nhdOne hT).preimage (continuous_val_val G)
    have h1 : logCoord b (1 : A) ∈ T := by
      rw [logCoord_one, ← prodExpCoord_zero b]
      exact hST h0
    refine Filter.mem_of_superset (hU.mem_nhds (x := (1 : G)) ⟨h.one_mem_nhdOne, h1⟩) ?_
    intro g hg
    have he := h.prodExp_coord_eq b hright (fun w hw => hnear _ (hTS hw)) (y := g) hg.1 hg.2
    rw [← he]
    exact hprod _
  have hc : IsClopen (K : Set G) := ⟨K.isClosed_of_isOpen hopen, hopen⟩
  exact SetLike.coe_injective (hc.eq_univ ⟨1, K.one_mem⟩)

variable {n : ℕ} {X : Type} [AddCommGroup X]
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

variable {G H : Subgroup (GL (Fin n) ℂ)} (hG : IsPolynomiallyDefined G)
    (hHG : H ≤ G) (j : (Multiplicative X →* ℂˣ) →* GL (Fin n) ℂ)
    {p : GL (Fin n) ℂ} {w : Fin n → X}
    (hp : ∀ z, (p * j z * p⁻¹).val = diagonal (fun i => (z (ofAdd (w i)) : ℂ)))

include hHG hp in
/-- A curve in the possibly nonclosed subgroup supplies a nonzero weight vector
in the ambient Lie algebra whose whole complex exponential line lies in the subgroup. -/
theorem exists_velocity {x : X} (hx : IsCurveRoot H j x) :
    ∃ V ∈ lieAlgebra G hG, V ≠ 0 ∧ (∀ z : ℂ, expUnit Mat (z • V) ∈ H) ∧
      ∀ f : X →+ ℂ, torusLie p w f * V - V * torusLie p w f = f x • V := by
  obtain ⟨-, u, hinj, hadd, hmem, hpoly, hconj⟩ := hx
  let hu : Elliptic.DualModelConstruction.PolyCurve u := ⟨hadd, hpoly⟩
  have hexp (z : ℂ) : expUnit Mat (z • hu.velocity) ∈ H := by
    have he : expUnit Mat (z • hu.velocity) = u z := by
      apply Units.ext
      rw [coe_expUnit]
      exact (hu.val_eq_exp z).symm
    rw [he]
    exact hmem z
  refine ⟨hu.velocity, ?_, hu.velocity_ne_zero hinj, hexp, ?_⟩
  · rw [mem_lieAlgebra_iff]
    intro t
    have he : t • hu.velocity = (t : ℂ) • hu.velocity := by
      ext i k
      simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [he]
    exact hHG (hexp _)
  · exact commutator_torusLie_of_conj j hp (x := x) fun z =>
      Langlands.Endoscopy.Cover.RootsForward.velocity_conj hu (j z) _ (hconj z)

variable [Module.Free ℤ X] (hj : Function.Injective j) (hS : IsPolynomiallyDefined j.range)
    (hjH : j.range ≤ H) (hroot : ∀ x, IsCurveRoot G j x → IsCurveRoot H j x)

include hHG hp hj hjH hroot in
/-- Every element of each Cartan weight space exponentiates into the subgroup.
For a nonzero weight, one curve suffices since the weight space is a complex line. -/
theorem exp_mem_of_weight
    (hR : CartanRootDecomposition ((lieAlgebra j.range hS).comap (lieAlgebra G hG).incl))
    (α : (lieAlgebra j.range hS).comap (lieAlgebra G hG).incl → ℂ)
    (v : lieAlgebra G hG) (hv : v ∈ LieModule.weightSpace (lieAlgebra G hG) α) (z : ℂ) :
    expUnit Mat (z • (v : Mat)) ∈ H := by
  by_cases hα : α = 0
  · subst α
    have ht : v ∈ ((lieAlgebra j.range hS).comap (lieAlgebra G hG).incl).toSubmodule := by
      rw [← hR.zero_weight]
      exact hv
    exact hjH (expUnit_complex_smul_mem (show (v : Mat) ∈ lieAlgebra j.range hS from ht) z)
  by_cases hv0 : v = 0
  · subst v
    exact hjH (expUnit_complex_smul_mem (lieAlgebra j.range hS).zero_mem z)
  let e := torusCartanEquiv j hG hj hp hS (hjH.trans hHG)
  have hweight (a : lieAlgebra G hG) : a ∈ LieModule.weightSpace (lieAlgebra G hG) α ↔
      ∀ f, torusLie p w f * (a : Mat) - (a : Mat) * torusLie p w f = α (e f) • (a : Mat) := by
    rw [LieModule.mem_weightSpace]
    constructor
    · intro ha f
      exact congrArg Subtype.val (ha (e f))
    · intro ha y
      obtain ⟨f, rfl⟩ := e.surjective y
      exact Subtype.ext (ha f)
  have hc := (hweight v).mp hv
  have hvne : (v : Mat) ≠ 0 := fun h => hv0 (Subtype.ext h)
  obtain ⟨i, k, hik⟩ : ∃ i k, conj p (v : Mat) i k ≠ 0 := by
    by_contra h
    push Not at h
    exact hvne (eq_zero_of_conj_eq_zero p (Matrix.ext fun i k => h i k))
  have hx (f : X →+ ℂ) : α (e f) = f (w i - w k) :=
    eq_of_commutator_torusLie (c := fun f => α (e f)) hc hik f
  have hx0 : w i - w k ≠ 0 := by
    intro h0
    apply hα
    funext y
    obtain ⟨f, rfl⟩ := e.surjective y
    change α (e f) = 0
    rw [hx, h0, map_zero]
  have hcurve := isCurveRoot_of_commutator j hG hp v.property hvne hx0
    (fun f => by rw [hc f, hx f])
  obtain ⟨V, hV, hVne, hexp, hcomm⟩ :=
    exists_velocity (hG := hG) (hHG := hHG) (j := j) (hp := hp) (hroot _ hcurve)
  let W := LieModule.weightSpace (lieAlgebra G hG) α
  have hVW : (⟨V, hV⟩ : lieAlgebra G hG) ∈ W := by
    apply (hweight _).mpr
    intro f
    rw [hx f]
    exact hcomm f
  let b : W := ⟨⟨V, hV⟩, hVW⟩
  have hb : b ≠ 0 := fun h => hVne (congrArg (fun a : W => ((a : lieAlgebra G hG) : Mat)) h)
  have hdim : Module.finrank ℂ W = 1 := by
    apply hR.finrank_weight α hα
    intro hbot
    rw [hbot] at hv
    exact hv0 ((LieSubmodule.mem_bot _).mp hv)
  obtain ⟨c, hcV⟩ := (finrank_eq_one_iff_of_nonzero' b hb).mp hdim ⟨v, hv⟩
  have he : c • V = (v : Mat) := congrArg (fun a : W => ((a : lieAlgebra G hG) : Mat)) hcV
  rw [← he, smul_smul]
  exact hexp _

end RootSubgroupGeneration

/-- A subgroup containing the self-centralizing torus and a polynomial root curve
for every root is the whole connected reductive matrix group. -/
theorem matrixRootSubgroupGeneration : MatrixRootSubgroupGenerationStatement := by
  intro n X _ _ _ G H hAlg hconn hunip hHG j hj hjH hdiag hcent hroot
  obtain ⟨p, w, hp⟩ := hdiag
  have hG := Coefficient.SemisimpleCentralizerProof.isPolynomiallyDefined_of_algebraic hAlg
  have hS : IsPolynomiallyDefined j.range := by
    rw [← hcent]
    exact isPolynomiallyDefined_inf_centralizer hG _
  let L := lieAlgebra G hG
  let T := (lieAlgebra j.range hS).comap (lieAlgebra G hG).incl
  have : LieAlgebra.HasCentralRadical ℂ L := hasCentralRadical (hG := hG) hconn hunip
  have : T.IsCartanSubalgebra := isCartanSubalgebra j hG hp hS hcent (hjH.trans hHG)
  have hR := cartanRootDecomposition T
  let W (α : T → ℂ) : Submodule ℂ L := LieModule.weightSpace L α
  have hsum : (⨆ α, W α) = ⊤ := by
    rw [← LieSubmodule.iSup_toSubmodule, hR.span_weights, LieSubmodule.top_toSubmodule]
  have hclosed := isClosed_of_isPolynomiallyDefined hG
  let L₀ := lieSubmodule G hclosed
  let h := isExpLieAlgebra_of_isClosed G hclosed
  let K := H.comap G.subtype
  have hK : K = ⊤ := by
    apply RootSubgroupGeneration.eq_top_of_span h K (isConnected_iff_connectedSpace.mp hconn)
    let P := Submodule.span ℝ {v : L₀ | ∀ t : ℝ, h.expG (t • v) ∈ K}
    apply top_unique
    intro u _
    let v : L := ⟨u.val, u.property⟩
    have hv : v ∈ ⨆ α, W α := by
      rw [hsum]
      exact Submodule.mem_top
    refine Submodule.iSup_induction W (motive := fun a => (⟨a.val, a.property⟩ : L₀) ∈ P)
      hv ?_ P.zero_mem (fun _ _ ha hb => P.add_mem ha hb)
    intro α a ha
    apply Submodule.subset_span
    intro t
    change expUnit (Matrix (Fin n) (Fin n) ℂ) (t • a.val) ∈ H
    have he : t • a.val = (t : ℂ) • a.val := by
      ext i k
      simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [he]
    exact RootSubgroupGeneration.exp_mem_of_weight (hG := hG) (hHG := hHG) (j := j)
      (hp := hp) (hj := hj) (hS := hS) (hjH := hjH) (hroot := hroot) hR α a ha _
  refine le_antisymm hHG fun g hg => ?_
  change (⟨g, hg⟩ : G) ∈ K
  rw [hK]
  exact Subgroup.mem_top _

end Langlands.Stabilization.StandardModel
