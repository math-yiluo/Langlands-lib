import Langlands.Stabilization.TwistedElliptic.IdeleFactor
import Langlands.Stabilization.TwistedElliptic.WeilFixed
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Extending characters from Galois-fixed tensors of idèle classes -/

noncomputable section

open CategoryTheory NumberField Multiplicative groupCohomology
open scoped MonoidalCategory TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.TorusClass

open Elliptic.GlobalTateNakayama Elliptic.AdelicLocalization
open Endoscopy Endoscopy.LocalDuality ClassFieldTheory.Global
open _root_.Langlands.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

attribute [local instance] level_numberField levelFintype relativeIdeleClassAction

namespace TensorExtension

/-- Integral scalars in the universe of the number field. -/
abbrev Scalar := Tate.IntegralScalar.{0}
local notation "R" => Scalar
variable {F : Type} [Field F] [NumberField F] (E : Level F) (N : Rep.{0} R Gal(E/F))

local notation "M" => classRep F E
local notation "A" => M ⊗[R] N
local notation "C" => IdeleClasses E

variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R N)

private def basisEquiv : (A) ≃ₗ[R] (ι → M) :=
  (TensorProduct.equivFinsuppOfBasisRight b).trans (Finsupp.linearEquivFunOnFinite R M ι)

/-- Coordinate isomorphism associated to an integral basis of the lattice. -/
def coord : Multiplicative (A) ≃* (ι → C) where
  toFun x i := (basisEquiv E N b x.toAdd i).toMul
  invFun y := ofAdd ((basisEquiv E N b).symm (fun i => Additive.ofMul (y i)))
  left_inv x := congrArg ofAdd ((basisEquiv E N b).symm_apply_apply x.toAdd)
  right_inv y := funext fun i => congrArg (fun v : ι → M => (v i).toMul)
    ((basisEquiv E N b).apply_symm_apply (fun j => Additive.ofMul (y j)))
  map_mul' x y := by
    funext i
    simp only [toAdd_mul, map_add, Pi.add_apply, Pi.mul_apply]
    rfl

theorem coord_tmul (a : C) (x : N) (i : ι) :
    coord E N b (ofAdd ((Additive.ofMul a : M) ⊗ₜ[R] x)) i = a ^ (b.repr x i).down := by
  change (TensorProduct.equivFinsuppOfBasisRight («M» := M) b (Additive.ofMul a ⊗ₜ[R] x) i).toMul = _
  rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
  rfl

theorem coord_symm (y : ι → C) :
    (coord E N b).symm y = ∏ i, ofAdd (Additive.ofMul (y i) ⊗ₜ[R] b i : A) := by
  apply (coord E N b).injective
  rw [MulEquiv.apply_symm_apply, map_prod]
  funext i
  rw [Finset.prod_apply, Finset.prod_eq_single i]
  · rw [coord_tmul, Module.Basis.repr_self, Finsupp.single_eq_same]
    exact (zpow_one _).symm
  · intro j _ hji
    rw [coord_tmul, Module.Basis.repr_self, Finsupp.single_eq_of_ne hji.symm]
    exact zpow_zero _
  · simp

/-- Forward coordinate map as a homomorphism. -/
abbrev toCoord : Multiplicative (A) →* (ι → C) := (coord E N b).toMonoidHom

/-- Inverse coordinate map as a homomorphism. -/
abbrev fromCoord : (ι → C) →* Multiplicative (A) := (coord E N b).symm.toMonoidHom

variable {Y : Type*} [CommGroup Y] [TopologicalSpace Y] [IsTopologicalGroup Y]

/-- Continuous evaluation on one tensor at a time. -/
def Regular (f : Multiplicative (A) →* Y) : Prop :=
  ∀ x : N, Continuous fun a : C => f (ofAdd ((Additive.ofMul a : M) ⊗ₜ[R] x))

theorem regular_coord : Regular (Y := ι → C) E N (toCoord E N b) := by
  intro x
  apply continuous_pi
  intro i
  simp only [toCoord, MulEquiv.coe_toMonoidHom, coord_tmul]
  exact continuous_id.zpow _

include b in
theorem regular_iff (f : Multiplicative (A) →* Y) :
    Regular E N f ↔ Continuous (f.comp (fromCoord E N b)) := by
  constructor
  · intro h
    simp only [fromCoord, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_def,coord_symm,map_prod]
    exact continuous_finsetProd _ fun i _ => (h (b i)).comp (continuous_apply i)
  · intro h x
    have ht := h.comp (regular_coord E N b x)
    simpa only [toCoord, fromCoord, Function.comp_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply] using ht

private def act (s : Gal(E/F)) : Multiplicative (A) →* Multiplicative (A) :=
  ((M ⊗ N).ρ s).toAddMonoidHom.toMultiplicative

private theorem continuous_act (s : Gal(E/F)) :
    Continuous (((toCoord E N b).comp (act E N s)).comp
      (fromCoord E N b)) := by
  apply (regular_iff (Y := ι → C) E N b ((toCoord E N b).comp (act E N s))).mp
  intro x
  change Continuous fun a : C => coord E N b (ofAdd
    ((Additive.ofMul (relativeIdeleClassAut F E s a) : M) ⊗ₜ[R] (N.ρ s x)))
  exact (regular_coord E N b (N.ρ s x)).comp (continuous_relativeIdeleClassAut F E s)

/-- The sum of the Galois translates, written multiplicatively. -/
def normMap : Multiplicative (A) →* Multiplicative (A) :=
  ((M ⊗ N).ρ.norm).toAddMonoidHom.toMultiplicative

private theorem normMap_apply (x : Multiplicative (A)) :
    normMap E N x = ∏ s : Gal(E/F), act E N s x := by
  change ofAdd ((M ⊗ N).ρ.norm x.toAdd) = _
  rw [Representation.norm, LinearMap.sum_apply, ofAdd_sum]
  rfl

private def fixed : Subgroup (Multiplicative (A)) where
  carrier := {x | ∀ s, act E N s x = x}
  one_mem' s := map_one _
  mul_mem' := fun {x y} hx hy s => by rw [map_mul,hx s,hy s]
  inv_mem' := fun {x} hx s => by rw [map_inv,hx s]

private theorem fixed_closed :
    IsClosed (↑((fixed E N).comap (G := ι → C) (fromCoord E N b)) : Set (ι → C)) := by
  have : T2Space (C) := Langlands.Endoscopy.Rigid.Global.LevelFirst.t2_ideleClasses E
  let f := fun s => ((toCoord E N b).comp (act E N s)).comp
    (fromCoord E N b)
  have he : (↑((fixed E N).comap (G := ι → C) (fromCoord E N b)) : Set (ι → C)) =
      ⋂ s, {x | f s x = x} := by
    ext x
    rw [Set.mem_iInter]
    change (∀ s, act E N s ((coord E N b).symm x) = (coord E N b).symm x) ↔
      ∀ s, coord E N b (act E N s ((coord E N b).symm x)) = x
    exact forall_congr' fun _ => (coord E N b).toEquiv.eq_symm_apply
  rw [he]
  exact isClosed_iInter fun s => isClosed_eq (continuous_act E N b s) continuous_id

private def coordNorm : (ι → C) →* (ι → C) :=
  ((toCoord E N b).comp (normMap E N)).comp (fromCoord E N b)

private theorem continuous_coordNorm : Continuous (coordNorm E N b) := by
  have he : ⇑(coordNorm E N b) = fun x =>
      ∏ s : Gal(E/F), coord E N b (act E N s ((coord E N b).symm x)) := by
    funext x
    change coord E N b (normMap E N ((coord E N b).symm x)) = _
    rw [normMap_apply, map_prod]
  rw [he]
  exact continuous_finsetProd _ fun s _ => continuous_act E N b s

variable [Module.Free R N] [Module.Finite R N]

private theorem norm_cover :
    ∃ c : (Gal(E/F) → N) → Multiplicative (A),
      ∀ x ∈ fixed E N, ∃ i y, x = c i * normMap E N y := by
  obtain ⟨a, ha⟩ : ∃ a : cocycles₂ M, H2π M a = Elliptic.arithmeticClasses F E :=
    H2_induction_on (Elliptic.arithmeticClasses F E) fun a => ⟨a, rfl⟩
  have ht : Tate.IsTateClass M (H2π M a) := ha.symm ▸ arithmetic_isTateClass F E
  refine ⟨fun i => ofAdd (-(∑ g, barTensor M N a 0 g (i g))), ?_⟩
  intro x hx
  have hi : ∀ s, (M ⊗ N : Rep.{0} R Gal(E/F)).ρ s x.toAdd = x.toAdd := fun s => congrArg toAdd (hx s)
  obtain ⟨v,i,_,he⟩ := Augmentation.invariant_transfer (N := N) a ht x.toAdd hi
  refine ⟨i,ofAdd v,?_⟩
  change ofAdd x.toAdd = ofAdd (-(∑ g, barTensor M N a 0 g (i g))) * ofAdd ((M ⊗ N : Rep.{0} R Gal(E/F)).ρ.norm v)
  rw [he, sub_eq_add_neg, add_comm, ofAdd_add, Representation.norm, LinearMap.sum_apply]
  rfl

/-- Continuity after precomposing with the norm gives a continuous extension
of the restriction to the Galois-fixed subgroup. -/
theorem extend (χ : Multiplicative (A) →* ℂˣ) (hc : Regular E N (χ.comp (normMap E N))) :
    ∃ ψ : Multiplicative (A) →* ℂˣ, Regular E N ψ ∧
      ∀ x : Multiplicative (A), (∀ s, (M ⊗ N).ρ s x.toAdd = x.toAdd) → ψ x = χ x := by
  classical
  let κ := Module.Free.ChooseBasisIndex R N
  let d : Module.Basis κ R N := Module.Free.chooseBasis R N
  have : Countable N := Function.Injective.countable d.repr.injective
  have : T2Space (C) := Langlands.Endoscopy.Rigid.Global.LevelFirst.t2_ideleClasses E
  have : SigmaCompactSpace (C) := ideleClasses_sigmaCompact E
  let f := coord E N d
  let H := (fixed E N).comap (G := κ → C) (fromCoord E N d)
  let U := coordNorm E N d
  let χ' := χ.comp (fromCoord E N d)
  have hχ : Continuous (χ'.comp U) := by
    have he : χ'.comp U = (χ.comp (normMap E N)).comp (fromCoord E N d) := by
      ext x
      simp only [χ',U,coordNorm,toCoord,fromCoord,MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    rw [he]
    exact (regular_iff E N d _).mp hc
  obtain ⟨c,hc'⟩ := norm_cover E N
  have hcover : ∀ x ∈ H, ∃ i y, x = f (c i) * U y := by
    intro x hx
    obtain ⟨i,y,hy⟩ := hc' (f.symm x) hx
    refine ⟨i,f y,?_⟩
    change x = f (c i) * f (normMap E N (f.symm (f y)))
    rw [MulEquiv.symm_apply_apply, ← map_mul, ← hy, MulEquiv.apply_symm_apply]
  have hUH : ∀ x, U x ∈ H := by
    intro x
    change f.symm (f (normMap E N (f.symm x))) ∈ fixed E N
    rw [MulEquiv.symm_apply_apply]
    exact fun g => congrArg ofAdd ((M ⊗ N).ρ.self_norm_apply g (f.symm x).toAdd)
  have hpow : ∀ x ∈ H, U x = x ^ Fintype.card Gal(E/F) := by
    intro x hx
    change ∀ s, act E N s (f.symm x) = f.symm x at hx
    change f (normMap E N (f.symm x)) = _
    simp only [normMap_apply, hx, Finset.prod_const, Finset.card_univ, map_pow,
      MulEquiv.apply_symm_apply]
  obtain ⟨ψ,hψ⟩ := ((ideleFactor E).pi κ).extend H (fixed_closed E N d)
    U (continuous_coordNorm E N d) χ' hχ (fun i => f (c i)) hcover hUH
    Fintype.card_ne_zero hpow
  refine ⟨ψ.toMonoidHom.comp (toCoord E N d), fun x => ψ.continuous.comp
    (regular_coord E N d x), ?_⟩
  intro x hx
  have hfx : f x ∈ H := by
    change f.symm (f x) ∈ fixed E N
    rw [MulEquiv.symm_apply_apply]
    exact fun s => congrArg ofAdd (hx s)
  change ψ (f x) = χ x
  rw [hψ _ hfx]
  exact congrArg χ (f.symm_apply_apply x)

end TensorExtension

end Langlands.Stabilization.TwistedElliptic.TorusClass
