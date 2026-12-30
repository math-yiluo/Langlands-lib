import Langlands.Stabilization.StandardModel.CentralizerReductive
import Langlands.Algebra.AdjointCentralizerTransverseAction
import Mathlib.Algebra.Lie.AdjointAction.Basic

/-! # Connected centralizers of semisimple normalizing matrices -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic.SemisimpleFixed

open Endoscopy.Parameter Coefficient StandardModel StandardModel.TangentExp
  StandardModel.MatrixTangentLie StandardModel.SigmaRecursion StandardModel.SigmaReductions
  StandardModel.WeylQuotient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {n : ℕ} {G : Subgroup (ComplexGL n)} {s : ComplexGL n} {X Y : Mat n}

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem commutator (hs : Module.End.IsSemisimple (Matrix.toLin' s.val))
    (h : s.val * (s.val * X - X * s.val) = (s.val * X - X * s.val) * s.val) :
    s.val * X = X * s.val := by
  let e := Matrix.toLinAlgEquiv' (n := Fin n) (R := ℂ)
  let d := LieAlgebra.ad ℂ (Module.End ℂ (Fin n → ℂ)) (e s.val)
  have hd : Module.End.IsSemisimple d := LieAlgebra.ad_isSemisimple_of_isSemisimple hs
  have hker : d (e X) ∈ d.ker := by
    change e s.val * (e s.val * e X - e X * e s.val) -
      (e s.val * e X - e X * e s.val) * e s.val = 0
    rw [← map_mul, ← map_mul, ← map_sub, ← map_mul, ← map_mul, h, sub_self]
  have hz := Submodule.disjoint_def.mp
    (Langlands.Algebra.isCompl_ker_range_of_isSemisimple hd).disjoint _ hker ⟨e X,rfl⟩
  apply e.injective
  rw [map_mul,map_mul]
  exact sub_eq_zero.mp hz

private theorem fixed_iff : adj s X = X ↔ s.val * X = X * s.val := by
  constructor
  · intro h
    conv => rhs; lhs; rw [← h]
    simp [adj,mul_assoc]
  · intro h
    rw [adj,h,mul_assoc,Units.mul_inv,mul_one]

private theorem fixed_difference (hs : Module.End.IsSemisimple (Matrix.toLin' s.val))
    (h : adj s (adj s X - X) = adj s X - X) : adj s X - X = 0 := by
  have e : (adj s X - X) * s.val = s.val * X - X * s.val := by
    simp [sub_mul,adj,mul_assoc]
  apply sub_eq_zero.mpr
  apply fixed_iff.mpr
  apply commutator hs
  rw [← e, ← mul_assoc, fixed_iff.mp h, mul_assoc]

/-- Conjugation minus the identity on the ambient tangent space. -/
def difference (ha : Algebraic G) (s : ComplexGL n) (hn : ∀ g ∈ G, s * g * s⁻¹ ∈ G) :
    Module.End ℂ (space ha) where
  toFun X := ⟨adj s X.val - X.val, (space ha).sub_mem (adj_mem ha hn X.property) X.property⟩
  map_add' X Y := by
    apply Subtype.ext
    change adj s (X.val + Y.val) - (X.val + Y.val) = adj s X.val - X.val + (adj s Y.val - Y.val)
    simp only [adj,mul_add,add_mul]
    abel
  map_smul' c X := by
    apply Subtype.ext
    change adj s (c • X.val) - c • X.val = c • (adj s X.val - X.val)
    rw [adj,adj,mul_smul_comm,smul_mul_assoc,smul_sub]

theorem decomposition (ha : Algebraic G) (hn : ∀ g ∈ G, s * g * s⁻¹ ∈ G)
    (hs : Module.End.IsSemisimple (Matrix.toLin' s.val)) :
    IsCompl (difference ha s hn).range (difference ha s hn).ker := by
  let f := difference ha s hn
  apply (Submodule.isCompl_iff_disjoint f.range f.ker f.finrank_range_add_finrank_ker.ge).mpr
  refine Submodule.disjoint_def.mpr ?_
  rintro _ ⟨x,rfl⟩ hx
  apply Subtype.ext
  apply fixed_difference hs
  exact sub_eq_zero.mp (congrArg Subtype.val (show f (f x) = 0 from hx))

theorem pairing (ha : Algebraic G) (hc : neutral G = G) (hn : ∀ g ∈ G, s * g * s⁻¹ ∈ G)
    (hs : Module.End.IsSemisimple (Matrix.toLin' s.val))
    (hx : Tangent (neutral (cent G s)) X)
    (ho : ∀ Z, Tangent (neutral (cent G s)) Z → (X * Z).trace = 0)
    (hy : Tangent G Y) : (X * Y).trace = 0 := by
  have he := CentralizerReductive.fixed ha hc hx
  have hi : adj s⁻¹ X = X := by
    calc
      _ = adj s⁻¹ (adj s X) := by rw [he]
      _ = X := by rw [← adj_mul,inv_mul_cancel,adj_one]
  let f := difference ha s hn
  have hY : (⟨Y,hy⟩ : space ha) ∈ f.range ⊔ f.ker := by
    rw [(decomposition ha hn hs).sup_eq_top]
    trivial
  obtain ⟨_,⟨z,rfl⟩,v,hv,h⟩ := Submodule.mem_sup.mp hY
  have e : adj s v.val = v.val := sub_eq_zero.mp (congrArg Subtype.val (show f v = 0 from hv))
  have h' : adj s z.val - z.val + v.val = Y := congrArg Subtype.val h
  rw [← h',mul_add,Matrix.trace_add,ho _ (CentralizerReductive.tangent ha hc v.property e),add_zero,
    mul_sub,Matrix.trace_sub,Matrix.trace_mul_comm X (adj s z.val),adj_trace,hi,Matrix.trace_mul_comm,
    sub_self]

/-- The connected centralizer in a connected reductive matrix group of a
semisimple matrix normalizing the group is reductive. -/
theorem reductive (hr : Reductive G) (hc : neutral G = G) (hn : ∀ g ∈ G, s * g * s⁻¹ ∈ G)
    (hs : Module.End.IsSemisimple (Matrix.toLin' s.val)) : Reductive (neutral (cent G s)) := by
  have ha := (EllipticLift.algebraic_cent hr.1 hc s).neutral
  refine ⟨ha,?_⟩
  intro U hU hu _ hnormal un
  apply UnipotentTangent.eq_bot hu un
  intro X hx
  have hx' : Tangent (neutral (cent G s)) X := fun p h => hx p fun y hy => h y (hU hy)
  have hxG : Tangent G X := fun p h => hx' p fun y hy =>
    h y (neutral_le_self _ (neutral_le_self _ hy).1)
  refine TraceRadical.trivial hr ⟨hxG,fun Y hy => ?_⟩ (UnipotentTangent.nilpotent hu un hx)
  exact pairing hr.1 hc hn hs hx' (UnipotentTangent.orthogonal hu ha un hnormal hx) hy

end Langlands.Stabilization.TwistedElliptic.SemisimpleFixed
