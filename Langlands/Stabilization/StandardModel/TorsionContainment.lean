import Langlands.Stabilization.StandardModel.TorsionCoset

/-! Conjugating an element of finite order into a given maximal torus. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.TorsionContainment

open Endoscopy.Parameter Coefficient TangentExp MatrixSpecialization
  CentralQuotientReduction SigmaRecursion

variable {n : ℕ} {G T : Subgroup (ComplexGL n)} {s : ComplexGL n} {k : ℕ}

theorem family (ha : Algebraic G) (hc : neutral G = G) (hs : s ∈ G)
    (hk : 0 < k) (hp : s^k = 1) (c : TorusChart T) (hl : T ≤ neutral (cent G s))
    (hm : neutral (neutral (cent G s) ⊓ Subgroup.centralizer (T : Set _)) ≤ T) :
    ∃ F : Family (neutral G) (G × T), ∀ φ : F.ring →ₐ[ℂ] ℂ,
      ∃ a ∈ G, ∃ t ∈ T, ∀ i, φ (F.coord i) = vec (a*(s*t)*a⁻¹).val i := by
  let f (x : G × T) := x.1.val * (s*x.2.val) * x.1.val⁻¹
  let U := Set.range (fun u (x : G × T) => matrixCoords x.1.val u) ∪
    Set.range (fun u (x : G × T) => matrixCoords x.2.val u) ∪
    Set.range (fun i x => vec (f x).val i)
  let A := Algebra.adjoin ℂ U
  have hU : U.Finite := ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
  have hentry (i j) : (fun x => (f x).val i j) ∈ A :=
    Algebra.subset_adjoin (Or.inr ⟨(i,j),rfl⟩ : _ ∈ U)
  have hG (x : G × T) : f x ∈ neutral G := by
    have h := (neutral_le_self _ (hl x.2.property)).1
    rw [hc] at h ⊢
    exact G.mul_mem (G.mul_mem x.1.property (G.mul_mem hs h)) (G.inv_mem x.1.property)
  have hd (p : Pol n) (h : ∀ i, MvPolynomial.eval (vec (f i).val) p = 0) :
      ∀ g ∈ neutral G, MvPolynomial.eval (vec g.val) p = 0 := by
    rw [hc]
    apply TorsionCoset.dense ha hc hs hk hp c hl hm
    rintro _ ⟨a,hb,_,⟨t,ht,rfl⟩,rfl⟩
    exact h (⟨a,hb⟩,⟨t,ht⟩)
  let F : Family (neutral G) (G × T) :=
    ⟨A,Algebra.FiniteType.adjoin_of_finite hU,f,hG,hentry,hd⟩
  refine ⟨F,?_⟩
  intro φ
  obtain ⟨a,hb,hb',hb''⟩ := MatrixSpecialization.group (A := A) φ ha
    (fun x : G × T => x.1.val) (fun x => x.1.property)
    (fun u => Algebra.subset_adjoin (Or.inl (Or.inl ⟨u,rfl⟩) : _ ∈ U))
  obtain ⟨t,ht,ht',_⟩ := MatrixSpecialization.group (A := A) φ c.closed
    (fun x : G × T => x.2.val) (fun x => x.2.property)
    (fun u => Algebra.subset_adjoin (Or.inl (Or.inr ⟨u,rfl⟩) : _ ∈ U))
  have hv := (hb'.mul ((MatrixValue.constant φ s.val).mul ht')).mul hb''
  exact ⟨a,hb,t,ht,fun i => (hv i.1 i.2).value (hentry i.1 i.2)⟩

theorem into (hr : Reductive G) (hc : neutral G = G) (P : BasedTorus G)
    (hs : s ∈ G) (hk : 0 < k) (hp : s^k = 1) : ∃ x ∈ G, x*s*x⁻¹ ∈ P.T := by
  have hn : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hC := CentralizerReductive.reductive hr hc hs hn hp
  obtain ⟨Q⟩ := MaximalTorus.exists_based (neutral (cent G s))
  have hl : Q.T ≤ neutral (cent G s) := Q.le.trans (neutral_le_self _)
  have hm := MaximalTorus.centralizer hC Q.chart Q.le Q.maximal
  obtain ⟨F,hF⟩ := family hr.1 hc hs hk hp Q.chart hl hm
  obtain ⟨I,H,hH⟩ := TorusFamily.family hr P G.one_mem
  obtain ⟨φ,ψ,h⟩ := F.common H (neutral_idem G)
  obtain ⟨a,ha,t,ht,he⟩ := hF φ
  obtain ⟨b,hb,u,hu,hu',he'⟩ := hH ψ
  have e : a*(s*t)*a⁻¹ = b*u*b⁻¹ := by
    simp only [one_mul,inv_one,mul_one] at he'
    apply Units.ext
    ext i j
    exact (he (i,j)).symm.trans ((h (i,j)).trans (he' (i,j)))
  let x := b⁻¹*a
  have hx : x ∈ G := G.mul_mem (G.inv_mem (neutral_le_self _ hb)) ha
  have ex : x*(s*t)*x⁻¹ = u := by
    calc
      _ = b⁻¹*(a*(s*t)*a⁻¹)*b := by unfold x; group
      _ = u := by rw [e]; group
  have hle : Q.T ≤ neutral G := fun _ h => (neutral_le_self _ (hl h)).1
  have comm (y) (hy : y ∈ Q.T) : y*(s*t) = s*t*y := by
    have hys := Subgroup.mem_centralizer_singleton_iff.mp (neutral_le_self _ (hl hy)).2
    rw [← mul_assoc,hys,mul_assoc,WeylCoordinates.commutes Q.chart hy ht,mul_assoc]
  have ht' := TorusTransport.into_of_commutes hr Q.chart hle P hx comm hu' ex t ht
  refine ⟨x,hx,?_⟩
  have hmem := P.T.mul_mem (ex.symm ▸ hu : x*(s*t)*x⁻¹ ∈ P.T) (P.T.inv_mem ht')
  rwa [show x*(s*t)*x⁻¹*(x*t*x⁻¹)⁻¹ = x*s*x⁻¹ by group] at hmem

end Langlands.Stabilization.StandardModel.TorsionContainment
