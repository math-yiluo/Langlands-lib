import Langlands.Weil.CommutingSemisimplicityStatement

/-! # Complete reducibility for commuting images -/

namespace Langlands

universe u v w

open Module.End

namespace CommutingSemisimplicity

variable {K : Type u} [Field K] {V : Type w} [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- If the common eigenspaces span, every subspace has a complement invariant
under all the operators. The subspace itself need not be invariant. -/
private theorem invariant_complement {ι : Type*} (f : ι → Module.End K V)
    (hspan : (⨆ χ : ι → K, ⨅ i, (f i).eigenspace (χ i)) = ⊤) (P : Submodule K V) :
    ∃ Q : Submodule K V, (∀ i, Q ∈ (f i).invtSubmodule) ∧ IsCompl P Q := by
  let S := {Q : Submodule K V | Disjoint P Q ∧ ∀ i, Q ∈ (f i).invtSubmodule}
  obtain ⟨Q, ⟨hd, hQ⟩, hmax⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian K V) S
    ⟨⊥, disjoint_bot_right, fun i => invtSubmodule.bot_mem (f i)⟩
  refine ⟨Q, hQ, hd, codisjoint_iff.mpr (top_unique ?_)⟩
  rw [← hspan]
  refine iSup_le fun χ x hx => ?_
  by_contra h
  -- Adjoining the line through x preserves disjointness and invariance.
  let L := Submodule.span K {x}
  have hL (i : ι) : L ∈ (f i).invtSubmodule := by
    rw [mem_invtSubmodule, Submodule.span_singleton_le_iff_mem]
    rw [Submodule.mem_iInf] at hx
    exact Submodule.mem_span_singleton.mpr ⟨χ i, (mem_eigenspace_iff.mp (hx i)).symm⟩
  have hd' : Disjoint P (Q ⊔ L) := hd.disjoint_sup_right_of_disjoint_sup_left
    (Submodule.disjoint_span_singleton_of_notMem h)
  apply hmax (Q ⊔ L) ⟨hd', fun i => invtSubmodule.sup_mem (hQ i) (hL i)⟩
  exact left_lt_sup.mpr fun hle => h (Submodule.mem_sup_right
    (hle (Submodule.mem_span_singleton_self x)))

/-- The sum of the eigenspaces of a fixed operator is a subrepresentation.
Any nonzero invariant complement would contribute a further eigenvector. -/
private theorem eigenspaces_span [IsAlgClosed K] {G : Type v} [Group G]
    (ρ : Representation K G V) (hc : ∀ g h, Commute (ρ g) (ρ h))
    (hs : ρ.IsSemisimpleRepresentation) (g : G) :
    (⨆ μ : K, eigenspace (ρ g) μ) = ⊤ := by
  let E := ⨆ μ : K, eigenspace (ρ g) μ
  have hE (h : G) : E ≤ E.comap (ρ h) := by
    refine iSup_le fun μ x hx => ?_
    exact le_iSup (eigenspace (ρ g)) μ (mapsTo_genEigenspace_of_comm (hc g h) μ 1 hx)
  let W : Subrepresentation ρ := ⟨E, fun h _ hx => hE h hx⟩
  obtain ⟨C, hC⟩ := hs.exists_isCompl W
  have hEC : IsCompl E C.toSubmodule := FiniteIndexSemisimplicity.isCompl_toSubmodule hC
  have hbot : C.toSubmodule = ⊥ := by
    by_contra hne
    let : Nontrivial C.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr hne
    obtain ⟨μ, hμ⟩ := exists_eigenvalue (C.toRepresentation g)
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    have he : ρ g x.val = μ • x.val := congrArg Subtype.val hx.apply_eq_smul
    have hxE : x.val ∈ E := le_iSup (eigenspace (ρ g)) μ (mem_eigenspace_iff.mpr he)
    exact hx.2 (Subtype.ext (Submodule.disjoint_def.mp hEC.disjoint _ hxE x.property))
  rw [hbot] at hEC
  exact eq_top_of_isCompl_bot hEC

end CommutingSemisimplicity

open CommutingSemisimplicity in
/-- For a commuting image, complete reducibility is equivalent to semisimplicity
of each group operator. -/
theorem commutingSemisimplicity : CommutingSemisimplicityStatement.{u, v, w} := by
  intro K _ _ G _ V _ _ _ ρ hc
  constructor
  · intro hs g
    have hspan : (⨆ χ : Unit → K, ⨅ i, eigenspace (ρ g) (χ i)) = ⊤ := by
      apply top_unique
      rw [← eigenspaces_span ρ hc hs g]
      exact iSup_le fun μ => le_iSup_of_le (fun _ => μ) (le_iInf fun _ => le_rfl)
    refine isSemisimple_iff.mpr fun P _ => ?_
    obtain ⟨Q, hQ, hPQ⟩ := invariant_complement (fun _ : Unit => ρ g) hspan P
    exact ⟨Q, hQ (), hPQ⟩
  · intro hs
    refine ⟨fun P => ?_⟩
    obtain ⟨Q, hQ, hPQ⟩ := invariant_complement ρ (joint_eigenspaces_span ρ hc hs) P.toSubmodule
    exact ⟨⟨Q, fun g _ hx => hQ g hx⟩, FiniteIndexSemisimplicity.isCompl_of_isCompl_toSubmodule hPQ⟩

end Langlands
