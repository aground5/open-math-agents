import OMAStatements.S_arxiv_2604_22375

-- Problem: Visibly Pushdown Languages in Groups
-- Upstream: formal-conjectures statements/arxiv-2604.22375.lean:0 (declaration OMA.S_arxiv_2604_22375.main)
-- Credit: @aground5 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Anisimov's theorem: the word problem is regular iff the group is finite.

namespace OMA.Anisimov

/-- The DFA reading a word letter by letter and multiplying in the group. -/
def mulDFA (G : Type) [Group G] (S : Set G) : DFA S G where
  step g s := g * s
  start := 1
  accept := {1}

lemma mulDFA_evalFrom (G : Type) [Group G] (S : Set G) (w : List S) (g : G) :
    (mulDFA G S).evalFrom g w = g * FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList w) := by
  induction w generalizing g with
  | nil => simp [DFA.evalFrom]
  | cons a w ih =>
    rw [DFA.evalFrom_cons, ih, FreeMonoid.ofList_cons, map_mul, FreeMonoid.lift_eval_of]
    simp [mulDFA, mul_assoc]

end OMA.Anisimov

open OMA.Anisimov in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_22375.main := by
  intro G _ S _ _ hsurj
  constructor
  · rintro ⟨σ, _, M, hM⟩
    let w : G → List S := fun g => (Classical.choose (hsurj g)).toList
    have hw : ∀ g, FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList (w g)) = g := fun g =>
      Classical.choose_spec (hsurj g)
    have key : ∀ x : List S,
        x ∈ M.accepts ↔ FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList x) = 1 := by
      intro x; rw [hM]; rfl
    refine Finite.of_injective (fun g => M.eval (w g)) ?_
    intro g h hgh
    have h1 : w h ++ w h⁻¹ ∈ M.accepts := by
      rw [key, FreeMonoid.ofList_append, map_mul, hw, hw, mul_inv_cancel]
    have h2 : w g ++ w h⁻¹ ∈ M.accepts := by
      rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append] at h1 ⊢
      have : M.evalFrom M.start (w g) = M.evalFrom M.start (w h) := hgh
      rw [this]; exact h1
    rw [key, FreeMonoid.ofList_append, map_mul, hw, hw, mul_inv_eq_one] at h2
    exact h2
  · intro hfin
    have : Fintype G := Fintype.ofFinite G
    refine ⟨G, inferInstance, mulDFA G S, ?_⟩
    ext x
    rw [DFA.mem_accepts, DFA.eval, mulDFA_evalFrom]
    simp [mulDFA]
    exact Iff.rfl
