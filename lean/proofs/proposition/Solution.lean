import Target

def b380cuts : List ℕ → List (List (List ℕ)) := fun alpha =>
  alpha.foldr (fun part tailCuts =>
    tailCuts.flatMap (fun cut =>
      match cut with
      | [] => [[[part]]]
      | block :: rest => [[part] :: block :: rest, (part :: block) :: rest]))
    ([[]] : List (List (List ℕ)))

def b380f1 : List ℕ → ℕ := fun block =>
  (block.foldl (fun (acc : ℕ × ℕ) part =>
    let next := acc.1 + part
    (next, acc.2 * next)) (0, 1)).2

def b380f2 : List ℕ → ℕ := fun block =>
  Nat.factorial block.length * block.prod

def b380entry : (List ℕ → ℕ) → List ℕ → List ℕ → ℚ :=
  fun factor alpha beta =>
    ((b380cuts alpha).map (fun cut =>
      if cut.map List.sum = beta then
        (1 : ℚ) / ((cut.map factor).prod : ℚ)
      else 0)).sum

def b380mc : (List ℕ → ℕ) → (List ℕ →₀ ℚ) → List ℕ → ℚ :=
  fun factor coefficients beta =>
    coefficients.sum (fun alpha value => value * b380entry factor alpha beta)

noncomputable def b380c : List ℕ →₀ ℚ :=
  Finsupp.single [2, 3] 9 + Finsupp.single [1, 4] (-2)

theorem b380_cuts23 : b380cuts [2, 3] = [[[2], [3]], [[2, 3]]] := by rfl

theorem b380_cuts14 : b380cuts [1, 4] = [[[1], [4]], [[1, 4]]] := by rfl

theorem b380_mc (factor : List ℕ → ℕ) (beta : List ℕ) :
    b380mc factor b380c beta =
      9 * b380entry factor [2, 3] beta + (-2) * b380entry factor [1, 4] beta := by
  unfold b380mc b380c
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring),
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

theorem b380_entry23 (factor : List ℕ → ℕ) (beta : List ℕ) :
    b380entry factor [2, 3] beta =
      (if [2, 3] = beta then (1 : ℚ) / ((factor [2] * factor [3] : ℕ) : ℚ) else 0) +
        (if [5] = beta then (1 : ℚ) / ((factor [2, 3] : ℕ) : ℚ) else 0) := by
  rw [b380entry, b380_cuts23]
  simp

theorem b380_entry14 (factor : List ℕ → ℕ) (beta : List ℕ) :
    b380entry factor [1, 4] beta =
      (if [1, 4] = beta then (1 : ℚ) / ((factor [1] * factor [4] : ℕ) : ℚ) else 0) +
        (if [5] = beta then (1 : ℚ) / ((factor [1, 4] : ℕ) : ℚ) else 0) := by
  rw [b380entry, b380_cuts14]
  simp

theorem b380_f1 : b380f1 [2] = 2 ∧ b380f1 [3] = 3 ∧ b380f1 [2, 3] = 10 ∧
    b380f1 [1] = 1 ∧ b380f1 [4] = 4 ∧ b380f1 [1, 4] = 5 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem b380_f2 : b380f2 [2] = 2 ∧ b380f2 [3] = 3 ∧ b380f2 [2, 3] = 12 ∧
    b380f2 [1] = 1 ∧ b380f2 [4] = 4 ∧ b380f2 [1, 4] = 8 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem b380_equal (beta : List ℕ) : b380mc b380f1 b380c beta = b380mc b380f2 b380c beta := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := b380_f1
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := b380_f2
  rw [b380_mc, b380_mc, b380_entry23, b380_entry23, b380_entry14, b380_entry14,
    a1, a2, a3, a4, a5, a6, c1, c2, c3, c4, c5, c6]
  by_cases e1 : beta = [2, 3]
  · subst e1; norm_num
  by_cases e2 : beta = [5]
  · subst e2; norm_num
  by_cases e3 : beta = [1, 4]
  · subst e3; norm_num
  have n1 : ¬ ([2, 3] = beta) := fun h => e1 h.symm
  have n2 : ¬ ([5] = beta) := fun h => e2 h.symm
  have n3 : ¬ ([1, 4] = beta) := fun h => e3 h.symm
  simp [n1, n2, n3]

theorem b380_support : ∀ alpha ∈ b380c.support, ∀ part ∈ alpha, 0 < part := by
  intro alpha ha
  have hs := Finsupp.support_add ha
  rw [Finset.mem_union] at hs
  rcases hs with hs | hs
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hs)]
    decide
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hs)]
    decide

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have h' : ∀ coefficients : List ℕ →₀ ℚ,
      (∀ alpha ∈ coefficients.support, ∀ part ∈ alpha, 0 < part) →
      (∀ beta : List ℕ,
        b380mc b380f1 coefficients beta = b380mc b380f2 coefficients beta) →
      ∀ beta gamma : List ℕ, List.Perm beta gamma →
        b380mc b380f1 coefficients beta = b380mc b380f1 coefficients gamma := h
  have key := h' b380c b380_support b380_equal [3, 2] [2, 3] (List.Perm.swap 2 3 [])
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := b380_f1
  rw [b380_mc, b380_mc, b380_entry23, b380_entry23, b380_entry14, b380_entry14,
    a1, a2, a3, a4, a5, a6] at key
  norm_num at key
