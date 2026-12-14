import Mathlib

def wishpool_target_prop : Prop :=
  let cuts : List ℕ → List (List (List ℕ)) := fun alpha =>
    alpha.foldr (fun part tailCuts =>
      tailCuts.flatMap (fun cut =>
        match cut with
        | [] => [[[part]]]
        | block :: rest => [[part] :: block :: rest, (part :: block) :: rest]))
      ([[]] : List (List (List ℕ)))
  let typeOneFactor : List ℕ → ℕ := fun block =>
    (block.foldl (fun (acc : ℕ × ℕ) part =>
      let next := acc.1 + part
      (next, acc.2 * next)) (0, 1)).2
  let typeTwoFactor : List ℕ → ℕ := fun block =>
    Nat.factorial block.length * block.prod
  let basisEntry : (List ℕ → ℕ) → List ℕ → List ℕ → ℚ :=
    fun factor alpha beta =>
      ((cuts alpha).map (fun cut =>
        if cut.map List.sum = beta then
          (1 : ℚ) / ((cut.map factor).prod : ℚ)
        else 0)).sum
  let monomialCoefficient : (List ℕ → ℕ) → (List ℕ →₀ ℚ) → List ℕ → ℚ :=
    fun factor coefficients beta =>
      coefficients.sum (fun alpha value => value * basisEntry factor alpha beta)
  ∀ coefficients : List ℕ →₀ ℚ,
    (∀ alpha ∈ coefficients.support, ∀ part ∈ alpha, 0 < part) →
    (∀ beta : List ℕ,
      monomialCoefficient typeOneFactor coefficients beta =
        monomialCoefficient typeTwoFactor coefficients beta) →
    ∀ beta gamma : List ℕ, List.Perm beta gamma →
      monomialCoefficient typeOneFactor coefficients beta =
        monomialCoefficient typeOneFactor coefficients gamma
