import Mathlib

def wishpool_target_prop : Prop :=
  let a (n : ℕ) : ℕ :=
    let tail :=
      (List.range (n - 2)).foldr
        (fun (i : ℕ) (t : ℚ) => ((i : ℚ) + 2) - ((i : ℚ) + 3) / t)
        ((n : ℚ) + 5)
    ((1 : ℚ) / tail).den
  ∀ r : ℕ,
    (∃ n : ℕ, 3 ≤ n ∧ a n = r ∧
      ∀ j : ℕ, 3 ≤ j → j < n → a j < r) ↔
    7 < r ∧ Nat.Prime r ∧ r % 6 = 1
