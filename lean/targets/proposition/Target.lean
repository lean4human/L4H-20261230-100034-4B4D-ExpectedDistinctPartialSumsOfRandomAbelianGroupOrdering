import Mathlib

open scoped BigOperators

def levPartial {G : Type} [AddCommGroup G] {n : ℕ} (x : Fin n → G) (t : ℕ) : G :=
  ∑ i : Fin n, if i.val < t then x i else 0

def levCount {G : Type} [AddCommGroup G] [DecidableEq G] {n : ℕ} (x : Fin n → G) : ℕ :=
  ((Finset.Icc 1 n).image (levPartial x)).card

noncomputable def levMean (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] : ℝ :=
  (∑ σ : Fin (Fintype.card G) ≃ G, (levCount (fun i => σ i) : ℝ)) /
    (Nat.factorial (Fintype.card G) : ℝ)

def wishpool_target_prop : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ,
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
      |levMean G - (1 - Real.exp (-1)) * (Fintype.card G : ℝ)| ≤
        C * (Fintype.card G : ℝ) ^ ε) ∧
  (∃ (K : ℝ) (n₀ : ℕ),
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
      n₀ ≤ Fintype.card G →
      |levMean G - (1 - Real.exp (-1)) * (Fintype.card G : ℝ)| ≤
        Real.exp (K * Real.log (Fintype.card G : ℝ) /
          Real.log (Real.log (Fintype.card G : ℝ))))
