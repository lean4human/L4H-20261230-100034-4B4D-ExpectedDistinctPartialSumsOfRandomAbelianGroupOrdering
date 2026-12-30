import Mathlib
import LevProof.Total
import LevProof.Asymp

open scoped BigOperators

namespace LevProof

def levPartial {G : Type} [AddCommGroup G] {n : ℕ} (x : Fin n → G) (t : ℕ) : G :=
  ∑ i : Fin n, if i.val < t then x i else 0

def levCount {G : Type} [AddCommGroup G] [DecidableEq G] {n : ℕ} (x : Fin n → G) : ℕ :=
  ((Finset.Icc 1 n).image (levPartial x)).card

noncomputable def levMean (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] : ℝ :=
  (∑ σ : Fin (Fintype.card G) ≃ G, (levCount (fun i => σ i) : ℝ)) /
    (Nat.factorial (Fintype.card G) : ℝ)

theorem levMean_eq (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    levMean G =
      (∑ σ : Fin (Fintype.card G) ≃ G,
        (((Finset.Icc 1 (Fintype.card G)).image (psum σ)).card : ℝ)) /
        (Fintype.card (Fin (Fintype.card G) ≃ G) : ℝ) := by
  unfold levMean levCount
  have hcard : Fintype.card (Fin (Fintype.card G) ≃ G) = Nat.factorial (Fintype.card G) := by
    rw [Fintype.card_equiv (Fintype.equivFin G).symm, Fintype.card_fin]
  rw [hcard]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hfun : levPartial (fun i => σ i) = psum σ := by
    funext t
    unfold levPartial psum
    rw [Finset.sum_filter]
  rw [hfun]

theorem mean_trivial (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    |levMean G - (1 - Real.exp (-1)) * (Fintype.card G : ℝ)| ≤ (Fintype.card G : ℝ) := by
  rw [levMean_eq]
  have hne : Nonempty (Fin (Fintype.card G) ≃ G) := ⟨(Fintype.equivFin G).symm⟩
  have hMpos : (0 : ℝ) < (Fintype.card (Fin (Fintype.card G) ≃ G) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hsum0 : (0 : ℝ) ≤ ∑ σ : Fin (Fintype.card G) ≃ G,
      (((Finset.Icc 1 (Fintype.card G)).image (psum σ)).card : ℝ) :=
    Finset.sum_nonneg fun σ _ => Nat.cast_nonneg _
  have hsum1 : ∑ σ : Fin (Fintype.card G) ≃ G,
      (((Finset.Icc 1 (Fintype.card G)).image (psum σ)).card : ℝ) ≤
      (Fintype.card (Fin (Fintype.card G) ≃ G) : ℝ) * (Fintype.card G : ℝ) := by
    calc ∑ σ : Fin (Fintype.card G) ≃ G,
          (((Finset.Icc 1 (Fintype.card G)).image (psum σ)).card : ℝ)
        ≤ ∑ _σ : Fin (Fintype.card G) ≃ G, (Fintype.card G : ℝ) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          have hle : ((Finset.Icc 1 (Fintype.card G)).image (psum σ)).card ≤ Fintype.card G := by
            refine Finset.card_image_le.trans ?_
            rw [Nat.card_Icc]
            omega
          exact_mod_cast hle
      _ = (Fintype.card (Fin (Fintype.card G) ≃ G) : ℝ) * (Fintype.card G : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have ha0 : (0 : ℝ) ≤ (∑ σ : Fin (Fintype.card G) ≃ G,
      (((Finset.Icc 1 (Fintype.card G)).image (psum σ)).card : ℝ)) /
      (Fintype.card (Fin (Fintype.card G) ≃ G) : ℝ) := div_nonneg hsum0 hMpos.le
  have ha1 : (∑ σ : Fin (Fintype.card G) ≃ G,
      (((Finset.Icc 1 (Fintype.card G)).image (psum σ)).card : ℝ)) /
      (Fintype.card (Fin (Fintype.card G) ≃ G) : ℝ) ≤ (Fintype.card G : ℝ) := by
    rw [div_le_iff₀ hMpos]
    linarith
  have he0 := Real.exp_pos (-1)
  have he1 : Real.exp (-1) < 1 := by
    have h0 : Real.exp (-1) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
    rw [Real.exp_zero] at h0
    exact h0
  have hn0 : (0 : ℝ) ≤ (Fintype.card G : ℝ) := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ Real.exp (-1) * (Fintype.card G : ℝ) := mul_nonneg he0.le hn0
  have h2 : (0 : ℝ) ≤ (1 - Real.exp (-1)) * (Fintype.card G : ℝ) :=
    mul_nonneg (by linarith) hn0
  rw [abs_le]
  constructor <;> nlinarith

theorem big_bound (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hn : Real.exp 3000 ≤ (Fintype.card G : ℝ)) :
    |levMean G - (1 - Real.exp (-1)) * (Fintype.card G : ℝ)| ≤
      Real.exp (34 * Real.log (Fintype.card G : ℝ) /
        Real.log (Real.log (Fintype.card G : ℝ))) := by
  have hn1 : 1 ≤ Fintype.card G := Fintype.card_pos
  obtain ⟨h, R, h8, hbd⟩ := asymp_params (Fintype.card G) hn
  have key := mean_bound (G := G) (n := Fintype.card G) rfl hn1 h R h8 _ rfl
  rw [levMean_eq]
  exact key.trans hbd

theorem main :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
        |levMean G - (1 - Real.exp (-1)) * (Fintype.card G : ℝ)| ≤
          C * (Fintype.card G : ℝ) ^ ε) ∧
    (∃ (K : ℝ) (n₀ : ℕ), ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
        n₀ ≤ Fintype.card G →
        |levMean G - (1 - Real.exp (-1)) * (Fintype.card G : ℝ)| ≤
          Real.exp (K * Real.log (Fintype.card G : ℝ) /
            Real.log (Real.log (Fintype.card G : ℝ)))) := by
  constructor
  · intro ε hε
    obtain ⟨C0, hC0⟩ : ∃ C0 : ℝ, C0 = max (Real.exp 3000) (Real.exp (Real.exp (34 / ε))) :=
      ⟨_, rfl⟩
    have hC0a : Real.exp 3000 ≤ C0 := by rw [hC0]; exact le_max_left _ _
    have hC0b : Real.exp (Real.exp (34 / ε)) ≤ C0 := by rw [hC0]; exact le_max_right _ _
    have hC0pos : (0 : ℝ) < C0 := lt_of_lt_of_le (Real.exp_pos _) hC0a
    refine ⟨C0 + 1, ?_⟩
    intro G _ _ _
    have hn1 : 1 ≤ Fintype.card G := Fintype.card_pos
    have hn1r : (1 : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast hn1
    have hpow : (1 : ℝ) ≤ (Fintype.card G : ℝ) ^ ε := Real.one_le_rpow hn1r hε.le
    by_cases hbig : C0 ≤ (Fintype.card G : ℝ)
    · have hmain := big_bound G (hC0a.trans hbig)
      have hnpos : (0 : ℝ) < (Fintype.card G : ℝ) := by linarith
      have hLge : Real.exp (34 / ε) ≤ Real.log (Fintype.card G : ℝ) :=
        (Real.le_log_iff_exp_le hnpos).mpr (hC0b.trans hbig)
      have hLpos : 0 < Real.log (Fintype.card G : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hLge
      have hl : 34 / ε ≤ Real.log (Real.log (Fintype.card G : ℝ)) :=
        (Real.le_log_iff_exp_le hLpos).mpr hLge
      have hlpos : 0 < Real.log (Real.log (Fintype.card G : ℝ)) :=
        lt_of_lt_of_le (by positivity) hl
      have h34 : 34 ≤ Real.log (Real.log (Fintype.card G : ℝ)) * ε := (div_le_iff₀ hε).mp hl
      have hexp : 34 * Real.log (Fintype.card G : ℝ) /
          Real.log (Real.log (Fintype.card G : ℝ)) ≤ Real.log (Fintype.card G : ℝ) * ε := by
        rw [div_le_iff₀ hlpos]
        nlinarith [mul_le_mul_of_nonneg_left h34 hLpos.le]
      have hrp : (Fintype.card G : ℝ) ^ ε = Real.exp (Real.log (Fintype.card G : ℝ) * ε) :=
        Real.rpow_def_of_pos hnpos ε
      calc |levMean G - (1 - Real.exp (-1)) * (Fintype.card G : ℝ)|
          ≤ Real.exp (34 * Real.log (Fintype.card G : ℝ) /
              Real.log (Real.log (Fintype.card G : ℝ))) := hmain
        _ ≤ (Fintype.card G : ℝ) ^ ε := by rw [hrp]; exact Real.exp_le_exp.mpr hexp
        _ ≤ (C0 + 1) * (Fintype.card G : ℝ) ^ ε :=
            le_mul_of_one_le_left (by linarith) (by linarith)
    · have hlt : (Fintype.card G : ℝ) < C0 := lt_of_not_ge hbig
      calc |levMean G - (1 - Real.exp (-1)) * (Fintype.card G : ℝ)|
          ≤ (Fintype.card G : ℝ) := mean_trivial G
        _ ≤ (C0 + 1) * 1 := by linarith
        _ ≤ (C0 + 1) * (Fintype.card G : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_left hpow (by linarith)
  · refine ⟨34, ⌈Real.exp 3000⌉₊, ?_⟩
    intro G _ _ _ hn0
    have hge : Real.exp 3000 ≤ (Fintype.card G : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hn0)
    exact big_bound G hge

end LevProof
