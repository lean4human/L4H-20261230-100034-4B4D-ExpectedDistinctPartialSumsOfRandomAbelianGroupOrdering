import Mathlib
import LevProof.Moment

open scoped BigOperators

namespace LevProof

variable {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G] {n : ℕ}

def ycount (g : G) (σ : Fin n ≃ G) : ℕ :=
  ((Finset.Ico 1 n).filter (fun t => psum σ t = g)).card

theorem A_eq (g : G) (r : ℕ) :
    ∑ σ : Fin n ≃ G, ((ycount g σ).choose r : ℝ) =
      ∑ T ∈ Finset.powersetCard r (Finset.Ico 1 n), (hit n g T : ℝ) := by
  have key := choose_sum_eq (n := n) g r
  unfold ycount
  exact_mod_cast key

theorem exp_neg_one_series (R : ℕ) :
    |∑ r ∈ Finset.range (R + 1), (-1 : ℝ) ^ r / (r.factorial : ℝ) - Real.exp (-1)| ≤
      2 / ((R + 1).factorial : ℝ) := by
  have h := Real.exp_bound (x := -1) (by norm_num) (Nat.succ_pos R)
  rw [abs_sub_comm]
  refine h.trans ?_
  rw [abs_neg, abs_one, one_pow, one_mul]
  have hf : (0 : ℝ) < ((R + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
  push_cast
  rw [div_le_div_iff₀ (by positivity) hf]
  nlinarith [mul_nonneg hf.le hR0]

theorem zero_sum_bonferroni (g : G) (R : ℕ) :
    |∑ σ : Fin n ≃ G, (if ycount g σ = 0 then (1 : ℝ) else 0) -
        ∑ r ∈ Finset.range (R + 1), (-1 : ℝ) ^ r * ∑ σ : Fin n ≃ G, ((ycount g σ).choose r : ℝ)| ≤
      ∑ σ : Fin n ≃ G, ((ycount g σ).choose (R + 1) : ℝ) := by
  have hrew : ∑ σ : Fin n ≃ G, (if ycount g σ = 0 then (1 : ℝ) else 0) -
      ∑ r ∈ Finset.range (R + 1), (-1 : ℝ) ^ r * ∑ σ : Fin n ≃ G, ((ycount g σ).choose r : ℝ) =
      ∑ σ : Fin n ≃ G, ((if ycount g σ = 0 then (1 : ℝ) else 0) -
        ∑ r ∈ Finset.range (R + 1), (-1 : ℝ) ^ r * ((ycount g σ).choose r : ℝ)) := by
    rw [Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
  rw [hrew]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => bonferroni _ R)

theorem zero_prob_bound (hG : Fintype.card G = n) (hn1 : 1 ≤ n) (g : G) (h R : ℕ)
    (hn : 8 * h ≤ n) (M D : ℝ) (hM : M = (Fintype.card (Fin n ≃ G) : ℝ))
    (hD : D = (n : ℝ) ^ (R + 1) * (3 / 4 : ℝ) ^ h +
      ((h : ℝ) + 1) * (((R : ℝ) + 1) * ((R : ℝ) + 3) * 3 ^ (R + 1)) / n) :
    |∑ σ : Fin n ≃ G, (if ycount g σ = 0 then (1 : ℝ) else 0) - M * Real.exp (-1)| ≤
      M * (((R : ℝ) + 2) * D + 3 / ((R + 1).factorial : ℝ)) := by
  have hM0 : (0 : ℝ) ≤ M := by rw [hM]; exact Nat.cast_nonneg _
  have hA : ∀ r : ℕ, r ≤ R + 1 →
      |∑ σ : Fin n ≃ G, ((ycount g σ).choose r : ℝ) - M / (r.factorial : ℝ)| ≤ M * D := by
    intro r hr
    rw [A_eq, hM, hD]
    exact A_bound hG hn1 g h R r hr hn
  have hB := zero_sum_bonferroni (n := n) g R
  have hE := exp_neg_one_series R
  have hlast : ∑ σ : Fin n ≃ G, ((ycount g σ).choose (R + 1) : ℝ) ≤
      M / ((R + 1).factorial : ℝ) + M * D := by
    have h1 := abs_le.mp (hA (R + 1) le_rfl)
    linarith [h1.2]
  have hsecond : |∑ r ∈ Finset.range (R + 1),
        (-1 : ℝ) ^ r * ∑ σ : Fin n ≃ G, ((ycount g σ).choose r : ℝ) -
      ∑ r ∈ Finset.range (R + 1), (-1 : ℝ) ^ r * (M / (r.factorial : ℝ))| ≤
      ((R : ℝ) + 1) * (M * D) := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ r ∈ Finset.range (R + 1),
          ((-1 : ℝ) ^ r * ∑ σ : Fin n ≃ G, ((ycount g σ).choose r : ℝ) -
            (-1 : ℝ) ^ r * (M / (r.factorial : ℝ)))|
        ≤ ∑ r ∈ Finset.range (R + 1),
          |(-1 : ℝ) ^ r * ∑ σ : Fin n ≃ G, ((ycount g σ).choose r : ℝ) -
            (-1 : ℝ) ^ r * (M / (r.factorial : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.range (R + 1), M * D := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact hA r (Nat.le_of_lt (Finset.mem_range.mp hr))
      _ = ((R : ℝ) + 1) * (M * D) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  have hthird : |∑ r ∈ Finset.range (R + 1), (-1 : ℝ) ^ r * (M / (r.factorial : ℝ)) -
      M * Real.exp (-1)| ≤ M * (2 / ((R + 1).factorial : ℝ)) := by
    have heq : ∑ r ∈ Finset.range (R + 1), (-1 : ℝ) ^ r * (M / (r.factorial : ℝ)) -
        M * Real.exp (-1) =
        M * (∑ r ∈ Finset.range (R + 1), (-1 : ℝ) ^ r / (r.factorial : ℝ) - Real.exp (-1)) := by
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [heq, abs_mul, abs_of_nonneg hM0]
    exact mul_le_mul_of_nonneg_left hE hM0
  have t1 := abs_sub_le (∑ σ : Fin n ≃ G, (if ycount g σ = 0 then (1 : ℝ) else 0))
    (∑ r ∈ Finset.range (R + 1), (-1 : ℝ) ^ r * ∑ σ : Fin n ≃ G, ((ycount g σ).choose r : ℝ))
    (M * Real.exp (-1))
  have t2 := abs_sub_le
    (∑ r ∈ Finset.range (R + 1), (-1 : ℝ) ^ r * ∑ σ : Fin n ≃ G, ((ycount g σ).choose r : ℝ))
    (∑ r ∈ Finset.range (R + 1), (-1 : ℝ) ^ r * (M / (r.factorial : ℝ)))
    (M * Real.exp (-1))
  have hfin : M / ((R + 1).factorial : ℝ) + M * D + ((R : ℝ) + 1) * (M * D) +
      M * (2 / ((R + 1).factorial : ℝ)) =
      M * (((R : ℝ) + 2) * D + 3 / ((R + 1).factorial : ℝ)) := by ring
  rw [← hfin]
  linarith

theorem image_card_eq (σ : Fin n ≃ G) :
    (((Finset.Ico 1 n).image (psum σ)).card : ℝ) =
      ∑ g : G, (1 - (if ycount g σ = 0 then (1 : ℝ) else 0)) := by
  have h1 : (((Finset.Ico 1 n).image (psum σ)).card : ℝ) =
      ∑ g : G, if g ∈ (Finset.Ico 1 n).image (psum σ) then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [h1]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hiff : g ∈ (Finset.Ico 1 n).image (psum σ) ↔ ¬ (ycount g σ = 0) := by
    unfold ycount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩ hall
      exact hall ht rfl
    · intro hne
      by_contra hno
      apply hne
      intro t ht heq
      exact hno ⟨t, ht, heq⟩
  by_cases hy : ycount g σ = 0
  · rw [if_neg (fun hm => (hiff.mp hm) hy), if_pos hy, sub_self]
  · rw [if_pos (hiff.mpr hy), if_neg hy, sub_zero]

theorem image_sum_eq (hG : Fintype.card G = n) :
    ∑ σ : Fin n ≃ G, (((Finset.Ico 1 n).image (psum σ)).card : ℝ) =
      (n : ℝ) * (Fintype.card (Fin n ≃ G) : ℝ) -
        ∑ g : G, ∑ σ : Fin n ≃ G, (if ycount g σ = 0 then (1 : ℝ) else 0) := by
  calc ∑ σ : Fin n ≃ G, (((Finset.Ico 1 n).image (psum σ)).card : ℝ)
      = ∑ σ : Fin n ≃ G, ∑ g : G, (1 - (if ycount g σ = 0 then (1 : ℝ) else 0)) :=
        Finset.sum_congr rfl fun σ _ => image_card_eq σ
    _ = ∑ g : G, ∑ σ : Fin n ≃ G, (1 - (if ycount g σ = 0 then (1 : ℝ) else 0)) :=
        Finset.sum_comm
    _ = ∑ g : G, ((Fintype.card (Fin n ≃ G) : ℝ) -
          ∑ σ : Fin n ≃ G, (if ycount g σ = 0 then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    _ = (n : ℝ) * (Fintype.card (Fin n ≃ G) : ℝ) -
        ∑ g : G, ∑ σ : Fin n ≃ G, (if ycount g σ = 0 then (1 : ℝ) else 0) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hG, nsmul_eq_mul]

theorem total_bound (hG : Fintype.card G = n) (hn1 : 1 ≤ n) (h R : ℕ)
    (hn : 8 * h ≤ n) (M D : ℝ) (hM : M = (Fintype.card (Fin n ≃ G) : ℝ))
    (hD : D = (n : ℝ) ^ (R + 1) * (3 / 4 : ℝ) ^ h +
      ((h : ℝ) + 1) * (((R : ℝ) + 1) * ((R : ℝ) + 3) * 3 ^ (R + 1)) / n) :
    |∑ σ : Fin n ≃ G, (((Finset.Ico 1 n).image (psum σ)).card : ℝ) -
        (1 - Real.exp (-1)) * n * M| ≤
      (n : ℝ) * (M * (((R : ℝ) + 2) * D + 3 / ((R + 1).factorial : ℝ))) := by
  rw [image_sum_eq hG, ← hM]
  have heq : (n : ℝ) * M - ∑ g : G, ∑ σ : Fin n ≃ G, (if ycount g σ = 0 then (1 : ℝ) else 0) -
      (1 - Real.exp (-1)) * n * M =
      -∑ g : G, (∑ σ : Fin n ≃ G, (if ycount g σ = 0 then (1 : ℝ) else 0) -
        M * Real.exp (-1)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hG, nsmul_eq_mul]
    ring
  rw [heq, abs_neg]
  calc |∑ g : G, (∑ σ : Fin n ≃ G, (if ycount g σ = 0 then (1 : ℝ) else 0) -
          M * Real.exp (-1))|
      ≤ ∑ g : G, |∑ σ : Fin n ≃ G, (if ycount g σ = 0 then (1 : ℝ) else 0) -
          M * Real.exp (-1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _g : G, M * (((R : ℝ) + 2) * D + 3 / ((R + 1).factorial : ℝ)) :=
        Finset.sum_le_sum fun g _ => zero_prob_bound hG hn1 g h R hn M D hM hD
    _ = (n : ℝ) * (M * (((R : ℝ) + 2) * D + 3 / ((R + 1).factorial : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, hG, nsmul_eq_mul]

theorem mean_bound (hG : Fintype.card G = n) (hn1 : 1 ≤ n) (h R : ℕ)
    (hn : 8 * h ≤ n) (D : ℝ)
    (hD : D = (n : ℝ) ^ (R + 1) * (3 / 4 : ℝ) ^ h +
      ((h : ℝ) + 1) * (((R : ℝ) + 1) * ((R : ℝ) + 3) * 3 ^ (R + 1)) / n) :
    |(∑ σ : Fin n ≃ G, (((Finset.Icc 1 n).image (psum σ)).card : ℝ)) /
        (Fintype.card (Fin n ≃ G) : ℝ) - (1 - Real.exp (-1)) * n| ≤
      1 + (n : ℝ) * (((R : ℝ) + 2) * D + 3 / ((R + 1).factorial : ℝ)) := by
  haveI : Nonempty (Fin n ≃ G) := ⟨(Fintype.equivFinOfCardEq hG).symm⟩
  have hMpos : (0 : ℝ) < (Fintype.card (Fin n ≃ G) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hper : ∀ σ : Fin n ≃ G,
      (0 : ℝ) ≤ (((Finset.Icc 1 n).image (psum σ)).card : ℝ) -
        (((Finset.Ico 1 n).image (psum σ)).card : ℝ) ∧
      (((Finset.Icc 1 n).image (psum σ)).card : ℝ) -
        (((Finset.Ico 1 n).image (psum σ)).card : ℝ) ≤ 1 := by
    intro σ
    have h1 : ((Finset.Ico 1 n).image (psum σ)).card ≤ ((Finset.Icc 1 n).image (psum σ)).card :=
      Finset.card_le_card (Finset.image_subset_image Finset.Ico_subset_Icc_self)
    have h2 : ((Finset.Icc 1 n).image (psum σ)).card ≤
        ((Finset.Ico 1 n).image (psum σ)).card + 1 := by
      have hsub : (Finset.Icc 1 n).image (psum σ) ⊆
          insert (psum σ n) ((Finset.Ico 1 n).image (psum σ)) := by
        intro x hx
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
        have ht' := Finset.mem_Icc.mp ht
        by_cases htn : t = n
        · rw [htn]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
            (Finset.mem_Ico.mpr ⟨ht'.1, by omega⟩))
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have h1' : (((Finset.Ico 1 n).image (psum σ)).card : ℝ) ≤
        (((Finset.Icc 1 n).image (psum σ)).card : ℝ) := by exact_mod_cast h1
    have h2' : (((Finset.Icc 1 n).image (psum σ)).card : ℝ) ≤
        (((Finset.Ico 1 n).image (psum σ)).card : ℝ) + 1 := by exact_mod_cast h2
    constructor <;> linarith
  have hdiff : |∑ σ : Fin n ≃ G, (((Finset.Icc 1 n).image (psum σ)).card : ℝ) -
      ∑ σ : Fin n ≃ G, (((Finset.Ico 1 n).image (psum σ)).card : ℝ)| ≤
      (Fintype.card (Fin n ≃ G) : ℝ) := by
    rw [← Finset.sum_sub_distrib, abs_le]
    constructor
    · have : (0 : ℝ) ≤ ∑ σ : Fin n ≃ G, ((((Finset.Icc 1 n).image (psum σ)).card : ℝ) -
          (((Finset.Ico 1 n).image (psum σ)).card : ℝ)) :=
        Finset.sum_nonneg fun σ _ => (hper σ).1
      linarith
    · calc ∑ σ : Fin n ≃ G, ((((Finset.Icc 1 n).image (psum σ)).card : ℝ) -
            (((Finset.Ico 1 n).image (psum σ)).card : ℝ))
          ≤ ∑ _σ : Fin n ≃ G, (1 : ℝ) := Finset.sum_le_sum fun σ _ => (hper σ).2
        _ = (Fintype.card (Fin n ≃ G) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have htot := total_bound hG hn1 h R hn (Fintype.card (Fin n ≃ G) : ℝ) D rfl hD
  have htri := abs_sub_le (∑ σ : Fin n ≃ G, (((Finset.Icc 1 n).image (psum σ)).card : ℝ))
    (∑ σ : Fin n ≃ G, (((Finset.Ico 1 n).image (psum σ)).card : ℝ))
    ((1 - Real.exp (-1)) * n * (Fintype.card (Fin n ≃ G) : ℝ))
  have hdiv : (∑ σ : Fin n ≃ G, (((Finset.Icc 1 n).image (psum σ)).card : ℝ)) /
      (Fintype.card (Fin n ≃ G) : ℝ) - (1 - Real.exp (-1)) * n =
      (∑ σ : Fin n ≃ G, (((Finset.Icc 1 n).image (psum σ)).card : ℝ) -
        (1 - Real.exp (-1)) * n * (Fintype.card (Fin n ≃ G) : ℝ)) /
        (Fintype.card (Fin n ≃ G) : ℝ) := by
    field_simp
  rw [hdiv, abs_div, abs_of_pos hMpos, div_le_iff₀ hMpos]
  have hring : (1 + (n : ℝ) * (((R : ℝ) + 2) * D + 3 / ((R + 1).factorial : ℝ))) *
      (Fintype.card (Fin n ≃ G) : ℝ) =
      (Fintype.card (Fin n ≃ G) : ℝ) + (n : ℝ) * ((Fintype.card (Fin n ≃ G) : ℝ) *
        (((R : ℝ) + 2) * D + 3 / ((R + 1).factorial : ℝ))) := by ring
  rw [hring]
  linarith

end LevProof
