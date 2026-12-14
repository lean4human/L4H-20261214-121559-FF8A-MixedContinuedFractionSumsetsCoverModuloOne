import Mathlib
import MixedCF.Intervals

open Set Filter
open scoped Topology

namespace MixedCF

/-- Evaluate a finite regular continued fraction with integer part zero. -/
private noncomputable def regularCF (digits : List ℕ) : ℝ :=
  digits.foldr (fun digit tail => ((digit : ℝ) + tail)⁻¹) 0

/-- Infinite regular continued fractions are limits of their finite prefixes. -/
private def infiniteRegularCF (allowed : ℕ → Prop) : Set ℝ :=
  {x | ∃ digits : ℕ → ℕ, (∀ i, allowed (digits i)) ∧
    Tendsto (fun n => regularCF ((List.range n).map digits)) atTop (𝓝 x)}

private def upperBoundedCF (bound : ℕ) : Set ℝ :=
  infiniteRegularCF (fun digit => 1 ≤ digit ∧ digit ≤ bound)

/-- The finite branch includes zero through the empty list. -/
private def lowerBoundedCF (bound : ℕ) : Set ℝ :=
  infiniteRegularCF (fun digit => 1 ≤ digit ∧ bound ≤ digit) ∪
    {y | ∃ digits : List ℕ, (∀ digit ∈ digits, 1 ≤ digit ∧ bound ≤ digit) ∧
      y = regularCF digits}


/-- Integral denominator coefficients and determinant control the sizes of prefix intervals. -/
private structure CMob where
  a : ℝ
  b : ℝ
  q : ℕ
  r : ℕ
  flip : Bool
  qpos : 0 < q
  rle : r ≤ q
  det : b * q - a * r = if flip then -1 else 1

private def CMob.one : CMob :=
  ⟨0, 1, 1, 0, false, by decide, by decide, by norm_num⟩

private noncomputable def CMob.at (P : CMob) (x : ℝ) : ℝ :=
  (P.a + P.b * x) / ((P.q : ℝ) + P.r * x)

private theorem CMob.den_pos (P : CMob) {x : ℝ} (hx : 0 ≤ x) :
    0 < (P.q : ℝ) + P.r * x := by
  have hq : 0 < (P.q : ℝ) := by exact_mod_cast P.qpos
  positivity

private noncomputable def CMob.push (P : CMob) (d : ℕ) (hd : 1 ≤ d) : CMob where
  a := P.a * d + P.b
  b := P.a
  q := P.q * d + P.r
  r := P.q
  flip := !P.flip
  qpos := by
    have h := Nat.mul_pos P.qpos (by omega : 0 < d)
    omega
  rle := (Nat.le_mul_of_pos_right _ (by omega : 0 < d)).trans (Nat.le_add_right ..)
  det := by
    have he : (P.q : ℝ) * d + P.r = (↑(P.q * d + P.r) : ℝ) := by push_cast; rfl
    rw [← he]
    calc
      P.a * ((P.q : ℝ) * d + P.r) - (P.a * d + P.b) * P.q =
          -(P.b * P.q - P.a * P.r) := by ring
      _ = _ := by
        rw [P.det]
        cases P.flip <;> norm_num

private noncomputable def cfInv (d : ℕ) (x : ℝ) : ℝ :=
  ((d : ℝ) + x)⁻¹

private theorem cfInv_pos {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    0 < cfInv d x := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  unfold cfInv
  positivity

private theorem CMob.push_at (P : CMob) (d : ℕ) (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    (P.push d hd).at x = P.at (cfInv d x) := by
  have h₁ := (P.push d hd).den_pos hx
  have h₂ := P.den_pos (cfInv_pos hd hx).le
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h₃ : 0 < (d : ℝ) + x := by positivity
  simp only [CMob.at, CMob.push, Nat.cast_add, Nat.cast_mul] at h₁ ⊢
  unfold cfInv at h₂ ⊢
  field_simp [h₁.ne', h₂.ne', h₃.ne']
  ring

private theorem CMob.diff (P : CMob) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    P.at v - P.at u = (P.b * P.q - P.a * P.r) * (v - u) /
      (((P.q : ℝ) + P.r * u) * ((P.q : ℝ) + P.r * v)) := by
  unfold CMob.at
  rw [div_sub_div _ _ (P.den_pos hv).ne' (P.den_pos hu).ne']
  rw [mul_comm ((P.q : ℝ) + P.r * v) ((P.q : ℝ) + P.r * u)]
  congr 1
  ring

private noncomputable def CMob.left (P : CMob) (u v : ℝ) : ℝ :=
  if P.flip then P.at v else P.at u

private noncomputable def CMob.right (P : CMob) (u v : ℝ) : ℝ :=
  if P.flip then P.at u else P.at v

private noncomputable def CMob.length (P : CMob) (u v : ℝ) : ℝ :=
  (v - u) / (((P.q : ℝ) + P.r * u) * ((P.q : ℝ) + P.r * v))

private theorem CMob.width (P : CMob) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    P.right u v - P.left u v = P.length u v := by
  have h := P.diff hu hv
  rw [P.det] at h
  cases hf : P.flip <;> simp [CMob.right, CMob.left, CMob.length, hf] at h ⊢
  · exact h
  · rw [← neg_sub, h, ← neg_div, neg_sub]

private theorem CMob.width_nonneg (P : CMob) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    P.left u v ≤ P.right u v := by
  apply sub_nonneg.mp
  rw [P.width hu (hu.trans huv)]
  exact div_nonneg (sub_nonneg.mpr huv)
    (mul_pos (P.den_pos hu) (P.den_pos (hu.trans huv))).le

private theorem CMob.abs_diff (P : CMob) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |P.at v - P.at u| = |v - u| /
      (((P.q : ℝ) + P.r * u) * ((P.q : ℝ) + P.r * v)) := by
  rw [P.diff hu hv, P.det, abs_div, abs_mul,
    abs_of_pos (mul_pos (P.den_pos hu) (P.den_pos hv))]
  cases P.flip <;> norm_num

private theorem CMob.abs_diff_le (P : CMob) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |P.at v - P.at u| ≤ |v - u| / (P.q : ℝ)^2 := by
  rw [P.abs_diff hu hv]
  have hq' : (0 : ℝ) < P.q := by exact_mod_cast P.qpos
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
  have hq := hq'.le
  have hr : (0 : ℝ) ≤ P.r := by positivity
  rw [pow_two]
  exact mul_le_mul (le_add_of_nonneg_right (mul_nonneg hr hu))
    (le_add_of_nonneg_right (mul_nonneg hr hv)) hq (P.den_pos hu).le

private theorem cfInv_order {d e : ℕ} {x y : ℝ} (hd : 1 ≤ d) (hx : 0 ≤ x)
    (hle : (d : ℝ) + x ≤ (e : ℝ) + y) : cfInv e y ≤ cfInv d x := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  exact inv_anti₀ (by positivity) hle

private theorem cfInv_order_strict {d e : ℕ} {x y : ℝ} (hd : 1 ≤ d) (hx : 0 ≤ x)
    (hlt : (d : ℝ) + x < (e : ℝ) + y) : cfInv e y < cfInv d x := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  exact (inv_lt_inv₀ (by linarith : 0 < (e : ℝ) + y) (by positivity : 0 < (d : ℝ) + x)).2 hlt

private theorem CMob.push_bounds (P : CMob) (d : ℕ) (hd : 1 ≤ d) {L U : ℝ}
    (hL : 0 ≤ L) (hLU : L ≤ U) :
    (P.push d hd).left L U = P.left (cfInv d U) (cfInv d L) ∧
    (P.push d hd).right L U = P.right (cfInv d U) (cfInv d L) := by
  have h₁ := P.push_at d hd hL
  have h₂ := P.push_at d hd (hL.trans hLU)
  cases hf : P.flip
  · simpa [CMob.left, CMob.right, CMob.push, hf] using And.intro h₂ h₁
  · simpa [CMob.left, CMob.right, CMob.push, hf] using And.intro h₁ h₂

private noncomputable def CMob.shift (P : CMob) (x : ℝ) : ℝ :=
  (P.q : ℝ) * x + P.r

private theorem CMob.shift_pos (P : CMob) {x : ℝ} (hx : 0 < x) :
    0 < P.shift x := by
  have hq : 0 < (P.q : ℝ) := by exact_mod_cast P.qpos
  unfold CMob.shift
  positivity

private theorem CMob.shift_mono (P : CMob) : Monotone P.shift :=
  fun _ _ h => add_le_add_left (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) _

private theorem CMob.inv_length (P : CMob) {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    P.length (cfInv e y) (cfInv d x) =
      ((e : ℝ) + y - (d : ℝ) - x) / (P.shift ((d : ℝ) + x) * P.shift ((e : ℝ) + y)) := by
  have hdn : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hen : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
  have hdx : 0 < (d : ℝ) + x := by positivity
  have hey : 0 < (e : ℝ) + y := by positivity
  have hds := P.shift_pos hdx
  have hes := P.shift_pos hey
  have h₁ := P.den_pos (cfInv_pos hd hx).le
  have h₂ := P.den_pos (cfInv_pos he hy).le
  unfold CMob.length cfInv CMob.shift at *
  field_simp [hdx.ne', hey.ne', hds.ne', hes.ne', h₁.ne', h₂.ne']
  ring

private theorem CMob.inv_left_length (P : CMob) {e : ℕ} (he : 1 ≤ e)
    {L : ℝ} (hL : 0 ≤ L) :
    P.length L (cfInv e L) =
      (1 - L * ((e : ℝ) + L)) / (((P.q : ℝ) + P.r * L) * P.shift ((e : ℝ) + L)) := by
  have hen : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
  have hel : 0 < (e : ℝ) + L := by positivity
  have hs := P.shift_pos hel
  have hd₁ := P.den_pos hL
  have hd₂ := P.den_pos (cfInv_pos he hL).le
  unfold CMob.length CMob.shift cfInv at *
  field_simp [hel.ne', hs.ne', hd₁.ne', hd₂.ne']

private noncomputable def CMob.cfGap (P : CMob) (d : ℕ) (L U : ℝ) : ℝ :=
  (1 + L - U) / (P.shift ((d : ℝ) + U) * P.shift ((d : ℝ) + 1 + L))

private theorem CMob.cfGap_eq (P : CMob) {d : ℕ} (hd : 1 ≤ d)
    {L U : ℝ} (hL : 0 ≤ L) (hU : 0 ≤ U) :
    P.cfGap d L U = P.length (cfInv (d+1) L) (cfInv d U) := by
  rw [P.inv_length hd (by omega) hU hL]
  push_cast
  unfold CMob.cfGap
  congr 1
  ring

private theorem CMob.cfGap_pos (P : CMob) {d : ℕ} (hd : 1 ≤ d)
    {L U : ℝ} (hL : 0 ≤ L) (hU : 0 ≤ U) (hΔ : 0 < 1 + L - U) :
    0 < P.cfGap d L U := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  exact div_pos hΔ (mul_pos (P.shift_pos (by positivity)) (P.shift_pos (by positivity)))

private theorem CMob.cfGap_skip (P : CMob) {d : ℕ} (hd : 1 ≤ d)
    {L U : ℝ} (hL : 0 ≤ L) (hU : 0 ≤ U) (hΔ : 0 < 1 + L - U) :
    P.cfGap (d+1) L U ≤ P.cfGap d L U := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  apply div_le_div_of_nonneg_left hΔ.le
  · exact mul_pos (P.shift_pos (by positivity)) (P.shift_pos (by positivity))
  · exact mul_le_mul
      (P.shift_mono (by push_cast; linarith))
      (P.shift_mono (by push_cast; linarith))
      (P.shift_pos (by positivity)).le (P.shift_pos (by positivity)).le

private theorem CMob.cfGap_push (P : CMob) {d e h : ℕ} (hd : 1 ≤ d)
    (hde : d ≤ e) (he : 1 ≤ e) (hh : 1 ≤ h)
    {L U : ℝ} (hL : 0 ≤ L) (hU : 0 ≤ U) (hΔ : 0 < 1 + L - U) :
    (P.push e he).cfGap h L U ≤ P.cfGap d L U := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hh' : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hde' : (d : ℝ) ≤ (e : ℝ) := by exact_mod_cast hde
  have hqe : (P.q : ℝ) ≤ ((P.push e he).q : ℝ) := by exact_mod_cast (P.push e he).rle
  have hshift (x : ℝ) (hx : 0 ≤ x) :
      P.shift ((d : ℝ) + x) ≤ (P.push e he).shift ((h : ℝ) + x) := by
    have hD : (P.q : ℝ) * d + P.r ≤ (P.push e he).q := by
      simp only [CMob.push, Nat.cast_add, Nat.cast_mul]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hde' (Nat.cast_nonneg _)) _
    have hE : ((P.push e he).q : ℝ) ≤ (P.push e he).q * (h : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg (α := ℝ) (P.push e he).q)
    have hX := mul_le_mul_of_nonneg_right hqe hx
    have hq := Nat.cast_nonneg (α := ℝ) P.q
    simp only [CMob.shift, CMob.push] at hD hE hX ⊢
    linarith
  apply div_le_div_of_nonneg_left hΔ.le
  · exact mul_pos (P.shift_pos (by positivity)) (P.shift_pos (by positivity))
  · have hl := hshift (1+L) (by positivity)
    simp only [← add_assoc] at hl
    exact mul_le_mul (hshift U hU) hl (P.shift_pos (by positivity)).le
      ((P.push e he).shift_pos (by positivity)).le

private theorem CMob.cfRight_bridge (P : CMob) {d : ℕ} (hd : 1 ≤ d)
    {L U ratio : ℝ} (hL : 0 ≤ L) (hLU : L ≤ U) (hΔ : 0 < 1+L-U)
    (hr : ratio ≤ (U-L)/(1+L-U)) :
    ratio * P.cfGap d L U ≤ P.length (cfInv d U) (cfInv d L) := by
  have hU := hL.trans hLU
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h₁ := P.shift_pos (by positivity : 0 < (d : ℝ) + U)
  have h₂ := P.shift_pos (by positivity : 0 < (d : ℝ) + L)
  have h₃ := P.shift_pos (by positivity : 0 < (d : ℝ) + 1 + L)
  have hc := (le_div_iff₀ hΔ).mp hr
  rw [P.inv_length hd hd hL hU]
  have hs : (↑d + U - ↑d - L : ℝ) = U-L := by ring
  rw [hs]
  unfold CMob.cfGap
  rw [← mul_div_assoc]
  calc
    _ ≤ (U-L) / (P.shift ((d : ℝ) + U) * P.shift ((d : ℝ) + 1 + L)) :=
      div_le_div_of_nonneg_right hc (mul_pos h₁ h₃).le
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (sub_nonneg.mpr hLU) (mul_pos h₂ h₁)
      rw [mul_comm (P.shift ((d : ℝ)+L))]
      exact mul_le_mul_of_nonneg_left (P.shift_mono (by linarith)) h₁.le

private theorem CMob.cfLeft_bridge (P : CMob) {d : ℕ} (hd : 1 ≤ d)
    {L U ratio : ℝ} (hL : 0 ≤ L) (hU : 0 ≤ U)
    (hr : ratio * (1+L-U) * ((P.q : ℝ) + P.r * L) ≤
      (1-L*((d : ℝ)+1+L)) * P.shift ((d : ℝ)+U)) :
    ratio * P.cfGap d L U ≤ P.length L (cfInv (d+1) L) := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h₁ := P.shift_pos (by positivity : 0 < (d : ℝ) + U)
  have h₂ := P.shift_pos (by positivity : 0 < (d : ℝ) + 1 + L)
  have h₃ := P.den_pos hL
  rw [P.inv_left_length (by omega) hL]
  push_cast
  unfold CMob.cfGap
  rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos h₁ h₂) (mul_pos h₃ h₂)]
  convert mul_le_mul_of_nonneg_right hr h₂.le using 1 <;> ring

private theorem CMob.mem_image {P : CMob} {L U x : ℝ} (hL : 0 ≤ L) (hLU : L ≤ U)
    (hx : x ∈ Icc (P.left L U) (P.right L U)) :
    ∃ y ∈ Icc L U, P.at y = x := by
  have hc : ContinuousOn P.at (Icc L U) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn.div
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      (fun y hy => (P.den_pos (hL.trans hy.1)).ne')
  have hOrd := P.width_nonneg hL hLU
  have hl : P.left L U ∈ P.at '' Icc L U := by
    unfold CMob.left
    split
    · exact ⟨U, right_mem_Icc.mpr hLU, rfl⟩
    · exact ⟨L, left_mem_Icc.mpr hLU, rfl⟩
  have hr : P.right L U ∈ P.at '' Icc L U := by
    unfold CMob.right
    split
    · exact ⟨L, left_mem_Icc.mpr hLU, rfl⟩
    · exact ⟨U, right_mem_Icc.mpr hLU, rfl⟩
  exact ((isPreconnected_Icc.image P.at hc).ordConnected.out hl hr) hx

private structure CSpec where
  low : ℝ
  high : ℝ
  h : ℕ
  cap : Option ℕ
  hpos : 1 ≤ h
  branching : ∀ N, cap = some N → h < N
  low_nonneg : 0 ≤ low
  low_le_high : low ≤ high
  high_le_one : high ≤ 1
  first : cfInv h low = high
  last : ∀ N, cap = some N → cfInv N high = low
  zero : cap = none → low = 0
  gap_pos : 0 < 1+low-high
  ratio : ℝ
  ratio_pos : 0 < ratio
  right_ratio : ratio ≤ (high-low)/(1+low-high)
  left_ratio : ∀ (P : CMob) (d : ℕ), h ≤ d → (∀ N, cap = some N → d < N) →
    ratio * (1+low-high) * ((P.q : ℝ) + P.r * low) ≤
      (1-low*((d : ℝ)+1+low)) * P.shift ((d : ℝ)+high)

private theorem CSpec.high_nonneg (B : CSpec) : 0 ≤ B.high :=
  B.low_nonneg.trans B.low_le_high

private def CSpec.allowed (B : CSpec) (digit : ℕ) : Prop :=
  B.h ≤ digit ∧ ∀ N, B.cap = some N → digit ≤ N

private structure CWord (A : ℕ → Prop) where
  P : CMob
  digits : List ℕ
  allowed : ∀ d ∈ digits, A d
  eval : ∀ x : ℝ, 0 ≤ x → P.at x = digits.foldr cfInv x
  length_le : digits.length + 1 ≤ P.q + P.r

private theorem CMob.one_at (x : ℝ) : CMob.one.at x = x := by
  simp [CMob.one, CMob.at]

private noncomputable def CWord.nil (A : ℕ → Prop) : CWord A :=
  ⟨CMob.one, [], by simp, fun _ _ => CMob.one_at _, by decide⟩

private noncomputable def CWord.push {A : ℕ → Prop} (w : CWord A) (d : ℕ)
    (hd : A d) (hp : 1 ≤ d) : CWord A where
  P := w.P.push d hp
  digits := w.digits ++ [d]
  allowed := by
    intro i hi
    rcases (List.mem_append.mp hi) with hh | hh
    · exact w.allowed _ hh
    · simpa only [List.mem_singleton.mp hh] using hd
  eval := by
    intro x hx
    rw [w.P.push_at d _ hx, w.eval _ (cfInv_pos hp hx).le, List.foldr_append]
    rfl
  length_le := by
    simp only [List.length_append, List.length_singleton, CMob.push]
    have hmul := Nat.mul_pos w.P.qpos hp
    have := w.length_le
    omega

/-- A prefix with its remaining interval of possible next digits. -/
private structure CState (B : CSpec) where
  word : CWord B.allowed
  d : ℕ
  min_digit : B.h ≤ d
  below_cap : ∀ N, B.cap = some N → d < N

private theorem CState.dpos {B : CSpec} (s : CState B) : 1 ≤ s.d :=
  B.hpos.trans s.min_digit

private noncomputable def CState.root (B : CSpec) : CState B :=
  ⟨CWord.nil B.allowed, B.h, le_rfl, B.branching⟩

private theorem CState.d_allowed {B : CSpec} (s : CState B) :
    B.allowed s.d :=
  ⟨s.min_digit, fun N h => (s.below_cap N h).le⟩

private theorem CState.succ_allowed {B : CSpec} (s : CState B) :
    B.allowed (s.d+1) :=
  ⟨s.min_digit.trans (Nat.le_succ _), s.below_cap⟩

private noncomputable def CState.recordDigit {B : CSpec} (s : CState B)
    (d : ℕ) (hd : B.allowed d) : CState B :=
  ⟨s.word.push d hd (B.hpos.trans hd.1), B.h, le_rfl, B.branching⟩

private noncomputable def CState.skip {B : CSpec} (s : CState B) : CState B :=
  if h : B.cap = some (s.d+1) then s.recordDigit (s.d+1) s.succ_allowed
  else ⟨s.word, s.d+1, s.min_digit.trans (Nat.le_succ _), fun N hn => by
    have h' := s.below_cap N hn
    by_contra! hc
    apply h
    rw [hn]
    congr
    omega⟩

private noncomputable def CState.take {B : CSpec} (s : CState B) : CState B :=
  s.recordDigit s.d s.d_allowed

private noncomputable def CState.next {B : CSpec} (s : CState B) (right : Bool) : CState B :=
  if right != s.word.P.flip then s.take else s.skip

private noncomputable def CState.left {B : CSpec} (s : CState B) : ℝ :=
  s.word.P.left B.low (cfInv s.d B.low)

private noncomputable def CState.right {B : CSpec} (s : CState B) : ℝ :=
  s.word.P.right B.low (cfInv s.d B.low)

private noncomputable def CState.cfGap {B : CSpec} (s : CState B) : ℝ :=
  s.word.P.cfGap s.d B.low B.high

private theorem CState.low_le_next {B : CSpec} (s : CState B) :
    B.low ≤ cfInv (s.d+1) B.low := by
  cases h : B.cap with
  | none => rw [B.zero h]; exact (cfInv_pos (by have := s.dpos; omega) le_rfl).le
  | some N =>
    have hn : Nat.cast (s.d+1) ≤ (N : ℝ) := by exact_mod_cast s.below_cap N h
    calc
      B.low = cfInv N B.high := (B.last N h).symm
      _ ≤ _ := cfInv_order (s.dpos.trans (Nat.le_succ _)) B.low_nonneg
        (by push_cast at hn ⊢; linarith [B.low_le_high])

private theorem CState.low_le_current {B : CSpec} (s : CState B) :
    B.low ≤ cfInv s.d B.low :=
  s.low_le_next.trans (cfInv_order s.dpos B.low_nonneg (by push_cast; linarith))

private theorem CState.upper_le_high {B : CSpec} (s : CState B) :
    cfInv s.d B.low ≤ B.high := by
  rw [← B.first]
  apply cfInv_order B.hpos B.low_nonneg
  exact add_le_add_left (by exact_mod_cast s.min_digit) _

private theorem CState.take_bounds {B : CSpec} (s : CState B) :
    s.take.left = s.word.P.left (cfInv s.d B.high) (cfInv s.d B.low) ∧
    s.take.right = s.word.P.right (cfInv s.d B.high) (cfInv s.d B.low) := by
  unfold CState.take CState.recordDigit CState.left CState.right CWord.push
  rw [B.first]
  exact s.word.P.push_bounds s.d s.dpos B.low_nonneg B.low_le_high

private theorem CState.skip_bounds {B : CSpec} (s : CState B) :
    s.skip.left = s.word.P.left B.low (cfInv (s.d+1) B.low) ∧
    s.skip.right = s.word.P.right B.low (cfInv (s.d+1) B.low) := by
  unfold CState.skip
  split
  · rename_i hc
    unfold CState.recordDigit CState.left CState.right CWord.push
    rw [B.first]
    have hb := s.word.P.push_bounds (s.d+1) (B.hpos.trans s.succ_allowed.1)
      B.low_nonneg B.low_le_high
    rw [B.last (s.d+1) hc] at hb
    exact hb
  · exact ⟨rfl, rfl⟩

private theorem CState.leftBoundary {B : CSpec} (s : CState B) :
    (s.next false).left = s.left := by
  cases h : s.word.P.flip
  · rw [show s.next false = s.skip by simp [CState.next,h], s.skip_bounds.1]
    simp [CState.left, CMob.left, h]
  · rw [show s.next false = s.take by simp [CState.next,h], s.take_bounds.1]
    simp [CState.left, CMob.left, h]

private theorem CState.rightBoundary {B : CSpec} (s : CState B) :
    (s.next true).right = s.right := by
  cases h : s.word.P.flip
  · rw [show s.next true = s.take by simp [CState.next,h], s.take_bounds.2]
    simp [CState.right, CMob.right, h]
  · rw [show s.next true = s.skip by simp [CState.next,h], s.skip_bounds.2]
    simp [CState.right, CMob.right, h]

private theorem CState.gap_eq {B : CSpec} (s : CState B) :
    (s.next true).left - (s.next false).right = s.cfGap := by
  have hp := (cfInv_pos (by have := s.dpos; omega : 1 ≤ s.d+1) B.low_nonneg).le
  have hq := (cfInv_pos s.dpos B.high_nonneg).le
  have hw := s.word.P.width hp hq
  rw [← s.word.P.cfGap_eq s.dpos B.low_nonneg B.high_nonneg] at hw
  have hl := s.skip_bounds.1
  have hr := s.skip_bounds.2
  have hL := s.take_bounds.1
  have hR := s.take_bounds.2
  cases h : s.word.P.flip <;>
    simpa [CState.next, h, hl, hr, hL, hR, CMob.left, CMob.right, CState.cfGap] using hw

private theorem CState.next_gap {B : CSpec} (s : CState B) (b : Bool) :
    (s.next b).cfGap ≤ s.cfGap := by
  have ht : s.take.cfGap ≤ s.cfGap :=
    s.word.P.cfGap_push s.dpos le_rfl s.dpos B.hpos B.low_nonneg B.high_nonneg B.gap_pos
  have hs : s.skip.cfGap ≤ s.cfGap := by
    unfold CState.skip
    split
    · exact s.word.P.cfGap_push s.dpos (Nat.le_succ _) (s.dpos.trans (Nat.le_succ _)) B.hpos
        B.low_nonneg B.high_nonneg B.gap_pos
    · exact s.word.P.cfGap_skip s.dpos B.low_nonneg B.high_nonneg B.gap_pos
  unfold CState.next
  split
  · exact ht
  · exact hs

private theorem CState.bridge {B : CSpec} (s : CState B) (b : Bool) :
    B.ratio * s.cfGap ≤ (s.next b).right - (s.next b).left := by
  have ht : B.ratio * s.cfGap ≤ s.take.right - s.take.left := by
    rw [s.take_bounds.1, s.take_bounds.2,
      s.word.P.width (cfInv_pos s.dpos B.high_nonneg).le (cfInv_pos s.dpos B.low_nonneg).le]
    exact s.word.P.cfRight_bridge s.dpos B.low_nonneg B.low_le_high B.gap_pos B.right_ratio
  have hs : B.ratio * s.cfGap ≤ s.skip.right - s.skip.left := by
    rw [s.skip_bounds.1, s.skip_bounds.2,
      s.word.P.width B.low_nonneg (cfInv_pos (s.dpos.trans (Nat.le_succ _)) B.low_nonneg).le]
    exact s.word.P.cfLeft_bridge s.dpos B.low_nonneg B.high_nonneg
      (B.left_ratio _ _ s.min_digit s.below_cap)
  unfold CState.next
  split
  · exact ht
  · exact hs

private noncomputable def CState.tree (B : CSpec) : GapTree (CState B) where
  lo := CState.left
  hi := CState.right
  next := CState.next
  gap := CState.cfGap
  ratio := B.ratio
  positiveRatio := B.ratio_pos
  ordered := fun s => s.word.P.width_nonneg B.low_nonneg s.low_le_current
  leftBoundary := CState.leftBoundary
  rightBoundary := CState.rightBoundary
  gap_eq := CState.gap_eq
  positiveGap := fun s => s.word.P.cfGap_pos s.dpos B.low_nonneg B.high_nonneg B.gap_pos
  nextGap := CState.next_gap
  bridge := CState.bridge

private theorem CState.root_bounds (B : CSpec) :
    (CState.root B).left = B.low ∧ (CState.root B).right = B.high := by
  simp [CState.root, CWord.nil, CState.left, CState.right, CMob.left, CMob.right,
    CMob.one, CMob.at, B.first]

private def CState.rank {B : CSpec} (s : CState B) : ℕ :=
  s.word.P.q + s.word.P.r + s.d

private theorem CState.rank_digit {B : CSpec} (s : CState B) (e : ℕ)
    (he : B.allowed e) (h : s.d ≤ e) : s.rank < (s.recordDigit e he).rank := by
  have hq := s.word.P.qpos
  have he' := Nat.le_mul_of_pos_left e hq
  have hh := B.hpos
  simp only [CState.rank, CState.recordDigit, CWord.push, CMob.push]
  omega

private theorem CState.rank_next {B : CSpec} (s : CState B) (b : Bool) :
    s.rank < (s.next b).rank := by
  unfold CState.next
  split
  · exact s.rank_digit _ _ le_rfl
  · unfold CState.skip
    split
    · exact s.rank_digit _ _ (Nat.le_succ _)
    · simp [CState.rank]

private theorem CState.rank_width {B : CSpec} (s : CState B) :
    (s.right - s.left) * ((s.rank : ℝ) + 1) ≤ 4 := by
  let p := (s.word.P.q : ℝ)
  let r := (s.word.P.r : ℝ)
  let d := (s.d : ℝ)
  have hp : 1 ≤ p := by dsimp [p]; exact_mod_cast (s.word.P.qpos : 1 ≤ s.word.P.q)
  have hr : r ≤ p := by dsimp [r,p]; exact_mod_cast s.word.P.rle
  have hd : 1 ≤ d := by dsimp [d]; exact_mod_cast s.dpos
  have hdpos : 0 < d := by linarith
  have hhd : cfInv s.d B.low ≤ 1/d := by
    unfold cfInv
    rw [one_div]
    apply inv_anti₀ hdpos
    change d ≤ d+B.low
    linarith [B.low_nonneg]
  have hp₂ : p ≤ p^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ p by linarith)]
  have h₁ : p ≤ p^2 * d := by
    have := mul_le_mul_of_nonneg_left hd (show 0 ≤ p^2 by positivity)
    linarith
  have h₂ : d ≤ p^2 * d := by nlinarith [mul_nonneg (show 0 ≤ p^2-1 by linarith) hdpos.le]
  have h₃ : 1 ≤ p^2 * d := hd.trans h₂
  have hRank : (s.rank : ℝ) + 1 ≤ 4 * (p^2*d) := by
    simp only [CState.rank, Nat.cast_add]
    change p+r+d+1 ≤ _
    linarith
  have hdiff := s.word.P.width B.low_nonneg (cfInv_pos s.dpos B.low_nonneg).le
  change s.right - s.left = _ at hdiff
  have hden : p^2 ≤ (p + r*B.low)*(p + r*cfInv s.d B.low) := by
    rw [pow_two]
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    exact mul_le_mul (le_add_of_nonneg_right (mul_nonneg hr0 B.low_nonneg))
      (le_add_of_nonneg_right (mul_nonneg hr0 (cfInv_pos s.dpos B.low_nonneg).le))
      (by linarith) (s.word.P.den_pos B.low_nonneg).le
  have hw : s.right - s.left ≤ 1 / (p^2*d) := by
    rw [hdiff]
    unfold CMob.length
    calc
      _ ≤ (cfInv s.d B.low-B.low) / p^2 :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr s.low_le_current) (by positivity) hden
      _ ≤ (1/d) / p^2 := div_le_div_of_nonneg_right (by linarith [B.low_nonneg]) (by positivity)
      _ = 1/(p^2*d) := by rw [div_div, mul_comm d]
  calc
    _ ≤ (1/(p^2*d)) * (4*(p^2*d)) :=
      mul_le_mul hw hRank (by positivity) (by positivity)
    _ = 4 := by field_simp [show p^2*d ≠ 0 by positivity]

private noncomputable def cfMin (N : ℕ) : ℝ :=
  (Real.sqrt (1 + 4/(N : ℝ)) - 1) / 2

private noncomputable def cfMax (N : ℕ) : ℝ := (N : ℝ) * cfMin N

private theorem upper_parameters {N : ℕ} (hn : 2 ≤ N) :
    0 < cfMin N ∧ cfMin N < cfMax N ∧ cfMax N < 1 ∧
    cfMin N * ((N : ℝ)+cfMax N) = 1 ∧ cfMax N * (1+cfMin N) = 1 := by
  have hN : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hs : (Real.sqrt (1 + 4/(N : ℝ)))^2 = 1 + 4/(N : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hpos : (1 : ℝ) < Real.sqrt (1 + 4/(N : ℝ)) := by
    by_contra! hc
    have h0 := Real.sqrt_nonneg (1 + 4/(N : ℝ))
    have hs' := mul_le_mul hc hc h0 zero_le_one
    nlinarith [show 0 < 4/(N : ℝ) by positivity]
  have hm : 0 < cfMin N := by unfold cfMin; linarith
  have heq : (cfMin N)^2 + cfMin N = 1/(N : ℝ) := by
    unfold cfMin
    have hh : (4 : ℝ) / (N : ℝ) = 4 * (1/(N : ℝ)) := by ring
    nlinarith only [hs, hh]
  have hprod := congrArg (fun x : ℝ => (N : ℝ)*x) heq
  have ht : (N : ℝ) * (1/(N : ℝ)) = 1 := by field_simp
  change (N : ℝ) * ((cfMin N)^2 + cfMin N) = _ at hprod
  rw [ht] at hprod
  have h₁ : cfMin N * ((N : ℝ)+cfMax N) = 1 := by
    unfold cfMax
    nlinarith only [hprod]
  have h₂ : cfMax N * (1+cfMin N) = 1 := by
    unfold cfMax
    nlinarith only [hprod]
  have hM : 0 < cfMax N := by unfold cfMax; positivity
  refine ⟨hm, ?_, ?_, h₁,h₂⟩
  · unfold cfMax
    nlinarith [mul_pos hm (show 0 < (N : ℝ)-1 by linarith)]
  · nlinarith [mul_pos hM hm]

private theorem upper_delta {N : ℕ} (hn : 2 ≤ N) :
    1+cfMin N-cfMax N = cfMin N*(1+cfMax N) := by
  nlinarith only [(upper_parameters hn).2.2.2.2]

private noncomputable def upperRatio (N : ℕ) : ℝ :=
  ((cfMax N - cfMin N)/(1+cfMin N-cfMax N))*(1-cfMin N)

private theorem upperRatio_eq {N : ℕ} (hn : 2 ≤ N) :
    upperRatio N = ((N : ℝ)-1)*(1-cfMin N)/(1+cfMax N) := by
  obtain ⟨hm, hM, _, _, _⟩ := upper_parameters hn
  have hs : cfMax N-cfMin N = ((N : ℝ)-1)*cfMin N := by unfold cfMax; ring
  unfold upperRatio
  rw [upper_delta hn, hs]
  have h1 : 0 < 1+cfMax N := by linarith
  field_simp [hm.ne', h1.ne']

private theorem upper_left_ratio {N : ℕ} (hn : 2 ≤ N) (P : CMob) (d : ℕ)
    (hd : 1 ≤ d) (hdN : d < N) :
    upperRatio N * (1+cfMin N-cfMax N) * ((P.q : ℝ)+P.r*cfMin N) ≤
      (1-cfMin N*((d : ℝ)+1+cfMin N)) * P.shift ((d : ℝ)+cfMax N) := by
  let m := cfMin N
  let M := cfMax N
  let j : ℝ := (N : ℝ)-1-(d : ℝ)
  obtain ⟨hm,hM,hM1,h₁,h₂⟩ := upper_parameters hn
  change 0 < m at hm
  change m < M at hM
  change M < 1 at hM1
  change m * ((N : ℝ)+M) = 1 at h₁
  change M*(1+m) = 1 at h₂
  change upperRatio N * (1+m-M) * ((P.q : ℝ)+P.r*m) ≤
    (1-m*((d : ℝ)+1+m)) * P.shift ((d : ℝ)+M)
  have hj : 0 ≤ j := by
    have hc : (↑d : ℝ) + 1 ≤ ↑N := by exact_mod_cast hdN
    dsimp [j]
    linarith
  have hΔ : 0 < 1+m-M := by linarith
  have hA : 1-m*((d : ℝ)+1+m) = m*(j+(M-m)) := by
    dsimp [j]
    nlinarith only [h₁]
  have hA0 : 0 ≤ 1-m*((d : ℝ)+1+m) := by
    rw [hA]
    exact mul_nonneg hm.le (add_nonneg hj (by linarith))
  have hprod : (j+(M-m))*((d : ℝ)+M) =
      (M-m)*((N : ℝ)-1+M)+j*((d : ℝ)+m) := by dsimp [j]; ring
  have hr : upperRatio N * (1+m-M) = (M-m)*(1-m) := by
    change ((M-m)/(1+m-M))*(1-m)*(1+m-M) = _
    field_simp [hΔ.ne']
  have h1m : m * ((N : ℝ)-1+M) = 1-m := by linarith only [
    show m * ((N : ℝ)-1+M) = m*((N : ℝ)+M)-m by ring,h₁]
  have hstep : (M-m)*(1-m) ≤ (1-m*((d : ℝ)+1+m))*((d : ℝ)+M) := by
    rw [hA, mul_assoc, hprod, mul_add, mul_left_comm m (M-m), h1m]
    have hdm : 0 ≤ (d : ℝ)+m := by positivity
    linarith [mul_nonneg hm.le (mul_nonneg hj hdm)]
  have hdn : (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hdN.le
  have hsmall : m*((d : ℝ)+M) ≤ 1 := by
    rw [← h₁]
    exact mul_le_mul_of_nonneg_left (by linarith) hm.le
  have hshift : ((d : ℝ)+M)*((P.q : ℝ)+P.r*m) ≤ P.shift ((d : ℝ)+M) := by
    have h := mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg (α := ℝ) P.r)
    unfold CMob.shift
    nlinarith only [h]
  rw [hr]
  calc
    _ ≤ (1-m*((d : ℝ)+1+m))*((d : ℝ)+M)*((P.q : ℝ)+P.r*m) :=
      mul_le_mul_of_nonneg_right hstep (P.den_pos hm.le).le
    _ = (1-m*((d : ℝ)+1+m))*(((d : ℝ)+M)*((P.q : ℝ)+P.r*m)) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hshift hA0

private noncomputable def upperSpec (N : ℕ) (hn : 2 ≤ N) : CSpec := by
  obtain ⟨hm,hM,hM1,h₁,h₂⟩ := upper_parameters hn
  have hΔ : 0 < 1+cfMin N-cfMax N := by linarith
  exact {
    low := cfMin N
    high := cfMax N
    h := 1
    cap := some N
    hpos := le_rfl
    branching := fun M h => by cases h; omega
    low_nonneg := hm.le
    low_le_high := hM.le
    high_le_one := hM1.le
    first := by
      unfold cfInv
      push_cast
      exact inv_eq_of_mul_eq_one_left h₂
    last := fun M h => by
      cases h
      exact inv_eq_of_mul_eq_one_left h₁
    zero := by simp
    gap_pos := hΔ
    ratio := upperRatio N
    ratio_pos := mul_pos (div_pos (by linarith) hΔ) (by linarith)
    right_ratio := by
      unfold upperRatio
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (show 1-cfMin N ≤ 1 by linarith) (div_nonneg (sub_nonneg.mpr hM.le) hΔ.le)
    left_ratio := fun P d hd hdN => upper_left_ratio hn P d hd (hdN N rfl) }

private theorem lower_delta_ratio {k : ℕ} (hk : 2 ≤ k) :
    (1/((k : ℝ)-1)) * (1-1/(k : ℝ)) = 1/(k : ℝ) := by
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  field_simp [show (k : ℝ) ≠ 0 by linarith, show (k : ℝ)-1 ≠ 0 by linarith]

private noncomputable def lowerSpec (k : ℕ) (hk : 2 ≤ k) : CSpec := by
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkp : (0 : ℝ) < (k : ℝ) := by linarith
  have hu : 0 < 1/(k : ℝ) := by positivity
  have hu₁ : 1/(k : ℝ) < 1 := (div_lt_iff₀ hkp).mpr (by linarith)
  have hd : 0 < 1-1/(k : ℝ) := by linarith
  exact {
    low := 0
    high := 1/(k : ℝ)
    h := k
    cap := none
    hpos := by omega
    branching := by simp
    low_nonneg := le_rfl
    low_le_high := hu.le
    high_le_one := hu₁.le
    first := by simp [cfInv, one_div]
    last := by simp
    zero := fun _ => rfl
    gap_pos := by simpa using hd
    ratio := 1/((k : ℝ)-1)
    ratio_pos := div_pos zero_lt_one (by linarith)
    right_ratio := by simpa using (le_div_iff₀ hd).mpr (lower_delta_ratio hk).le
    left_ratio := fun P d hdk _ => by
      simp only [add_zero, mul_zero]
      rw [lower_delta_ratio hk]
      unfold CMob.shift
      have hd' : (0 : ℝ) ≤ (d : ℝ) := by positivity
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) P.q) hd',
        Nat.cast_nonneg (α := ℝ) P.r] }

private theorem regularCF_fold (ds : List ℕ) : regularCF ds = ds.foldr cfInv 0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change ((d : ℝ) + regularCF ds)⁻¹ = ((d : ℝ) + ds.foldr cfInv 0)⁻¹
    rw [ih]

private theorem CWord.infinite {A : ℕ → Prop} {x : ℝ}
    (w : ℕ → CWord A) (hw0 : (w 0).digits.length = 0)
    (hstep : ∀ n, (w n).digits <+: (w (n+1)).digits ∧
      (w (n+1)).digits.length ≤ (w n).digits.length+1)
    (hunbounded : ∀ N, ∃ n, N ≤ (w n).digits.length)
    (hvalue : ∀ n, ∃ t ∈ Icc (0 : ℝ) 1, (w n).P.at t = x) :
    x ∈ infiniteRegularCF A := by
  have hpref {i j : ℕ} (h : i ≤ j) : (w i).digits <+: (w j).digits := by
    induction j, h using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ j h ih => exact ih.trans (hstep j).1
  have lengthExact (n : ℕ) : ∃ i, (w i).digits.length = n := by
    let i := Nat.find (hunbounded n)
    have hi : n ≤ (w i).digits.length := Nat.find_spec (hunbounded n)
    refine ⟨i, le_antisymm ?_ hi⟩
    cases h : i with
    | zero => rw [hw0]; exact Nat.zero_le _
    | succ j =>
      have hn : ¬ n ≤ (w j).digits.length :=
        Nat.find_min (hunbounded n) (by omega : j < i)
      have hs := (hstep j).2
      omega
  classical
  let ix n := Classical.choose (lengthExact n)
  let W n := w (ix n)
  have hW (n : ℕ) : (W n).digits.length = n := Classical.choose_spec (lengthExact n)
  have hprefix {n m : ℕ} (h : n ≤ m) : (W n).digits <+: (W m).digits := by
    by_cases hh : ix n ≤ ix m
    · exact hpref hh
    · have h' : (W m).digits <+: (W n).digits := hpref (by omega)
      rw [h'.eq_of_length_le (by simpa only [hW] using h)]
  let digits (i : ℕ) : ℕ := (W (i+1)).digits[i]'(by rw [hW]; omega)
  refine ⟨digits, fun i => (W (i+1)).allowed _ (List.getElem_mem _), ?_⟩
  have hd (n : ℕ) : (List.range n).map digits = (W n).digits := by
    apply List.ext_getElem
    · simp [hW]
    · intro i hi hj
      have hn : i+1 ≤ n := by simpa only [hW, Nat.succ_le_iff] using hj
      simpa [digits, List.getElem_range] using
        (hprefix hn).getElem (i := i) (by rw [hW]; omega)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2/ε)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨t, ht, hval⟩ := hvalue (ix n)
  rw [hd, Real.dist_eq, regularCF_fold]
  rw [← (W n).eval 0 le_rfl]
  have hval' : (W n).P.at t = x := hval
  rw [← hval', abs_sub_comm]
  have hq : (1 : ℝ) ≤ (W n).P.q := by exact_mod_cast ((W n).P.qpos : 1 ≤ (W n).P.q)
  have hqr : ((W n).P.r : ℝ) ≤ (W n).P.q := by exact_mod_cast (W n).P.rle
  have hlength := (W n).length_le
  rw [hW] at hlength
  have hl : (n : ℝ)+1 ≤ (W n).P.q + (W n).P.r := by exact_mod_cast hlength
  have hns : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have he : 2 < (N : ℝ)*ε := (div_lt_iff₀ hε).mp hN
  have hNq : (N : ℝ) ≤ 2*((W n).P.q : ℝ)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ ((W n).P.q : ℝ) - 1 by linarith)
      (Nat.cast_nonneg (α := ℝ) (W n).P.q)]
  have hq2 : 0 < ((W n).P.q : ℝ)^2 := by positivity
  have he' : 1 < ε*((W n).P.q : ℝ)^2 := by
    have := mul_le_mul_of_nonneg_right hNq hε.le
    nlinarith only [this,he]
  exact ((W n).P.abs_diff_le le_rfl ht.1).trans_lt (by
    apply (div_lt_iff₀ hq2).mpr
    simpa only [sub_zero, abs_of_nonneg ht.1] using ht.2.trans_lt he')

private theorem CState.next_word {B : CSpec} (s : CState B) (b : Bool) :
    (∃ digit, (s.next b).word.digits = s.word.digits ++ [digit]) ∨
    ((s.next b).word = s.word ∧ (s.next b).d = s.d+1) := by
  unfold CState.next
  split
  · exact .inl ⟨_, rfl⟩
  · unfold CState.skip
    split
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨rfl,rfl⟩

private theorem CState.limit_expansion {B : CSpec} {x : ℝ} (hx :
    x ∈ (CState.tree B).limitSet (CState.root B)) :
    x ∈ infiniteRegularCF B.allowed ∨
      (B.cap = none ∧ ∃ w : CWord B.allowed, w.P.at 0 = x) := by
  classical
  let H : Type := {s : CState B // x ∈ (CState.tree B).limitSet s}
  have nextH (s : H) : ∃ b, x ∈ (CState.tree B).limitSet (s.val.next b) :=
    (CState.tree B).limit_next s.val s.property
  let p : ℕ → H := Nat.rec ⟨CState.root B,hx⟩ fun _ s =>
    ⟨s.val.next (Classical.choose (nextH s)), Classical.choose_spec (nextH s)⟩
  let s (n : ℕ) := (p n).val
  let w (n : ℕ) := (s n).word
  have hstep (n : ℕ) :
      (∃ digit, (w (n+1)).digits = (w n).digits ++ [digit]) ∨
      (w (n+1) = w n ∧ (s (n+1)).d = (s n).d+1) :=
    (s n).next_word (Classical.choose (nextH (p n)))
  have hvalue (n : ℕ) : ∃ t ∈ Icc B.low (cfInv (s n).d B.low), (w n).P.at t = x :=
    CMob.mem_image B.low_nonneg (s n).low_le_current (mem_iInter.mp (p n).property 0)
  by_cases hu : ∀ N, ∃ n, N ≤ (w n).digits.length
  · left
    refine CWord.infinite w rfl (fun n => ?_) hu (fun n => ?_)
    · rcases hstep n with ⟨d, h⟩ | ⟨h, _⟩
      · rw [h]; simp
      · rw [h]
        exact ⟨List.prefix_rfl,Nat.le_succ _⟩
    · obtain ⟨t, ht, he⟩ := hvalue n
      exact ⟨t, ⟨B.low_nonneg.trans ht.1,
        ht.2.trans ((s n).upper_le_high.trans B.high_le_one)⟩, he⟩
  · right
    push Not at hu
    obtain ⟨N,hN⟩ := hu
    let len (n : ℕ) := (w n).digits.length
    have hm : BddAbove (Set.range len) := ⟨N, by rintro _ ⟨n,rfl⟩; exact (hN n).le⟩
    obtain ⟨i,hi⟩ := Nat.sSup_mem (Set.range_nonempty len) hm
    have hstable (n : ℕ) : w (i+n) = w i ∧ (s (i+n)).d = (s i).d+n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rcases hstep (i+n) with ⟨d,h⟩ | ⟨h,hd⟩
        · have hh := le_csSup hm (Set.mem_range_self (i+n+1))
          change (w (i+n+1)).digits.length ≤ _ at hh
          rw [h, ih.1, List.length_append, List.length_singleton] at hh
          change len i + 1 ≤ _ at hh
          omega
        · rw [← Nat.add_assoc, h,hd,ih.1,ih.2]
          simp [Nat.add_assoc]
    have hcap : B.cap = none := by
      cases hc : B.cap with
      | none => rfl
      | some N =>
        have h := (s (i+N)).below_cap N hc
        rw [(hstable N).2] at h
        omega
    refine ⟨hcap, w i, ?_⟩
    by_contra! hne
    have hε : 0 < |x-(w i).P.at 0| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
    obtain ⟨n,hn⟩ := exists_nat_gt (1/|x-(w i).P.at 0|)
    obtain ⟨t,ht,hh⟩ := hvalue (i+n)
    rw [(hstable n).1] at hh
    have ht0 : 0 ≤ t := B.low_nonneg.trans ht.1
    have hn' : (0 : ℝ) < n := by
      exact (div_pos zero_lt_one hε).trans hn
    have hnd : (n : ℝ) ≤ (s (i+n)).d + B.low := by
      rw [(hstable n).2, Nat.cast_add]
      linarith [Nat.cast_nonneg (α := ℝ) (s i).d, B.low_nonneg]
    have ht1 : t ≤ 1/(n : ℝ) := ht.2.trans (by
      unfold cfInv
      rw [one_div]
      exact inv_anti₀ hn' hnd)
    have hqp : (1 : ℝ) ≤ (w i).P.q := by exact_mod_cast ((w i).P.qpos : 1 ≤ (w i).P.q)
    have hq₂ : (1 : ℝ) ≤ ((w i).P.q : ℝ)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ ((w i).P.q : ℝ)-1 by linarith)
        (Nat.cast_nonneg (α := ℝ) (w i).P.q)]
    have hc := (w i).P.abs_diff_le le_rfl ht0
    rw [hh, sub_zero, abs_of_nonneg ht0] at hc
    have hle : t / ((w i).P.q : ℝ)^2 ≤ t := by
      simpa using div_le_div_of_nonneg_left ht0 zero_lt_one hq₂
    have hlt : 1/(n : ℝ) < |x-(w i).P.at 0| := by
      apply (div_lt_iff₀ hn').mpr
      linarith only [(div_lt_iff₀ hε).mp hn, mul_comm (n : ℝ) |x-(w i).P.at 0|]
    exact (lt_irrefl _ (hc.trans_lt (hle.trans_lt (ht1.trans_lt hlt))))

private theorem upper_member {N : ℕ} (hN : 2 ≤ N) {x : ℝ}
    (hx : x ∈ (CState.tree (upperSpec N hN)).limitSet (CState.root _)) :
    x ∈ upperBoundedCF N := by
  rcases CState.limit_expansion hx with hh | ⟨hc,_⟩
  · obtain ⟨ds,hds,ht⟩ := hh
    exact ⟨ds, fun i => ⟨(hds i).1,(hds i).2 N rfl⟩,ht⟩
  · simp [upperSpec] at hc

private theorem lower_member {k : ℕ} (hk : 2 ≤ k) {y : ℝ}
    (hy : y ∈ (CState.tree (lowerSpec k hk)).limitSet (CState.root _)) :
    y ∈ lowerBoundedCF k := by
  rcases CState.limit_expansion hy with hh | ⟨_,w,he⟩
  · obtain ⟨ds,hds,ht⟩ := hh
    exact Or.inl ⟨ds, fun i => ⟨(show 1 ≤ k by omega).trans (hds i).1,
      (hds i).1⟩,ht⟩
  · refine Or.inr ⟨w.digits, fun d hd => ⟨(show 1 ≤ k by omega).trans (w.allowed d hd).1,
      (w.allowed d hd).1⟩, ?_⟩
    rw [← he, w.eval 0 le_rfl]
    exact (regularCF_fold _).symm

private theorem cfMin_bounds {N : ℕ} (hN : 2 ≤ N) :
    1/((N : ℝ)+1) < cfMin N ∧ cfMin N < 1/(N : ℝ) := by
  obtain ⟨hm,hM,hM1,he,_⟩ := upper_parameters hN
  have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact ⟨(div_lt_iff₀ (by linarith : 0 < (N : ℝ)+1)).mpr (by
    nlinarith [mul_pos hm (show 0 < 1-cfMax N by linarith)]),
    (lt_div_iff₀ (by linarith : 0 < (N : ℝ))).mpr (by
    nlinarith [mul_pos hm (hm.trans hM)])⟩

private theorem first_upper_gap {N : ℕ} (hN : 2 ≤ N) :
    (CState.root (upperSpec N hN)).cfGap = cfMin N/(2+cfMin N) := by
  have hM := (upper_parameters hN).1.trans (upper_parameters hN).2.1
  simp only [CState.root, CState.cfGap, CMob.cfGap, CMob.shift, CWord.nil, CMob.one]
  change (1+cfMin N-cfMax N) /
    (((↑(1 : ℕ) : ℝ)*((↑(1 : ℕ) : ℝ)+cfMax N)+↑(0 : ℕ))*
    ((↑(1 : ℕ) : ℝ)*((↑(1 : ℕ) : ℝ)+1+cfMin N)+↑(0 : ℕ))) = _
  rw [upper_delta hN]
  have hp : (0 : ℝ) < 1+cfMax N := by positivity
  have hq : (0 : ℝ) < 2+cfMin N := by linarith [(upper_parameters hN).1]
  norm_num
  field_simp [hp.ne', hq.ne']

private theorem first_lower_gap {k : ℕ} (hk : 2 ≤ k) :
    (CState.root (lowerSpec k hk)).cfGap < 1/(k : ℝ)^2 := by
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hp : (0 : ℝ) < (k : ℝ) := by linarith
  have hq : 0 < 1/(k : ℝ) := by positivity
  simp only [CState.root, CState.cfGap, CMob.cfGap, CMob.shift, CWord.nil, CMob.one]
  change (1+0-1/(k : ℝ)) /
    (((↑(1 : ℕ) : ℝ)*((k : ℝ)+1/(k : ℝ))+↑(0 : ℕ))*
    ((↑(1 : ℕ) : ℝ)*((k : ℝ)+1+0)+↑(0 : ℕ))) < _
  simp only [Nat.cast_one, Nat.cast_zero, one_mul, add_zero]
  calc
    _ < 1/(((k : ℝ)+1/(k : ℝ))*((k : ℝ)+1)) :=
      div_lt_div_of_pos_right (by linarith) (by positivity)
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      rw [pow_two]
      exact mul_le_mul (by linarith) (by linarith) hp.le (by positivity)

private theorem mixed_parameters {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ upperRatio (2*k)*(1/((k : ℝ)-1)) ∧
    (CState.root (upperSpec (2*k) (by omega))).cfGap ≤ 1/(k : ℝ) ∧
    (CState.root (lowerSpec k hk)).cfGap ≤ cfMax (2*k)-cfMin (2*k) ∧
    1 ≤ cfMax (2*k)+1/(k : ℝ)-cfMin (2*k) := by
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkp : (0 : ℝ) < (k : ℝ) := by linarith
  have hN : 2 ≤ 2*k := by omega
  have hcast : (↑(2*k) : ℝ) = 2 * (k : ℝ) := by push_cast; rfl
  let m := cfMin (2*k)
  let M := cfMax (2*k)
  have hm : 0 < m := (upper_parameters hN).1
  have hM : 0 < M := hm.trans (upper_parameters hN).2.1
  have hEq : M = 2*(k : ℝ)*m := by unfold M cfMax; rw [hcast]
  have hmul : m*(2*(k : ℝ)) < 1 := by
    have h := (cfMin_bounds hN).2
    rw [hcast] at h
    exact (lt_div_iff₀ (by positivity)).mp h
  have hmlow : 1 < m*(2*(k : ℝ)+1) := by
    have h := (cfMin_bounds hN).1
    rw [hcast] at h
    exact (div_lt_iff₀ (by positivity)).mp h
  have hgap : (3/5 : ℝ) ≤ M-m := by
    have ht : (3 : ℝ) ≤ 5*((2*(k : ℝ)-1)/(2*(k : ℝ)+1)) := by
      rw [← mul_div_assoc]
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    have h2 : (2*(k : ℝ)-1)/(2*(k : ℝ)+1) ≤ M-m := by
      apply (div_le_iff₀ (by positivity)).mpr
      have hs := mul_le_mul_of_nonneg_left hmlow.le (show 0 ≤ 2*(k : ℝ)-1 by linarith)
      rw [hEq]
      nlinarith only [hs]
    linarith
  refine ⟨?_,?_,?_,?_⟩
  · have hk1 : 0 < (k : ℝ)-1 := by linarith
    rw [mul_one_div, le_div_iff₀ hk1, one_mul, upperRatio_eq hN,hcast]
    apply (le_div_iff₀ (by linarith : 0 < 1+M)).mpr
    have hs := mul_le_mul_of_nonneg_right hmul.le (show 0 ≤ (k : ℝ) by linarith)
    rw [hEq]
    nlinarith only [hs, hm.le]
  · rw [first_upper_gap hN]
    apply (div_le_div_iff₀ (by linarith : 0 < 2+m) hkp).mpr
    change m*(k : ℝ) ≤ 1*(2+m)
    nlinarith [hm.le]
  · have hh := first_lower_gap hk
    have hq : 1/(k : ℝ)^2 ≤ 1/4 := by
      apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
      nlinarith [mul_nonneg (show 0 ≤ (k : ℝ)-2 by linarith)
        (show 0 ≤ (k : ℝ)+2 by linarith)]
    change _ ≤ M-m
    linarith
  · have h₁ : (2*(k : ℝ)-1)/(2*(k : ℝ)+1) ≤ M-m := by
      apply (div_le_iff₀ (by positivity)).mpr
      have hs := mul_le_mul_of_nonneg_left hmlow.le (show 0 ≤ 2*(k : ℝ)-1 by linarith)
      rw [hEq]
      nlinarith only [hs]
    have h₂ : (1 : ℝ) ≤ (2*(k : ℝ)-1)/(2*(k : ℝ)+1)+1/(k : ℝ) := by
      have hp : 0 < (2*(k : ℝ)+1)*(k : ℝ) := by positivity
      apply le_of_mul_le_mul_right _ hp
      field_simp [hkp.ne', show 2*(k : ℝ)+1 ≠ 0 by linarith]
      nlinarith
    change 1 ≤ M+1/(k : ℝ)-m
    linarith

private theorem translate_into_unit {a b : ℝ} (h : 1 ≤ b-a) (r : ℝ) :
    ∃ m : ℤ, r + (m : ℝ) ∈ Icc a b := by
  let m := ⌈a-r⌉
  refine ⟨m, ?_, ?_⟩
  · have h₁ : a-r ≤ (m : ℝ) := Int.le_ceil _
    linarith
  · have h₁ : (m : ℝ) < a-r+1 := Int.ceil_lt_add_one _
    linarith

private theorem mixed_large {k : ℕ} (hk : 2 ≤ k) (r : ℝ) :
    ∃ x ∈ upperBoundedCF (2*k), ∃ y ∈ lowerBoundedCF k,
      ∃ m : ℤ, x+y = r+(m : ℝ) := by
  let B := upperSpec (2*k) (by omega)
  let C := lowerSpec k hk
  let s := CState.root B
  let t := CState.root C
  let A := CState.tree B
  let D := CState.tree C
  obtain ⟨hr,ha,hb,hlen⟩ := mixed_parameters hk
  obtain ⟨m,hm⟩ := translate_into_unit hlen r
  have h₁ : A.lo s = cfMin (2*k) := CState.root_bounds B |>.1
  have h₂ : A.hi s = cfMax (2*k) := CState.root_bounds B |>.2
  have h₃ : D.lo t = 0 := CState.root_bounds C |>.1
  have h₄ : D.hi t = 1/(k : ℝ) := CState.root_bounds C |>.2
  have hz : r+(m : ℝ) ∈ Icc (A.lo s + D.lo t) (A.hi s + D.hi t) := by
    simpa only [h₁,h₂,h₃,h₄,add_zero] using hm
  obtain ⟨x,hx,y,hy,hxy⟩ := A.cover D hr hz
    (by rw [h₄,h₃,sub_zero]; exact ha) (by rw [h₂,h₁]; exact hb)
    CState.rank CState.rank CState.rank_next CState.rank_next 4 4
    CState.rank_width CState.rank_width
  exact ⟨x,upper_member _ hx,y,lower_member hk hy,m,hxy⟩

private structure GaussWord (x : ℝ) where
  word : CWord (fun d => 1 ≤ d)
  tail : ℝ
  tail_mem : tail ∈ Icc 0 1
  value : word.P.at tail = x

private noncomputable def GaussWord.advance {x : ℝ} (s : GaussWord x)
    (h : s.tail ≠ 0) : GaussWord x := by
  let t := s.tail
  have ht : 0 < t := lt_of_le_of_ne s.tail_mem.1 (Ne.symm h)
  have ht1 : t ≤ 1 := s.tail_mem.2
  let d := ⌊t⁻¹⌋₊
  let u := t⁻¹ - (d : ℝ)
  have hd : 1 ≤ d := Nat.le_floor (by
    rw [Nat.cast_one]
    exact by simpa using inv_anti₀ ht ht1)
  have hu : u ∈ Icc 0 1 := by
    exact ⟨sub_nonneg.mpr (Nat.floor_le (inv_nonneg.mpr ht.le)),
      by dsimp [u,d]; linarith [Nat.lt_floor_add_one t⁻¹]⟩
  refine ⟨s.word.push d hd hd, u,hu,?_⟩
  rw [show (s.word.push d hd hd).P = s.word.P.push d hd by rfl, s.word.P.push_at d hd hu.1]
  have he : cfInv d u = t := by unfold cfInv u; rw [add_sub_cancel, inv_inv]
  rw [he]
  exact s.value

private noncomputable def GaussWord.next {x : ℝ} (s : GaussWord x) : GaussWord x :=
  if h : s.tail = 0 then s else s.advance h

private theorem lower_one {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    x ∈ lowerBoundedCF 1 := by
  let s : ℕ → GaussWord x := Nat.rec ⟨CWord.nil _, x,hx, CMob.one_at _⟩ fun _ p => p.next
  by_cases h : ∃ n, (s n).tail = 0
  · obtain ⟨n,hn⟩ := h
    refine Or.inr ⟨(s n).word.digits, fun d hd => ⟨(s n).word.allowed _ hd,(s n).word.allowed _ hd⟩, ?_⟩
    have he := (s n).value
    rw [hn, (s n).word.eval 0 le_rfl] at he
    rw [regularCF_fold]
    exact he.symm
  · have hn (n : ℕ) : (s n).tail ≠ 0 := fun hh => h ⟨n,hh⟩
    have hlen (n : ℕ) : (s n).word.digits.length = n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change (GaussWord.next (s n)).word.digits.length = _
        rw [GaussWord.next, dite_eq_right (hn n)]
        simp [GaussWord.advance, CWord.push, ih]
    have ht := CWord.infinite (fun n => (s n).word) rfl (fun n => ?_) (fun N => ⟨N,(hlen N).ge⟩)
      (fun n => ⟨(s n).tail,(s n).tail_mem,(s n).value⟩)
    · obtain ⟨digits,hd,hlim⟩ := ht
      exact Or.inl ⟨digits,fun i => ⟨hd i,hd i⟩,hlim⟩
    · constructor
      · change (s n).word.digits <+: (GaussWord.next (s n)).word.digits
        rw [GaussWord.next, dite_eq_right (hn n)]
        exact List.prefix_append _ _
      · simp only [hlen]
        exact le_rfl

private theorem mixed_one (r : ℝ) :
    ∃ x ∈ upperBoundedCF (2*1), ∃ y ∈ lowerBoundedCF 1,
      ∃ m : ℤ, x+y = r+(m : ℝ) := by
  let B := upperSpec 2 (by decide)
  obtain ⟨x,hx⟩ := (CState.tree B).limit_nonempty (CState.root B)
  have h : (1 : ℝ) ≤ (x+1)-x := by linarith
  obtain ⟨m,hm⟩ := translate_into_unit h r
  let y := r+(m : ℝ)-x
  have hy : y ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [y]; linarith [hm.1], by dsimp [y]; linarith [hm.2]⟩
  exact ⟨x,upper_member (by decide) hx,y,lower_one hy,m,by dsimp [y]; ring⟩

theorem residue_cover :
    ∀ k : ℕ, 1 ≤ k → ∀ r : ℝ,
      ∃ x ∈ upperBoundedCF (2*k), ∃ y ∈ lowerBoundedCF k,
        ∃ m : ℤ, x+y = r+(m : ℝ) := by
  intro k hk r
  by_cases h : k = 1
  · subst k
    exact mixed_one r
  · exact mixed_large (by omega) r

end MixedCF
