import Mathlib

/-!
Source: https://mathoverflow.net/questions/41511

The question proposes obtaining a Hilbert class field generator in the form `√(η β)`,
where `η` is a unit and `β` generates the square of an ideal in the nontrivial class.
It asks for a way to find such an `η β` that is a square modulo `4`.

We test this existence claim on the instance raised in the comments. For the field
of discriminant `-20`, the ring of integers is `ℤ[√(-5)]` and the prime above `2`
is `𝔭 = (2, 1 + √(-5))`. The concrete claim is that, if `𝔭` is nonprincipal, then
for every generator `β` of `𝔭²` there are a unit `η` and integers `x, y` of this
field with `η β = x² + 4 y`. This is the restricted radicand construction in the
question.
-/

namespace OMA.S_mo_41511

abbrev R := Zsqrtd (-5)

def primeAboveTwo : Ideal R :=
  Ideal.span ({(2 : R), (⟨1, 1⟩ : R)} : Set R)

theorem main :
    ¬ primeAboveTwo.IsPrincipal →
    ∀ β : R, Ideal.span ({β} : Set R) = primeAboveTwo ^ 2 →
      ∃ (η : Rˣ) (x y : R), (η : R) * β = x ^ 2 + 4 * y := by
  sorry


end OMA.S_mo_41511

open OMA.S_mo_41511

lemma mo41511_eq_tac_test : ((⟨-2, 1⟩ : R) * 2 : R) = (⟨1, 1⟩ : R) * ⟨1, 1⟩ := by
  ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]

lemma mo41511_mem_parity {z : R} (h : z ∈ primeAboveTwo) : (2 : ℤ) ∣ z.re + z.im := by
  rw [primeAboveTwo, Ideal.mem_span_pair] at h
  obtain ⟨r, s, rfl⟩ := h
  refine ⟨r.re + r.im + s.re - 2 * s.im, ?_⟩
  simp [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_add, Zsqrtd.im_add]
  ring

lemma mo41511_not_principal : ¬ primeAboveTwo.IsPrincipal := by
  rintro ⟨⟨γ, hγ⟩⟩
  have h2 : (2 : R) ∈ primeAboveTwo := Ideal.subset_span (by simp)
  have h3 : (⟨1, 1⟩ : R) ∈ primeAboveTwo := Ideal.subset_span (by simp)
  have hγp : γ ∈ primeAboveTwo := by rw [hγ]; exact Submodule.mem_span_singleton_self γ
  rw [hγ] at h2 h3
  obtain ⟨c2, hc2⟩ := Submodule.mem_span_singleton.mp h2
  obtain ⟨c3, hc3⟩ := Submodule.mem_span_singleton.mp h3
  have n2 := congrArg Zsqrtd.norm hc2
  have n3 := congrArg Zsqrtd.norm hc3
  rw [smul_eq_mul, Zsqrtd.norm_mul] at n2 n3
  have e2 : (2 : R).norm = 4 := by
    first | rfl | decide | simp [Zsqrtd.norm_def]
  have e3 : (⟨1, 1⟩ : R).norm = 6 := by
    first | rfl | decide | simp [Zsqrtd.norm_def]
  rw [e2] at n2
  rw [e3] at n3
  have hd : γ.norm ∣ 2 := by
    have h4 : γ.norm ∣ 4 := ⟨c2.norm, by rw [← n2]; ring⟩
    have h6 : γ.norm ∣ 6 := ⟨c3.norm, by rw [← n3]; ring⟩
    have := dvd_sub h6 h4
    norm_num at this
    exact this
  have hpar := mo41511_mem_parity hγp
  have hle := Int.le_of_dvd (by norm_num) hd
  obtain ⟨a, b⟩ := γ
  rw [Zsqrtd.norm_def] at hd hle
  simp only at hd hle hpar
  have hbb : b * b < 1 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
  have hb0 : b * b = 0 := by have := mul_self_nonneg b; omega
  have hb : b = 0 := mul_self_eq_zero.mp hb0
  subst hb
  have ha1 : -1 ≤ a := by nlinarith
  have ha2 : a ≤ 1 := by nlinarith
  interval_cases a <;> first | omega | (norm_num at hd)

lemma mo41511_span_two : Ideal.span ({(2 : R)} : Set R) = primeAboveTwo ^ 2 := by
  rw [sq, primeAboveTwo, Ideal.span_mul_span']
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem]
    have m1 : ((⟨1, 1⟩ : R) * 2 : R) ∈
        Ideal.span (({(2 : R), (⟨1, 1⟩ : R)} : Set R) * {(2 : R), (⟨1, 1⟩ : R)}) :=
      Ideal.subset_span (Set.mul_mem_mul (by simp) (by simp))
    have m2 : ((⟨1, 1⟩ : R) * ⟨1, 1⟩ : R) ∈
        Ideal.span (({(2 : R), (⟨1, 1⟩ : R)} : Set R) * {(2 : R), (⟨1, 1⟩ : R)}) :=
      Ideal.subset_span (Set.mul_mem_mul (by simp) (by simp))
    have m3 : ((2 : R) * 2 : R) ∈
        Ideal.span (({(2 : R), (⟨1, 1⟩ : R)} : Set R) * {(2 : R), (⟨1, 1⟩ : R)}) :=
      Ideal.subset_span (Set.mul_mem_mul (by simp) (by simp))
    have := Ideal.sub_mem _ (Ideal.sub_mem _ m1 m2) m3
    convert this using 1
    ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
  · rw [Ideal.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rw [SetLike.mem_coe, Ideal.mem_span_singleton']
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact ⟨2, rfl⟩
    · exact ⟨⟨1, 1⟩, mul_comm _ _⟩
    · exact ⟨⟨1, 1⟩, rfl⟩
    · exact ⟨⟨-2, 1⟩, by ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_41511.main) := by
  intro h
  obtain ⟨η, x, y, hxy⟩ := h mo41511_not_principal 2 mo41511_span_two
  have h1 : (η : R).re * 2 = x.re * x.re - 5 * (x.im * x.im) + 4 * y.re := by
    have := congrArg Zsqrtd.re hxy
    simp [sq, Zsqrtd.re_mul, Zsqrtd.re_add] at this
    linarith
  have hn : (η : R).re * (η : R).re - (-5) * (η : R).im * (η : R).im = 1 := by
    rw [← Zsqrtd.norm_def]
    exact (Zsqrtd.norm_eq_one_iff' (by norm_num) _).mpr η.isUnit
  have him : (η : R).im * (η : R).im = 0 := by
    have := mul_self_nonneg (η : R).im
    have := mul_self_nonneg (η : R).re
    nlinarith
  have hre : (η : R).re * (η : R).re = 1 := by nlinarith
  have key : ∀ e a b c : ZMod 4, e * e = 1 → e * 2 ≠ a * a - 5 * (b * b) + 4 * c := by decide
  have c1 := congrArg (Int.cast : ℤ → ZMod 4) h1
  have c2 := congrArg (Int.cast : ℤ → ZMod 4) hre
  push_cast at c1 c2
  exact key _ _ _ _ c2 c1

#print axioms OMA.disproof
