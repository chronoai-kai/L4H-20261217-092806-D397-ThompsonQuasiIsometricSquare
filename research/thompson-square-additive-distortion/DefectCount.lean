import MultiplicationDefects
import Mathlib

/-!
The finite counting step in the restricted multiplication-error argument.
The original group identities are in `MultiplicationDefects`.

Source:
https://github.com/lean4human/L4H-20261217-092806-D397-ThompsonQuasiIsometricSquare/issues/2#issuecomment-7927929368
-/

namespace ThompsonSquare

variable {G H I : Type*} [Group G] [Group H]

/-- If a subgroup meets the centralizer of a fixed element only in the identity,
then its conjugates indexed by subgroup elements are distinct. -/
theorem injective_subgroup_conjugation (K : Subgroup H) (d : H)
    (centralizer : ∀ h ∈ K, h * d = d * h → h = 1) :
    Function.Injective (fun h : K => (h.val)⁻¹ * d * h.val) := by
  intro x y eq
  dsimp only at eq
  have commute : (y.val * x.val⁻¹) * d = d * (y.val * x.val⁻¹) := by
    calc
      (y.val * x.val⁻¹) * d =
          y.val * (x.val⁻¹ * d * x.val) * x.val⁻¹ := by group
      _ = y.val * (y.val⁻¹ * d * y.val) * x.val⁻¹ := by rw [eq]
      _ = d * (y.val * x.val⁻¹) := by group
  exact Subtype.ext (mul_inv_eq_one.mp (centralizer _ (K.mul_mem y.property
    (K.inv_mem x.property)) commute)).symm

/-- Fixing the coarse-density correction preserves both kinds of conjugate count,
provided the subgroup also avoids the centralizer of the corrected left defect. -/
theorem injective_conjugations_with_fixed_correction (K : Subgroup H) (d e u : H)
    (rightCentralizer : ∀ h ∈ K, h * d = d * h → h = 1)
    (leftCentralizer : ∀ h ∈ K, h * (u * e * u⁻¹) = (u * e * u⁻¹) * h → h = 1) :
    Function.Injective (fun h : K => (h.val * u)⁻¹ * d * (h.val * u)) ∧
    Function.Injective (fun h : K => (h.val * u) * e * (h.val * u)⁻¹) := by
  constructor
  · intro x y eq
    dsimp only at eq
    have pulled := congrArg (fun v => u * v * u⁻¹) eq
    apply injective_subgroup_conjugation K d rightCentralizer
    change x.val⁻¹ * d * x.val = y.val⁻¹ * d * y.val
    convert pulled using 1 <;> group
  · intro x y eq
    dsimp only at eq
    have inverted : (x⁻¹ : K) = y⁻¹ := by
      apply injective_subgroup_conjugation K (u * e * u⁻¹) leftCentralizer
      change (x.val⁻¹)⁻¹ * (u * e * u⁻¹) * x.val⁻¹ =
        (y.val⁻¹)⁻¹ * (u * e * u⁻¹) * y.val⁻¹
      simpa only [inv_inv, mul_inv_rev, mul_assoc] using eq
    exact inv_injective inverted

section Finite

variable [Fintype I]

/-- An injective family of three-factor products from a finite set has size at most
the cube of the number of distinct available factors. -/
theorem card_le_cube_of_three_defects (conjugate : I → H)
    (injective : Function.Injective conjugate) (errors : Finset H)
    (includes : ∀ i, ∃ a ∈ errors, ∃ b ∈ errors, ∃ c ∈ errors, conjugate i = a * b * c⁻¹) :
    Fintype.card I ≤ errors.card ^ 3 := by
  classical
  let three (x : (H × H) × H) := x.1.1 * x.1.2 * x.2⁻¹
  let products := ((errors.product errors).product errors).image three
  have subset : Finset.univ.image conjugate ⊆ products := by
    intro h hh
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨a, ha, b, hb, c, hc, equation⟩ := includes i
    exact Finset.mem_image.mpr ⟨((a, b), c), by simp [ha, hb, hc], equation.symm⟩
  calc
    Fintype.card I = (Finset.univ.image conjugate).card :=
      (Finset.card_image_of_injective _ injective).symm
    _ ≤ products.card := Finset.card_le_card subset
    _ ≤ ((errors.product errors).product errors).card := Finset.card_image_le
    _ = errors.card ^ 3 := by simp [pow_succ]

/-- The right-defect count uses only first arguments `a`, `b` and `a*b`. -/
theorem rightDefect_card_bound (f : G → H) (a b : G) (z : I → G) (errors : Finset H)
    (distinct : Function.Injective (fun i => (f (z i))⁻¹ * rightDefect f a b * f (z i)))
    (includes : ∀ i, rightDefect f b (z i) ∈ errors ∧
      rightDefect f a (b * z i) ∈ errors ∧ rightDefect f (a * b) (z i) ∈ errors) :
    Fintype.card I ≤ errors.card ^ 3 := by
  apply card_le_cube_of_three_defects _ distinct errors
  intro i
  obtain ⟨first, second, third⟩ := includes i
  exact ⟨_, first, _, second, _, third, rightDefect_conjugation f a b (z i)⟩

/-- The left-defect count uses only second arguments `a`, `b` and `a*b`. -/
theorem leftDefect_card_bound (f : G → H) (a b : G) (z : I → G) (errors : Finset H)
    (distinct : Function.Injective (fun i => f (z i) * leftDefect f a b * (f (z i))⁻¹))
    (includes : ∀ i, leftDefect f (z i) a ∈ errors ∧
      leftDefect f (z i * a) b ∈ errors ∧ leftDefect f (z i) (a * b) ∈ errors) :
    Fintype.card I ≤ errors.card ^ 3 := by
  apply card_le_cube_of_three_defects _ distinct errors
  intro i
  obtain ⟨first, second, third⟩ := includes i
  exact ⟨_, first, _, second, _, third, leftDefect_conjugation f a b (z i)⟩

end Finite

#print axioms injective_conjugations_with_fixed_correction
#print axioms rightDefect_card_bound
#print axioms leftDefect_card_bound

end ThompsonSquare
