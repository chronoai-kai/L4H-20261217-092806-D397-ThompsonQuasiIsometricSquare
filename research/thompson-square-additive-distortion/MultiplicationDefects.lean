import Target
import Mathlib.Tactic.Group

namespace ThompsonSquare

variable {G H : Type*} [Group G] [Group H]

/-- The multiplicative error placed on the right of the product of two images. -/
def rightDefect (f : G → H) (x y : G) := (f x * f y)⁻¹ * f (x * y)

/-- The multiplicative error placed on the left of the image of the product. -/
def leftDefect (f : G → H) (x y : G) := f x * f y * (f (x * y))⁻¹

theorem rightDefect_conjugation (f : G → H) (x y z : G) :
    (f z)⁻¹ * rightDefect f x y * f z =
      rightDefect f y z * rightDefect f x (y * z) * (rightDefect f (x * y) z)⁻¹ := by
  simp only [rightDefect, mul_assoc x y z]
  group

theorem leftDefect_conjugation (f : G → H) (x y u : G) :
    f u * leftDefect f x y * (f u)⁻¹ =
      leftDefect f u x * leftDefect f (u * x) y * (leftDefect f u (x * y))⁻¹ := by
  simp only [leftDefect, mul_assoc u x y]
  group

theorem rightDefect_length_bound
    (f : G → H) (length : H → ℕ)
    (mulLe : ∀ a b, length (a * b) ≤ length a + length b)
    (invEq : ∀ a, length a⁻¹ = length a)
    (x y z : G) (bound : ℕ)
    (hyz : length (rightDefect f y z) ≤ bound)
    (hxyz : length (rightDefect f x (y * z)) ≤ bound)
    (hxy_z : length (rightDefect f (x * y) z) ≤ bound) :
    length ((f z)⁻¹ * rightDefect f x y * f z) ≤ 3 * bound := by
  rw [rightDefect_conjugation]
  have h1 := mulLe (rightDefect f y z * rightDefect f x (y * z)) (rightDefect f (x * y) z)⁻¹
  have h2 := mulLe (rightDefect f y z) (rightDefect f x (y * z))
  rw [invEq] at h1
  omega

/-- If the image of z is h followed by a short error, the left convention needs two more
defect terms to compare conjugation by h with conjugation by the image of z⁻¹. -/
theorem leftDefect_length_bound
    (f : G → H) (length : H → ℕ)
    (mulLe : ∀ a b, length (a * b) ≤ length a + length b)
    (invEq : ∀ a, length a⁻¹ = length a)
    (x y z : G) (h e : H) (approx : f z = h * e) (bound : ℕ)
    (hux : length (leftDefect f z⁻¹ x) ≤ bound)
    (hux_y : length (leftDefect f (z⁻¹ * x) y) ≤ bound)
    (hu_xy : length (leftDefect f z⁻¹ (x * y)) ≤ bound)
    (huz : length (leftDefect f z⁻¹ z) ≤ bound) :
    length (h⁻¹ * leftDefect f x y * h) ≤ 5 * bound + 2 * length (f 1) + 2 * length e := by
  let u := z⁻¹
  let d := leftDefect f x y
  let c := leftDefect f u z * f 1 * e⁻¹
  have fu : f u = c * h⁻¹ := by
    simp only [c, leftDefect, u, inv_mul_cancel, approx]
    group
  have conjugation : h⁻¹ * d * h = c⁻¹ * (f u * d * (f u)⁻¹) * c := by
    rw [fu]
    group
  have short : length (f u * d * (f u)⁻¹) ≤ 3 * bound := by
    change length (f u * leftDefect f x y * (f u)⁻¹) ≤ 3 * bound
    rw [leftDefect_conjugation]
    have h1 := mulLe (leftDefect f u x * leftDefect f (u * x) y) (leftDefect f u (x * y))⁻¹
    have h2 := mulLe (leftDefect f u x) (leftDefect f (u * x) y)
    rw [invEq] at h1
    change length (leftDefect f u x) ≤ bound at hux
    change length (leftDefect f (u * x) y) ≤ bound at hux_y
    change length (leftDefect f u (x * y)) ≤ bound at hu_xy
    omega
  have lengthC : length c ≤ bound + length (f 1) + length e := by
    have h1 := mulLe (leftDefect f u z * f 1) e⁻¹
    have h2 := mulLe (leftDefect f u z) (f 1)
    rw [invEq] at h1
    change length (leftDefect f u z) ≤ bound at huz
    dsimp only [c]
    omega
  change length (h⁻¹ * d * h) ≤ _
  rw [conjugation]
  have h1 := mulLe (c⁻¹ * (f u * d * (f u)⁻¹)) c
  have h2 := mulLe c⁻¹ (f u * d * (f u)⁻¹)
  rw [invEq] at h2
  omega

end ThompsonSquare

#print axioms ThompsonSquare.rightDefect_length_bound
#print axioms ThompsonSquare.leftDefect_length_bound
