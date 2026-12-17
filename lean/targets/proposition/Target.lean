import Mathlib.GroupTheory.PresentedGroup

def thompsonRelations : Set (FreeGroup Bool) :=
  let x : FreeGroup Bool := FreeGroup.of false
  let y : FreeGroup Bool := FreeGroup.of true
  let comm := fun u v : FreeGroup Bool => u * v * u⁻¹ * v⁻¹
  {comm y (x * y * (x ^ 2)⁻¹), comm y (x ^ 2 * y * (x ^ 3)⁻¹)}

abbrev ThompsonF := PresentedGroup thompsonRelations

def wordMetricFor (K : Type) [Group K] (d : K → K → ℕ) : Prop :=
  ∃ S : Set K, S.Finite ∧
    ∀ x y : K, ∀ n : ℕ, d x y ≤ n ↔
      ∃ w : List K, w.length ≤ n ∧ w.prod = x⁻¹ * y ∧
        ∀ z ∈ w, z ∈ S ∨ z⁻¹ ∈ S

def quasiIsometric (K L : Type) [Group K] [Group L] : Prop :=
  ∃ (d : K → K → ℕ) (e : L → L → ℕ),
    wordMetricFor K d ∧ wordMetricFor L e ∧
    ∃ (f : K → L) (A B : ℕ), 1 ≤ A ∧
      (∀ x y : K, e (f x) (f y) ≤ A * d x y + B ∧
        d x y ≤ A * e (f x) (f y) + B) ∧
      ∀ z : L, ∃ x : K, e (f x) z ≤ B

def wishpool_target_prop : Prop :=
  quasiIsometric ThompsonF (ThompsonF × ThompsonF)