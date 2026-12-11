import Mathlib

def wishpool_target_prop : Prop := by
  classical
  let subgroupRatio := fun (G : Type) (groupG : Group G) =>
    letI : Group G := groupG
    let conjugates := fun H : Subgroup G =>
      {K : Subgroup G | ∃ g : G, ∀ x : G, x ∈ K ↔ g * x * g⁻¹ ∈ H}
    (Nat.card ↥(Set.range conjugates) : ℚ) / (Nat.card (Subgroup G) : ℚ)
  let sectionRatios := fun (G : Type) (groupG : Group G) =>
    letI : Group G := groupG
    {r : ℚ | ∃ (H : Subgroup G) (N : Subgroup H) (hN : N.Normal),
      letI : N.Normal := hN
      subgroupRatio (H ⧸ N) inferInstance = r}
  let groupRatiosAtOrder := fun m : ℕ =>
    {r : ℚ | ∃ (G : Type) (groupG : Group G) (_ : Finite G),
      Nat.card G = m ∧ subgroupRatio G groupG = r}
  let sectionMinimaAtOrder := fun m : ℕ =>
    {r : ℚ | ∃ (G : Type) (groupG : Group G) (_ : Finite G),
      Nat.card G = m ∧ IsLeast (sectionRatios G groupG) r}

  let groupTable := fun (m : ℕ) (mul : Fin m → Fin m → Fin m) (e : Fin m) =>
    (∀ x : Fin m, mul e x = x ∧ mul x e = x) ∧
    (∀ x y z : Fin m, mul (mul x y) z = mul x (mul y z)) ∧
    (∀ x : Fin m, ∃ y : Fin m, mul x y = e ∧ mul y x = e)
  let subgroupSubsets := fun (m : ℕ) (mul : Fin m → Fin m → Fin m) (e : Fin m) =>
    (Finset.univ : Finset (Fin m)).powerset.filter fun S =>
      e ∈ S ∧
      (∀ x y : Fin m, x ∈ S → y ∈ S → mul x y ∈ S) ∧
      (∀ x : Fin m, x ∈ S → ∃ y : Fin m, y ∈ S ∧ mul x y = e ∧ mul y x = e)
  let fixedPairs := fun (m : ℕ) (mul : Fin m → Fin m → Fin m) (e : Fin m) =>
    (Finset.univ : Finset (Fin m)).sum fun g =>
      ((subgroupSubsets m mul e).filter fun S =>
        ∀ x : Fin m, x ∈ S → ∃ y : Fin m, y ∈ S ∧ mul g x = mul y g).card
  let passesThreshold := fun (m scale numerator : ℕ) =>
    (Finset.univ : Finset (Fin m → Fin m → Fin m)).prod fun mul =>
      (Finset.univ : Finset (Fin m)).prod fun e =>
        if groupTable m mul e then
          if numerator * (m * (subgroupSubsets m mul e).card) ≤ scale * fixedPairs m mul e
          then (1 : ℕ) else 0
        else 1
  let subgroupMinimum := fun m : ℕ =>
    let scale := Nat.factorial (m * 2 ^ m)
    let count := (Finset.range scale).sum fun k => passesThreshold m scale (k + 1)
    (count : ℚ) / (scale : ℚ)
  let sectionMinimum := fun (p n : ℕ) =>
    let m := p ^ n
    let scale := Nat.factorial (m * 2 ^ m)
    let count := (Finset.range scale).sum fun k =>
      (Finset.range (n + 1)).prod fun i => passesThreshold (p ^ i) scale (k + 1)
    (count : ℚ) / (scale : ℚ)

  exact ∀ p n : ℕ, Nat.Prime p → 3 ≤ n →
    IsLeast (groupRatiosAtOrder (p ^ n)) (subgroupMinimum (p ^ n)) ∧
    IsLeast (sectionMinimaAtOrder (p ^ n)) (sectionMinimum p n)
