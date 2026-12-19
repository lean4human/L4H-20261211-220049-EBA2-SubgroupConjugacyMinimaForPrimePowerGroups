import Target

private noncomputable def eba2Conjugates (G : Type) (groupG : Group G) (H : Subgroup G) :
    Set (Subgroup G) :=
  letI : Group G := groupG
  {K : Subgroup G | ∃ g : G, ∀ x : G, x ∈ K ↔ g * x * g⁻¹ ∈ H}

private noncomputable def eba2SubgroupRatio (G : Type) (groupG : Group G) : ℚ :=
  letI : Group G := groupG
  (Nat.card ↥(Set.range (eba2Conjugates G groupG)) : ℚ) / (Nat.card (Subgroup G) : ℚ)

private def eba2SectionRatios (G : Type) (groupG : Group G) : Set ℚ :=
  letI : Group G := groupG
  {r : ℚ | ∃ (H : Subgroup G) (N : Subgroup H) (hN : N.Normal),
    letI : N.Normal := hN
    eba2SubgroupRatio (H ⧸ N) inferInstance = r}

private def eba2GroupRatiosAtOrder (m : ℕ) : Set ℚ :=
  {r : ℚ | ∃ (G : Type) (groupG : Group G) (_ : Finite G),
    Nat.card G = m ∧ eba2SubgroupRatio G groupG = r}

private def eba2SectionMinimaAtOrder (m : ℕ) : Set ℚ :=
  {r : ℚ | ∃ (G : Type) (groupG : Group G) (_ : Finite G),
    Nat.card G = m ∧ IsLeast (eba2SectionRatios G groupG) r}

private def eba2GroupTable (m : ℕ) (mul : Fin m → Fin m → Fin m) (e : Fin m) : Prop :=
  (∀ x : Fin m, mul e x = x ∧ mul x e = x) ∧
  (∀ x y z : Fin m, mul (mul x y) z = mul x (mul y z)) ∧
  (∀ x : Fin m, ∃ y : Fin m, mul x y = e ∧ mul y x = e)

private noncomputable def eba2SubgroupSubsets (m : ℕ) (mul : Fin m → Fin m → Fin m) (e : Fin m) :
    Finset (Finset (Fin m)) := by
  classical
  exact (Finset.univ : Finset (Fin m)).powerset.filter fun S =>
    e ∈ S ∧
    (∀ x y : Fin m, x ∈ S → y ∈ S → mul x y ∈ S) ∧
    (∀ x : Fin m, x ∈ S → ∃ y : Fin m, y ∈ S ∧ mul x y = e ∧ mul y x = e)

private noncomputable def eba2FixedPairs (m : ℕ) (mul : Fin m → Fin m → Fin m) (e : Fin m) : ℕ := by
  classical
  exact (Finset.univ : Finset (Fin m)).sum fun g =>
    ((eba2SubgroupSubsets m mul e).filter fun S =>
      ∀ x : Fin m, x ∈ S → ∃ y : Fin m, y ∈ S ∧ mul g x = mul y g).card

private noncomputable def eba2PassesThreshold (m scale numerator : ℕ) : ℕ := by
  classical
  exact (Finset.univ : Finset (Fin m → Fin m → Fin m)).prod fun mul =>
    (Finset.univ : Finset (Fin m)).prod fun e =>
      if eba2GroupTable m mul e then
        if numerator * (m * (eba2SubgroupSubsets m mul e).card) ≤ scale * eba2FixedPairs m mul e
        then (1 : ℕ) else 0
      else 1

private noncomputable def eba2SubgroupMinimum (m : ℕ) : ℚ :=
  let scale := Nat.factorial (m * 2 ^ m)
  let count := (Finset.range scale).sum fun k => eba2PassesThreshold m scale (k + 1)
  (count : ℚ) / (scale : ℚ)

private noncomputable def eba2SectionMinimum (p n : ℕ) : ℚ :=
  let m := p ^ n
  let scale := Nat.factorial (m * 2 ^ m)
  let count := (Finset.range scale).sum fun k =>
    (Finset.range (n + 1)).prod fun i => eba2PassesThreshold (p ^ i) scale (k + 1)
  (count : ℚ) / (scale : ℚ)

private structure Eba2Carrier (m : ℕ) where
  val : Fin m
  deriving DecidableEq

private def eba2CarrierEquiv (m : ℕ) : Eba2Carrier m ≃ Fin m where
  toFun := Eba2Carrier.val
  invFun := Eba2Carrier.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

private lemma eba2SubgroupRatio_eq_of_mulEquiv {G G' : Type} (gG : Group G) (gG' : Group G')
    (e : letI : Group G := gG; letI : Group G' := gG'; G ≃* G') :
    eba2SubgroupRatio G gG = eba2SubgroupRatio G' gG' := by
  let _ : Group G := gG
  let _ : Group G' := gG'
  unfold eba2SubgroupRatio eba2Conjugates
  let hSubEquiv : Subgroup G ≃ Subgroup G' :=
    { toFun := Subgroup.map e.toMonoidHom
      invFun := Subgroup.comap e.toMonoidHom
      left_inv := fun H => by
        ext x
        simp [Subgroup.mem_map, Subgroup.mem_comap]
      right_inv := fun K => by
        ext y
        simp only [Subgroup.mem_map, Subgroup.mem_comap]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hy; exact ⟨e.symm y, by simpa using hy, e.apply_symm_apply y⟩ }
  have hCardSub : Nat.card (Subgroup G) = Nat.card (Subgroup G') :=
    Nat.card_congr hSubEquiv
  have hConjEquiv : ↥(Set.range (fun H : Subgroup G =>
      {K : Subgroup G | ∃ g : G, ∀ x : G, x ∈ K ↔ g * x * g⁻¹ ∈ H})) ≃
    ↥(Set.range (fun H : Subgroup G' =>
      {K : Subgroup G' | ∃ g : G', ∀ x : G', x ∈ K ↔ g * x * g⁻¹ ∈ H})) :=
    { toFun := fun S =>
        ⟨hSubEquiv '' S.1, by
          rcases S.2 with ⟨H, hH⟩
          refine ⟨hSubEquiv H, ?_⟩
          ext K'
          simp only [Set.mem_image, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨g', hg'⟩
            refine ⟨hSubEquiv.symm K', ?_, hSubEquiv.apply_symm_apply K'⟩
            rw [← hH]
            refine ⟨e.symm g', fun x => ?_⟩
            have hx := hg' (e x)
            simp only [hSubEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Subgroup.mem_comap,
              Subgroup.mem_map, MulEquiv.coe_toMonoidHom] at hx ⊢
            rw [hx]
            constructor
            · rintro ⟨z, hz, hzx⟩
              have hzeq : z = e.symm g' * x * (e.symm g')⁻¹ := by
                apply e.injective
                simpa [map_mul, map_inv] using hzx
              rwa [← hzeq]
            · intro hmem
              exact ⟨e.symm g' * x * (e.symm g')⁻¹, hmem, by simp [map_mul, map_inv]⟩
          · rintro ⟨K, hK, rfl⟩
            rw [← hH] at hK
            rcases hK with ⟨g, hg⟩
            refine ⟨e g, fun y => ?_⟩
            simp only [hSubEquiv, Equiv.coe_fn_mk, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
            constructor
            · rintro ⟨x, hx, rfl⟩
              exact ⟨g * x * g⁻¹, (hg x).1 hx, by simp [map_mul, map_inv]⟩
            · rintro ⟨x, hx, hxy⟩
              refine ⟨g⁻¹ * x * g, (hg _).2 (by simpa [mul_assoc] using hx), ?_⟩
              calc e (g⁻¹ * x * g)
                  = (e g)⁻¹ * e x * e g := by simp [map_mul, map_inv]
                _ = (e g)⁻¹ * (e g * y * (e g)⁻¹) * e g := by rw [hxy]
                _ = y := by group⟩
      invFun := fun S' =>
        ⟨hSubEquiv.symm '' S'.1, by
          rcases S'.2 with ⟨H', hH'⟩
          refine ⟨hSubEquiv.symm H', ?_⟩
          ext K
          simp only [Set.mem_image, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨g, hg⟩
            refine ⟨hSubEquiv K, ?_, hSubEquiv.symm_apply_apply K⟩
            rw [← hH']
            refine ⟨e g, fun y => ?_⟩
            simp only [hSubEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Subgroup.mem_comap,
              Subgroup.mem_map, MulEquiv.coe_toMonoidHom] at hg ⊢
            constructor
            · rintro ⟨x, hx, rfl⟩
              simpa [map_mul, map_inv] using (hg x).1 hx
            · intro hmem
              refine ⟨e.symm y, (hg (e.symm y)).2 ?_, e.apply_symm_apply y⟩
              simpa [map_mul, map_inv] using hmem
          · rintro ⟨K', hK', rfl⟩
            rw [← hH'] at hK'
            rcases hK' with ⟨g', hg'⟩
            refine ⟨e.symm g', fun x => ?_⟩
            have hx := hg' (e x)
            simp only [hSubEquiv, Equiv.coe_fn_symm_mk, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom] at hx ⊢
            rw [hx]
            simp [map_mul, map_inv]⟩
      left_inv := fun ⟨S, _⟩ => by
        apply Subtype.ext
        ext K
        simp
      right_inv := fun ⟨S', _⟩ => by
        apply Subtype.ext
        ext K'
        simp }
  rw [hCardSub, Nat.card_congr hConjEquiv]

private noncomputable def eba2GroupOfTable {m : ℕ} {mul : Fin m → Fin m → Fin m} {e : Fin m}
    (ht : eba2GroupTable m mul e) : Group (Eba2Carrier m) := by
  classical
  have hinv : ∀ x : Fin m, ∃ y : Fin m, mul x y = e ∧ mul y x = e := ht.2.2
  let inv : Eba2Carrier m → Eba2Carrier m := fun x => ⟨Classical.choose (hinv x.val)⟩
  let mulC : Eba2Carrier m → Eba2Carrier m → Eba2Carrier m := fun x y => ⟨mul x.val y.val⟩
  let oneC : Eba2Carrier m := ⟨e⟩
  exact @Group.ofLeftAxioms (Eba2Carrier m) ⟨mulC⟩ ⟨inv⟩ ⟨oneC⟩
    (fun a b c => by
      change Eba2Carrier.mk (mul (mul a.val b.val) c.val) = Eba2Carrier.mk (mul a.val (mul b.val c.val))
      rw [ht.2.1])
    (fun a => by
      change Eba2Carrier.mk (mul e a.val) = a
      cases a; simp [(ht.1 _).1])
    (fun a => by
      change Eba2Carrier.mk (mul (Classical.choose (hinv a.val)) a.val) = Eba2Carrier.mk e
      rw [(Classical.choose_spec (hinv a.val)).2])

private lemma eba2Burnside {m : ℕ} {mul : Fin m → Fin m → Fin m} {e : Fin m}
    (ht : eba2GroupTable m mul e) :
    let gG := eba2GroupOfTable ht
    (eba2SubgroupSubsets m mul e).card = Nat.card (Subgroup (Eba2Carrier m)) ∧
    eba2FixedPairs m mul e =
      Nat.card ↥(Set.range (eba2Conjugates (Eba2Carrier m) gG)) * m := by
  classical
  intro gG
  let _ : Group (Eba2Carrier m) := gG
  let _ : Fintype (Eba2Carrier m) := Fintype.ofEquiv (Fin m) (eba2CarrierEquiv m).symm
  let _ : Fintype (Subgroup (Eba2Carrier m)) := Fintype.ofFinite _
  let hSubEquiv : ↥(eba2SubgroupSubsets m mul e) ≃ Subgroup (Eba2Carrier m) :=
    { toFun := fun ⟨S, hS⟩ =>
        let hS' := (Finset.mem_filter.1 hS).2
        { carrier := {x : Eba2Carrier m | x.val ∈ S}
          one_mem' := hS'.1
          mul_mem' := fun hx hy => hS'.2.1 _ _ hx hy
          inv_mem' := fun {x} hx => by
            rcases hS'.2.2 x.val hx with ⟨y, hy, hxy, hyx⟩
            have hy_eq : Eba2Carrier.mk y = x⁻¹ := by
              apply mul_right_cancel (b := x)
              rw [inv_mul_cancel]
              apply congrArg Eba2Carrier.mk hyx
            change x⁻¹.val ∈ S
            rw [← hy_eq]
            exact hy }
      invFun := fun H =>
        ⟨(Finset.univ : Finset (Fin m)).filter (fun x => Eba2Carrier.mk x ∈ H), by
          rw [eba2SubgroupSubsets, Finset.mem_filter]
          refine ⟨Finset.mem_powerset.2 (Finset.subset_univ _), ?_, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact H.one_mem
          · intro x y hx hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
            exact H.mul_mem hx hy
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            refine ⟨(Eba2Carrier.mk x)⁻¹.val, ?_, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact H.inv_mem hx
            · have h1 := mul_inv_cancel (Eba2Carrier.mk x)
              exact congrArg Eba2Carrier.val h1
            · have h2 := inv_mul_cancel (Eba2Carrier.mk x)
              exact congrArg Eba2Carrier.val h2⟩
      left_inv := fun ⟨S, _⟩ => by
        apply Subtype.ext
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rfl
      right_inv := fun H => by
        ext ⟨x⟩
        simp }
  have hCardSub : (eba2SubgroupSubsets m mul e).card = Nat.card (Subgroup (Eba2Carrier m)) := by
    rw [← Fintype.card_coe, Fintype.card_congr hSubEquiv, Nat.card_eq_fintype_card]
  refine ⟨hCardSub, ?_⟩
  let act : Eba2Carrier m → Subgroup (Eba2Carrier m) → Subgroup (Eba2Carrier m) := fun g H =>
    { carrier := {x | g⁻¹ * x * g ∈ H}
      one_mem' := by
        change g⁻¹ * 1 * g ∈ H
        simpa using H.one_mem
      mul_mem' := fun {x y} hx hy => by
        change g⁻¹ * (x * y) * g ∈ H
        have hEq : g⁻¹ * (x * y) * g = (g⁻¹ * x * g) * (g⁻¹ * y * g) := by group
        rw [hEq]
        exact H.mul_mem hx hy
      inv_mem' := fun {x} hx => by
        change g⁻¹ * x⁻¹ * g ∈ H
        have hEq : g⁻¹ * x⁻¹ * g = (g⁻¹ * x * g)⁻¹ := by group
        rw [hEq]
        exact H.inv_mem hx }
  let _ : MulAction (Eba2Carrier m) (Subgroup (Eba2Carrier m)) :=
    { smul := act
      one_smul := fun H => by
        ext x
        change (1 : Eba2Carrier m)⁻¹ * x * 1 ∈ H ↔ x ∈ H
        simp
      mul_smul := fun g h H => by
        ext x
        change (g * h)⁻¹ * x * (g * h) ∈ H ↔ h⁻¹ * (g⁻¹ * x * g) * h ∈ H
        have hEq : (g * h)⁻¹ * x * (g * h) = h⁻¹ * (g⁻¹ * x * g) * h := by group
        rw [hEq] }
  have hBurnside :=
    MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Eba2Carrier m) (Subgroup (Eba2Carrier m))
  have hCardG : Fintype.card (Eba2Carrier m) = m := by
    rw [Fintype.card_congr (eba2CarrierEquiv m), Fintype.card_fin]
  have hFixEq : eba2FixedPairs m mul e =
      ∑ g : Eba2Carrier m, Fintype.card (MulAction.fixedBy (Subgroup (Eba2Carrier m)) g) := by
    unfold eba2FixedPairs
    rw [← Equiv.sum_comp (eba2CarrierEquiv m)]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    refine
      { toFun := fun ⟨S, hS⟩ =>
          let hSm := (Finset.mem_filter.1 hS).1
          let hSf := (Finset.mem_filter.1 hS).2
          ⟨hSubEquiv ⟨S, hSm⟩, by
            show g • hSubEquiv ⟨S, hSm⟩ = hSubEquiv ⟨S, hSm⟩
            have hSub : (hSubEquiv ⟨S, hSm⟩ : Set (Eba2Carrier m)) ⊆
                ((g⁻¹ • hSubEquiv ⟨S, hSm⟩ : Subgroup (Eba2Carrier m)) : Set (Eba2Carrier m)) := by
              intro x hx
              change (g⁻¹)⁻¹ * x * g⁻¹ ∈ hSubEquiv ⟨S, hSm⟩
              rcases hSf x.val hx with ⟨y, hy, hgy⟩
              have hEq : (g⁻¹)⁻¹ * x * g⁻¹ = Eba2Carrier.mk y := by
                rw [inv_inv]
                apply mul_right_cancel (b := g)
                rw [mul_assoc, inv_mul_cancel, mul_one]
                exact congrArg Eba2Carrier.mk hgy
              rw [hEq]
              exact hy
            have hCardEq : Fintype.card ↥(hSubEquiv ⟨S, hSm⟩) =
                Fintype.card ↥(g⁻¹ • hSubEquiv ⟨S, hSm⟩) := by
              refine Fintype.card_congr
                { toFun := fun ⟨x, hx⟩ => ⟨g⁻¹ * x * g, by
                    change (g⁻¹)⁻¹ * (g⁻¹ * x * g) * g⁻¹ ∈ hSubEquiv ⟨S, hSm⟩
                    simpa [mul_assoc] using hx⟩
                  invFun := fun ⟨y, hy⟩ => ⟨g * y * g⁻¹, by
                    change (g⁻¹)⁻¹ * y * g⁻¹ ∈ hSubEquiv ⟨S, hSm⟩ at hy
                    simpa using hy⟩
                  left_inv := fun ⟨x, _⟩ => by apply Subtype.ext; group
                  right_inv := fun ⟨y, _⟩ => by apply Subtype.ext; group }
            have hEqInv : g⁻¹ • hSubEquiv ⟨S, hSm⟩ = hSubEquiv ⟨S, hSm⟩ := by
              have hle : hSubEquiv ⟨S, hSm⟩ ≤ g⁻¹ • hSubEquiv ⟨S, hSm⟩ := hSub
              exact (Subgroup.eq_of_le_of_card_ge hle (by
                rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hCardEq])).symm
            calc g • hSubEquiv ⟨S, hSm⟩
                = g • (g⁻¹ • hSubEquiv ⟨S, hSm⟩) := by rw [hEqInv]
              _ = (g * g⁻¹) • hSubEquiv ⟨S, hSm⟩ := by rw [smul_smul]
              _ = hSubEquiv ⟨S, hSm⟩ := by simp⟩
        invFun := fun ⟨H, hH⟩ =>
          ⟨(hSubEquiv.symm H).1, by
            rw [Finset.mem_filter]
            refine ⟨(hSubEquiv.symm H).2, ?_⟩
            intro x hx
            have hxH : Eba2Carrier.mk x ∈ H := (Finset.mem_filter.1 hx).2
            have hFix : g • H = H := hH
            have hMem : g * Eba2Carrier.mk x * g⁻¹ ∈ H := by
              have h1 : g * Eba2Carrier.mk x * g⁻¹ ∈ g • H := by
                change g⁻¹ * (g * Eba2Carrier.mk x * g⁻¹) * g ∈ H
                simpa [mul_assoc] using hxH
              rwa [hFix] at h1
            refine ⟨(g * Eba2Carrier.mk x * g⁻¹).val, ?_, ?_⟩
            · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hMem⟩
            · have hEq : g * Eba2Carrier.mk x = (g * Eba2Carrier.mk x * g⁻¹) * g := by group
              exact congrArg Eba2Carrier.val hEq⟩
        left_inv := fun ⟨S, _⟩ => by
          apply Subtype.ext
          simp [hSubEquiv.symm_apply_apply]
        right_inv := fun ⟨H, hH⟩ => by
          apply Subtype.ext
          exact hSubEquiv.right_inv H }
  have hOrbEq : Fintype.card (MulAction.orbitRel.Quotient (Eba2Carrier m) (Subgroup (Eba2Carrier m))) =
      Nat.card ↥(Set.range (eba2Conjugates (Eba2Carrier m) gG)) := by
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_congr ?_
    have hOrbitEq : ∀ H : Subgroup (Eba2Carrier m),
        MulAction.orbit (Eba2Carrier m) H = eba2Conjugates (Eba2Carrier m) gG H := by
      intro H
      ext K
      simp only [MulAction.mem_orbit_iff, eba2Conjugates, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨g, rfl⟩
        exact ⟨g⁻¹, fun x => by change g⁻¹ * x * g ∈ H ↔ g⁻¹ * x * (g⁻¹)⁻¹ ∈ H; rw [inv_inv]⟩
      · rintro ⟨g, hg⟩
        refine ⟨g⁻¹, ?_⟩
        ext x
        rw [hg x]
        change (g⁻¹)⁻¹ * x * g⁻¹ ∈ H ↔ g * x * g⁻¹ ∈ H
        rw [inv_inv]
    refine
      { toFun := Quotient.lift (fun H => ⟨eba2Conjugates (Eba2Carrier m) gG H, ⟨H, rfl⟩⟩)
          (fun H₁ H₂ hrel => by
            apply Subtype.ext
            show eba2Conjugates (Eba2Carrier m) gG H₁ = eba2Conjugates (Eba2Carrier m) gG H₂
            rw [← hOrbitEq H₁, ← hOrbitEq H₂]
            exact MulAction.orbit_eq_iff.2 hrel)
        invFun := fun S => Quotient.mk'' (Classical.choose S.2)
        left_inv := fun q => Quotient.inductionOn' q fun H => by
          apply Quotient.sound'
          apply (MulAction.orbit_eq_iff (G := Eba2Carrier m)).1
          rw [hOrbitEq, hOrbitEq]
          exact Classical.choose_spec (show eba2Conjugates (Eba2Carrier m) gG H ∈ Set.range (eba2Conjugates (Eba2Carrier m) gG) from ⟨H, rfl⟩)
        right_inv := fun ⟨S, hS⟩ => by
          apply Subtype.ext
          exact Classical.choose_spec hS }
  rw [hFixEq, hBurnside, hCardG, hOrbEq]

private lemma eba2Table_iff_group {m : ℕ} (hm : 0 < m) :
    eba2GroupRatiosAtOrder m =
      {r : ℚ | ∃ (mul : Fin m → Fin m → Fin m) (e : Fin m) (ht : eba2GroupTable m mul e),
        r = (eba2FixedPairs m mul e : ℚ) / ((m * (eba2SubgroupSubsets m mul e).card : ℕ) : ℚ)} := by
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hm)
  ext r
  constructor
  · rintro ⟨G, gG, hFin, hCard, rfl⟩
    let _ : Group G := gG
    let _ : Fintype G := Fintype.ofFinite G
    have hFCard : Fintype.card G = m := by rwa [← Nat.card_eq_fintype_card]
    let eG : G ≃ Fin m := Fintype.equivFinOfCardEq hFCard
    let mul : Fin m → Fin m → Fin m := fun x y => eG (eG.symm x * eG.symm y)
    let e : Fin m := eG 1
    have ht : eba2GroupTable m mul e := by
      refine ⟨fun x => ?_, fun x y z => ?_, fun x => ?_⟩
      · constructor <;> simp [mul, e]
      · simp [mul, mul_assoc]
      · refine ⟨eG (eG.symm x)⁻¹, ?_, ?_⟩ <;> simp [mul, e]
    refine ⟨mul, e, ht, ?_⟩
    let gC := eba2GroupOfTable ht
    let _ : Group (Eba2Carrier m) := gC
    let eMul : G ≃* Eba2Carrier m :=
      { toFun := fun x => ⟨eG x⟩
        invFun := fun x => eG.symm x.val
        left_inv := fun x => eG.symm_apply_apply x
        right_inv := fun ⟨x⟩ => by simp
        map_mul' := fun x y => by
          apply congrArg Eba2Carrier.mk
          simp [mul] }
    rw [eba2SubgroupRatio_eq_of_mulEquiv gG gC eMul]
    have ⟨hSub, hFix⟩ := eba2Burnside ht
    unfold eba2SubgroupRatio
    rw [hSub, hFix]
    push_cast
    field_simp [hmQ]
    rfl
  · rintro ⟨mul, e, ht, rfl⟩
    let gC := eba2GroupOfTable ht
    let _ : Group (Eba2Carrier m) := gC
    let _ : Finite (Eba2Carrier m) := Finite.of_equiv (Fin m) (eba2CarrierEquiv m).symm
    refine ⟨Eba2Carrier m, gC, inferInstance, ?_, ?_⟩
    · rw [Nat.card_congr (eba2CarrierEquiv m), Nat.card_fin]
    · have ⟨hSub, hFix⟩ := eba2Burnside ht
      unfold eba2SubgroupRatio
      rw [hSub, hFix]
      push_cast
      field_simp [hmQ]
      rfl

private lemma eba2Prod_zero_one {α : Type} (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, f x = 0 ∨ f x = 1) :
    (s.prod f = 0 ∨ s.prod f = 1) ∧ (s.prod f = 1 ↔ ∀ x ∈ s, f x = 1) := by
  by_cases h : ∀ x ∈ s, f x = 1
  · have h1 : s.prod f = 1 := Finset.prod_eq_one h
    exact ⟨Or.inr h1, ⟨fun _ => h, fun _ => h1⟩⟩
  · push Not at h
    rcases h with ⟨x, hx, hne⟩
    have h0 : s.prod f = 0 := Finset.prod_eq_zero hx ((hf x hx).resolve_right hne)
    refine ⟨Or.inl h0, ⟨fun h1 => by omega, fun hall => (hne (hall x hx)).elim⟩⟩

private lemma eba2PassesThreshold_spec {m scale num : ℕ} (hm : 0 < m) (hscale : 0 < scale) :
    (eba2PassesThreshold m scale num = 0 ∨ eba2PassesThreshold m scale num = 1) ∧
    (eba2PassesThreshold m scale num = 1 ↔
      ∀ r ∈ eba2GroupRatiosAtOrder m, (num : ℚ) / (scale : ℚ) ≤ r) := by
  classical
  unfold eba2PassesThreshold
  have hInner : ∀ mul : Fin m → Fin m → Fin m,
      ((Finset.univ : Finset (Fin m)).prod (fun e =>
        if eba2GroupTable m mul e then
          if num * (m * (eba2SubgroupSubsets m mul e).card) ≤ scale * eba2FixedPairs m mul e
          then (1 : ℕ) else 0
        else 1) = 0 ∨
       (Finset.univ : Finset (Fin m)).prod (fun e =>
        if eba2GroupTable m mul e then
          if num * (m * (eba2SubgroupSubsets m mul e).card) ≤ scale * eba2FixedPairs m mul e
          then (1 : ℕ) else 0
        else 1) = 1) ∧
      ((Finset.univ : Finset (Fin m)).prod (fun e =>
        if eba2GroupTable m mul e then
          if num * (m * (eba2SubgroupSubsets m mul e).card) ≤ scale * eba2FixedPairs m mul e
          then (1 : ℕ) else 0
        else 1) = 1 ↔
        ∀ e : Fin m, eba2GroupTable m mul e →
          num * (m * (eba2SubgroupSubsets m mul e).card) ≤ scale * eba2FixedPairs m mul e) := by
    intro mul
    have hP := eba2Prod_zero_one (Finset.univ : Finset (Fin m))
      (fun e => if eba2GroupTable m mul e then
        if num * (m * (eba2SubgroupSubsets m mul e).card) ≤ scale * eba2FixedPairs m mul e
        then (1 : ℕ) else 0 else 1)
      (fun e _ => by split_ifs <;> simp)
    refine ⟨hP.1, hP.2.trans ?_⟩
    constructor
    · intro h e ht
      have he := h e (Finset.mem_univ e)
      rw [if_pos ht] at he
      by_contra hc
      rw [if_neg hc] at he
      omega
    · intro h e _
      split_ifs with ht hle
      · rfl
      · exact (hle (h e ht)).elim
      · rfl
  have hOuter := eba2Prod_zero_one (Finset.univ : Finset (Fin m → Fin m → Fin m))
    (fun mul => (Finset.univ : Finset (Fin m)).prod fun e =>
      if eba2GroupTable m mul e then
        if num * (m * (eba2SubgroupSubsets m mul e).card) ≤ scale * eba2FixedPairs m mul e
        then (1 : ℕ) else 0
      else 1)
    (fun mul _ => (hInner mul).1)
  refine ⟨hOuter.1, hOuter.2.trans ?_⟩
  rw [eba2Table_iff_group hm]
  constructor
  · intro h r hr
    rcases hr with ⟨mul, e, ht, rfl⟩
    have hle := ((hInner mul).2.1 (h mul (Finset.mem_univ mul))) e ht
    have ⟨hSub, _⟩ := eba2Burnside ht
    let _ : Group (Eba2Carrier m) := eba2GroupOfTable ht
    let _ : Finite (Eba2Carrier m) := Finite.of_equiv (Fin m) (eba2CarrierEquiv m).symm
    have hSubPos : 0 < (eba2SubgroupSubsets m mul e).card := by
      rw [hSub]; exact Nat.card_pos
    have hDenPos : (0 : ℚ) < ((m * (eba2SubgroupSubsets m mul e).card : ℕ) : ℚ) :=
      Nat.cast_pos.2 (Nat.mul_pos hm hSubPos)
    have hScalePos : (0 : ℚ) < (scale : ℚ) := Nat.cast_pos.2 hscale
    rw [div_le_div_iff₀ hScalePos hDenPos]
    have hle' : num * (m * (eba2SubgroupSubsets m mul e).card) ≤ eba2FixedPairs m mul e * scale := by
      linarith
    exact_mod_cast hle'
  · intro h mul _
    refine (hInner mul).2.2 fun e ht => ?_
    have hr := h _ ⟨mul, e, ht, rfl⟩
    have ⟨hSub, _⟩ := eba2Burnside ht
    let _ : Group (Eba2Carrier m) := eba2GroupOfTable ht
    let _ : Finite (Eba2Carrier m) := Finite.of_equiv (Fin m) (eba2CarrierEquiv m).symm
    have hSubPos : 0 < (eba2SubgroupSubsets m mul e).card := by
      rw [hSub]; exact Nat.card_pos
    have hDenPos : (0 : ℚ) < ((m * (eba2SubgroupSubsets m mul e).card : ℕ) : ℚ) :=
      Nat.cast_pos.2 (Nat.mul_pos hm hSubPos)
    have hScalePos : (0 : ℚ) < (scale : ℚ) := Nat.cast_pos.2 hscale
    rw [div_le_div_iff₀ hScalePos hDenPos] at hr
    have hr' : num * (m * (eba2SubgroupSubsets m mul e).card) ≤ eba2FixedPairs m mul e * scale := by
      exact_mod_cast hr
    linarith

private lemma eba2GroupRatios_finite_nonempty {m : ℕ} (hm : 0 < m) :
    (eba2GroupRatiosAtOrder m).Finite ∧ (eba2GroupRatiosAtOrder m).Nonempty := by
  constructor
  · rw [eba2Table_iff_group hm]
    have hSub : {r : ℚ | ∃ (mul : Fin m → Fin m → Fin m) (e : Fin m) (_ : eba2GroupTable m mul e),
        r = (eba2FixedPairs m mul e : ℚ) / ((m * (eba2SubgroupSubsets m mul e).card : ℕ) : ℚ)} ⊆
        Set.range (fun p : (Fin m → Fin m → Fin m) × Fin m =>
          (eba2FixedPairs m p.1 p.2 : ℚ) / ((m * (eba2SubgroupSubsets m p.1 p.2).card : ℕ) : ℚ)) := by
      rintro r ⟨mul, e, _, rfl⟩
      exact ⟨(mul, e), rfl⟩
    exact (Set.finite_range _).subset hSub
  · let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
    refine ⟨eba2SubgroupRatio (Multiplicative (ZMod m)) inferInstance,
      Multiplicative (ZMod m), inferInstance, inferInstance, ?_, rfl⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]

private lemma eba2Ratio_grid {m M : ℕ} (hm : 0 < m) (hmM : m ≤ M) {r : ℚ}
    (hr : r ∈ eba2GroupRatiosAtOrder m) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ Nat.factorial (M * 2 ^ M) ∧
      r = (a : ℚ) / (Nat.factorial (M * 2 ^ M) : ℚ) := by
  rw [eba2Table_iff_group hm] at hr
  rcases hr with ⟨mul, e, ht, rfl⟩
  let gC := eba2GroupOfTable ht
  let _ : Group (Eba2Carrier m) := gC
  let _ : Finite (Eba2Carrier m) := Finite.of_equiv (Fin m) (eba2CarrierEquiv m).symm
  have ⟨hSub, hFix⟩ := eba2Burnside ht
  have hSubPos : 0 < (eba2SubgroupSubsets m mul e).card := by
    rw [hSub]; exact Nat.card_pos
  have hSubLe : (eba2SubgroupSubsets m mul e).card ≤ 2 ^ m := by
    calc (eba2SubgroupSubsets m mul e).card
        ≤ (Finset.univ : Finset (Fin m)).powerset.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 ^ m := by simp
  have hDenPos : 0 < m * (eba2SubgroupSubsets m mul e).card := Nat.mul_pos hm hSubPos
  have hDenLe : m * (eba2SubgroupSubsets m mul e).card ≤ M * 2 ^ M := by
    exact Nat.mul_le_mul hmM (le_trans hSubLe (Nat.pow_le_pow_right (by omega) hmM))
  have hDvd : m * (eba2SubgroupSubsets m mul e).card ∣ Nat.factorial (M * 2 ^ M) :=
    Nat.dvd_factorial hDenPos hDenLe
  rcases hDvd with ⟨q, hq⟩
  have hOrbPos : 0 < Nat.card ↥(Set.range (eba2Conjugates (Eba2Carrier m) gC)) := by
    have : Nonempty ↥(Set.range (eba2Conjugates (Eba2Carrier m) gC)) :=
      ⟨⟨eba2Conjugates (Eba2Carrier m) gC ⊥, ⊥, rfl⟩⟩
    exact Nat.card_pos
  have hOrbLe : Nat.card ↥(Set.range (eba2Conjugates (Eba2Carrier m) gC)) ≤
      Nat.card (Subgroup (Eba2Carrier m)) :=
    Nat.card_le_card_of_surjective
      (Set.rangeFactorization (eba2Conjugates (Eba2Carrier m) gC))
      (fun ⟨_, y, hy⟩ => ⟨y, Subtype.ext hy⟩)
  have hFixPos : 0 < eba2FixedPairs m mul e := by
    rw [hFix]; exact Nat.mul_pos hOrbPos hm
  have hFixLe : eba2FixedPairs m mul e ≤ m * (eba2SubgroupSubsets m mul e).card := by
    rw [hFix, hSub, mul_comm]
    exact Nat.mul_le_mul_left m hOrbLe
  have hqPos : 0 < q := by
    by_contra h
    push Not at h
    have hq0 : q = 0 := Nat.le_zero.1 h
    rw [hq0, mul_zero] at hq
    exact Nat.ne_of_gt (Nat.factorial_pos _) hq
  refine ⟨eba2FixedPairs m mul e * q, Nat.mul_pos hFixPos hqPos, ?_, ?_⟩
  · rw [hq]
    exact Nat.mul_le_mul_right q hFixLe
  · have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hqPos)
    have hDenQ : ((m * (eba2SubgroupSubsets m mul e).card : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.ne_of_gt hDenPos)
    rw [hq]
    push_cast
    field_simp [hqQ, hDenQ]

private lemma eba2Sum_indicator {scale a : ℕ} (ha : a ≤ scale) :
    (Finset.range scale).sum (fun k => if k + 1 ≤ a then (1 : ℕ) else 0) = a := by
  have hEq : (Finset.range scale).filter (fun k => k + 1 ≤ a) = Finset.range a := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [Finset.sum_boole, hEq, Finset.card_range]
  simp

private lemma eba2SubgroupMinimum_isLeast {m : ℕ} (hm : 0 < m) :
    IsLeast (eba2GroupRatiosAtOrder m) (eba2SubgroupMinimum m) := by
  have ⟨hFin, hNE⟩ := eba2GroupRatios_finite_nonempty hm
  obtain ⟨r₀, hr₀⟩ := hFin.exists_minimal hNE
  have hLeast : IsLeast (eba2GroupRatiosAtOrder m) r₀ := by
    refine ⟨hr₀.1, fun r hr => ?_⟩
    by_contra hlt
    push Not at hlt
    exact (not_le_of_gt hlt) (hr₀.2 hr (le_of_lt hlt))
  obtain ⟨a, _, haLe, haEq⟩ := eba2Ratio_grid hm (le_refl m) hr₀.1
  have hScalePos : 0 < Nat.factorial (m * 2 ^ m) := Nat.factorial_pos _
  have hMinEq : eba2SubgroupMinimum m = r₀ := by
    dsimp only [eba2SubgroupMinimum]
    rw [haEq]
    congr 1
    norm_cast
    have hTerm : ∀ k ∈ Finset.range (Nat.factorial (m * 2 ^ m)),
        eba2PassesThreshold m (Nat.factorial (m * 2 ^ m)) (k + 1) =
          if k + 1 ≤ a then 1 else 0 := by
      intro k _
      have ⟨h01, h1⟩ := eba2PassesThreshold_spec (num := k + 1) hm hScalePos
      have hS : (0 : ℚ) < (Nat.factorial (m * 2 ^ m) : ℚ) := Nat.cast_pos.2 hScalePos
      split_ifs with hka
      · refine h1.2 fun r hr => ?_
        calc ((k + 1 : ℕ) : ℚ) / (Nat.factorial (m * 2 ^ m) : ℚ)
            ≤ (a : ℚ) / (Nat.factorial (m * 2 ^ m) : ℚ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hka) (le_of_lt hS)
          _ = r₀ := haEq.symm
          _ ≤ r := hLeast.2 hr
      · refine h01.resolve_right fun hEq1 => ?_
        have hle := h1.1 hEq1 r₀ hr₀.1
        rw [haEq, div_le_div_iff_of_pos_right hS] at hle
        exact hka (by exact_mod_cast hle)
    rw [Finset.sum_congr rfl hTerm, eba2Sum_indicator haLe]
  rwa [hMinEq]

private lemma eba2SectionMinimum_isLeast {p n : ℕ} (hp : Nat.Prime p) :
    IsLeast (eba2SectionMinimaAtOrder (p ^ n)) (eba2SectionMinimum p n) := by
  classical
  let U : Set ℚ := ⋃ i ∈ Finset.range (n + 1), eba2GroupRatiosAtOrder (p ^ i)
  have hUFin : U.Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun i _ => ?_
    exact (eba2GroupRatios_finite_nonempty (pow_pos hp.pos i)).1
  have hUNE : U.Nonempty := by
    obtain ⟨r, hr⟩ := (eba2GroupRatios_finite_nonempty (pow_pos hp.pos 0)).2
    exact ⟨r, Set.mem_biUnion (Finset.mem_range.2 (Nat.zero_lt_succ n)) hr⟩
  obtain ⟨r₁, hr₁⟩ := hUFin.exists_minimal hUNE
  have hULeast : IsLeast U r₁ := by
    refine ⟨hr₁.1, fun r hr => ?_⟩
    by_contra hlt
    push Not at hlt
    exact (not_le_of_gt hlt) (hr₁.2 hr (le_of_lt hlt))
  rcases Set.mem_iUnion₂.1 hr₁.1 with ⟨i₀, hi₀, hr₁_i₀⟩
  have hi₀_le : i₀ ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi₀)
  have hi₀_pos : 0 < p ^ i₀ := pow_pos hp.pos i₀
  have hi₀_pow_le : p ^ i₀ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hi₀_le
  obtain ⟨b, _, hbLe, hbEq⟩ := eba2Ratio_grid hi₀_pos hi₀_pow_le hr₁_i₀
  have hScalePos : 0 < Nat.factorial (p ^ n * 2 ^ (p ^ n)) := Nat.factorial_pos _
  have hMinEq : eba2SectionMinimum p n = r₁ := by
    dsimp only [eba2SectionMinimum]
    rw [hbEq]
    congr 1
    norm_cast
    have hTerm : ∀ k ∈ Finset.range (Nat.factorial (p ^ n * 2 ^ (p ^ n))),
        ((Finset.range (n + 1)).prod fun i =>
          eba2PassesThreshold (p ^ i) (Nat.factorial (p ^ n * 2 ^ (p ^ n))) (k + 1)) =
          if k + 1 ≤ b then 1 else 0 := by
      intro k _
      have hS : (0 : ℚ) < (Nat.factorial (p ^ n * 2 ^ (p ^ n)) : ℚ) := Nat.cast_pos.2 hScalePos
      split_ifs with hkb
      · refine Finset.prod_eq_one fun i hi => ?_
        refine (eba2PassesThreshold_spec (num := k + 1) (pow_pos hp.pos i) hScalePos).2.2 fun r hr => ?_
        calc ((k + 1 : ℕ) : ℚ) / (Nat.factorial (p ^ n * 2 ^ (p ^ n)) : ℚ)
            ≤ (b : ℚ) / (Nat.factorial (p ^ n * 2 ^ (p ^ n)) : ℚ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hkb) (le_of_lt hS)
          _ = r₁ := hbEq.symm
          _ ≤ r := hULeast.2 (Set.mem_biUnion hi hr)
      · refine Finset.prod_eq_zero hi₀ ?_
        have ⟨h01, h1⟩ := eba2PassesThreshold_spec (num := k + 1) hi₀_pos hScalePos
        refine h01.resolve_right fun hEq1 => ?_
        have hle := h1.1 hEq1 r₁ hr₁_i₀
        rw [hbEq, div_le_div_iff_of_pos_right hS] at hle
        exact hkb (by exact_mod_cast hle)
    rw [Finset.sum_congr rfl hTerm, eba2Sum_indicator hbLe]
  rw [hMinEq]
  have hSecSubU : ∀ (G : Type) (gG : Group G) (_ : Finite G),
      Nat.card G = p ^ n → eba2SectionRatios G gG ⊆ U := by
    intro G gG hFin hCardG r hr
    let _ : Group G := gG
    rcases hr with ⟨H, N, hN, rfl⟩
    let _ : N.Normal := hN
    have hDvd1 : Nat.card (H ⧸ N) ∣ Nat.card H := by
      rw [← Subgroup.index_mul_card N, mul_comm]
      have hIdx : Nat.card (H ⧸ N) = N.index := by
        rw [Subgroup.index_eq_card]
      rw [hIdx]
      exact dvd_mul_left _ _
    have hDvd2 : Nat.card H ∣ Nat.card G := Subgroup.card_subgroup_dvd_card H
    have hDvd : Nat.card (H ⧸ N) ∣ p ^ n := by
      rw [← hCardG]
      exact dvd_trans hDvd1 hDvd2
    rcases (Nat.dvd_prime_pow hp).1 hDvd with ⟨j, hj_le, hj_eq⟩
    refine Set.mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_of_le hj_le)) ?_
    exact ⟨H ⧸ N, inferInstance, inferInstance, hj_eq, rfl⟩
  refine ⟨?_, ?_⟩
  · rcases hr₁_i₀ with ⟨K, gK, hFinK, hCardK, rfl⟩
    let _ : Group K := gK
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let G := K × (Fin (n - i₀) → Multiplicative (ZMod p))
    have hCardG : Nat.card G = p ^ n := by
      rw [Nat.card_prod, hCardK, Nat.card_pi]
      have hZ : Nat.card (Multiplicative (ZMod p)) = p := by
        rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
      simp only [hZ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← pow_add, Nat.add_sub_of_le hi₀_le]
    refine ⟨G, inferInstance, inferInstance, hCardG, ?_, ?_⟩
    · let H : Subgroup G := Subgroup.prod ⊤ ⊥
      let N : Subgroup H := ⊥
      refine ⟨H, N, inferInstance, ?_⟩
      let eHK : H ≃* K :=
        { toFun := fun x => x.1.1
          invFun := fun k => ⟨(k, 1), ⟨trivial, rfl⟩⟩
          left_inv := fun ⟨⟨k, v⟩, ⟨_, hv⟩⟩ => by
            apply Subtype.ext
            exact Prod.ext rfl hv.symm
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
      let eQ : (H ⧸ N) ≃* K :=
        (QuotientGroup.quotientBot.trans eHK)
      exact eba2SubgroupRatio_eq_of_mulEquiv inferInstance gK eQ
    · intro r hr
      exact hULeast.2 (hSecSubU G inferInstance inferInstance hCardG hr)
  · rintro r ⟨G, gG, hFinG, hCardG, hLeastG⟩
    exact hULeast.2 (hSecSubU G gG hFinG hCardG hLeastG.1)

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  dsimp only
  intro p n hp _hn
  have hPassEq : ∀ m scale num : ℕ,
      (∏ mul : Fin m → Fin m → Fin m, ∏ e : Fin m,
        if (∀ x : Fin m, mul e x = x ∧ mul x e = x) ∧
           (∀ x y z : Fin m, mul (mul x y) z = mul x (mul y z)) ∧
           (∀ x : Fin m, ∃ y : Fin m, mul x y = e ∧ mul y x = e) then
          if num * (m * ((Finset.univ : Finset (Fin m)).powerset.filter fun S =>
              e ∈ S ∧ (∀ x y : Fin m, x ∈ S → y ∈ S → mul x y ∈ S) ∧
              (∀ x : Fin m, x ∈ S → ∃ y : Fin m, y ∈ S ∧ mul x y = e ∧ mul y x = e)).card) ≤
            scale * ((Finset.univ : Finset (Fin m)).sum fun g =>
              (((Finset.univ : Finset (Fin m)).powerset.filter fun S =>
                e ∈ S ∧ (∀ x y : Fin m, x ∈ S → y ∈ S → mul x y ∈ S) ∧
                (∀ x : Fin m, x ∈ S → ∃ y : Fin m, y ∈ S ∧ mul x y = e ∧ mul y x = e)).filter fun S =>
                ∀ x : Fin m, x ∈ S → ∃ y : Fin m, y ∈ S ∧ mul g x = mul y g).card)
          then (1 : ℕ) else 0
        else 1) = eba2PassesThreshold m scale num := by
    intro m scale num
    unfold eba2PassesThreshold eba2FixedPairs eba2SubgroupSubsets eba2GroupTable
    refine Finset.prod_congr rfl fun mul _ => Finset.prod_congr rfl fun e _ => ?_
    congr 1
  refine ⟨?_, ?_⟩
  · convert eba2SubgroupMinimum_isLeast (pow_pos hp.pos n) using 1
    · rfl
    · dsimp only [eba2SubgroupMinimum]
      congr 1
      norm_cast
      exact Finset.sum_congr rfl fun k _ => hPassEq (p ^ n) _ (k + 1)
  · convert eba2SectionMinimum_isLeast (n := n) hp using 1
    · rfl
    · dsimp only [eba2SectionMinimum]
      congr 1
      norm_cast
      exact Finset.sum_congr rfl fun k _ => Finset.prod_congr rfl fun i _ => hPassEq (p ^ i) _ (k + 1)
