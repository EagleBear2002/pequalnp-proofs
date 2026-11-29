import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_75807__k10

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]


def dom_63 : Nat := 0x7fffffffffffffff
def roots_63 : List Nat :=
  [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def decorated (pairs : List (Nat × Nat)) (w : Nat) : Nat × Nat × Nat :=
  (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)

noncomputable def liveSearch (dm target mp : Nat) : Nat → List (Nat × Nat × Nat) → Bool :=
  Nat.rec (motive := fun _ => List (Nat × Nat × Nat) → Bool)
    (fun ws => ws.any fun w => w.1 == target)
    (fun s ih ws => decide (ws.length ≤ s + 2) && coversD mp (s + 1) ws &&
      nextD_decor dm mp (s + 2 - ws.length) ws ih)

theorem liveSearch_complete {dm T : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true) :
    ∀ s ws, RunD dm (T &&& dm) s ws →
      liveSearch dm (T &&& dm) (maskP pairs.length) s (ws.map (decorated pairs)) = true := by
  have hleft : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    have hh := List.all_eq_true.mp hpairs p hp
    simp only [Bool.and_eq_true] at hh
    exact hh.1.1.1
  have hright : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    have hh := List.all_eq_true.mp hpairs p hp
    simp only [Bool.and_eq_true] at hh
    exact hh.1.1.2
  intro s
  induction s with
  | zero =>
    intro ws hw
    rw [zero_done hw rfl]
    simp [liveSearch, decorated]
  | succ s ih =>
    intro ws hw
    simp only [liveSearch, List.length_map, Bool.and_eq_true]
    refine ⟨⟨decide_eq_true (run_len hw), ?_⟩, ?_⟩
    · unfold decorated
      rw [coversD_eq, coversP_ok hd pairs hpairs hw]
    · unfold decorated
      rw [nextD_decor_eq hd pairs hleft hright]
      exact nextD_complete hw s rfl _ (List.Perm.refl _) _
        (fun zs hz => ih zs hz)

def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem roots_63_bits : ∀ r : Fin 64, roots_63.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem dom_63_lt : ∀ r : Fin 63, dom_63.testBit r.val = true := by decide +kernel
theorem lower_to_circuit6 (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (hncT : ¬ IsConst dom_63 T)
    (hlow : Lower dom_63 roots_63 T lb) :
    ∀ t : ℕ, HasCircuitSize 6 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = T &&& dom_63 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 63
    · rw [dom_63_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_63_bits ⟨r, by omega⟩] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt6 r)).trans (hT ⟨r, by omega⟩).symm)
    · have hd : dom_63.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h63 : dom_63 < 2 ^ 63 := by decide
        exact lt_of_lt_of_le h63 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = T &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega


def inputWires : List Nat := roots_63.map (· &&& dom_63)

theorem lowerFromRuns6 (T bound : Nat) (pairs : List (Nat × Nat))
    (nonconstant : ¬ IsConst dom_63 T)
    (pairsCorrect : pairs.all (fun p => dom_63.testBit p.1 && dom_63.testBit p.2 &&
       !(T &&& dom_63).testBit p.1 && (T &&& dom_63).testBit p.2) = true)
    (requiresAll : ∀ zs ∈ inputWires.sublists, zs ≠ inputWires →
      unorientedCov pairs zs = false)
    (exhausted : ∀ k, 5 ≤ k → k ≤ bound →
      liveSearch dom_63 (T &&& dom_63) (maskP pairs.length) k (inputWires.map (decorated pairs)) =
        false) :
    Lower dom_63 roots_63 T (bound + 1) := by
  intro p bank reach value
  by_contra! small
  obtain ⟨k, ws, hk, unique, subset, run⟩ :=
    reach_to_run (by decide +kernel : dom_63 &&& mask256 = dom_63) nonconstant reach value
  have hperm : ∃ zs, zs.Sublist inputWires ∧ ws.Perm zs := by
    refine ⟨inputWires.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup unique
      (List.Nodup.filter _ (by decide +kernel : inputWires.Nodup))).2 ?_
    intro x
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨subset x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, sub, perm⟩ := hperm
  have run' := Run.perm perm run
  by_cases full : zs = inputWires
  · subst zs
    have allInputs := run_len run'
    change 6 ≤ k + 1 at allInputs
    have actual := liveSearch_complete (by decide) pairs pairsCorrect k inputWires run'
    rw [exhausted k (by omega) (by omega)] at actual
    contradiction
  · have actual := unorientedCov_ok (by decide) pairs pairsCorrect run'
    rw [requiresAll zs (List.mem_sublists.mpr sub) full] at actual
    contradiction

theorem lowerFromReplay6 (f : (Fin 6 → Bool) → Bool) (T bound : Nat) (pairs : List (Nat × Nat))
    (table : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (nonconstant : ¬ IsConst dom_63 T)
    (pairsCorrect : pairs.all (fun p => dom_63.testBit p.1 && dom_63.testBit p.2 &&
       !(T &&& dom_63).testBit p.1 && (T &&& dom_63).testBit p.2) = true)
    (requiresAll : ∀ zs ∈ inputWires.sublists, zs ≠ inputWires →
      unorientedCov pairs zs = false)
    (exhausted : ∀ k, 5 ≤ k → k ≤ bound →
      liveSearch dom_63 (T &&& dom_63) (maskP pairs.length) k (inputWires.map (decorated pairs)) =
        false) :
    ∀ t : Nat, HasCircuitSize 6 f t → bound + 1 ≤ t :=
  lower_to_circuit6 f T (bound + 1) table nonconstant
    (lowerFromRuns6 T bound pairs nonconstant pairsCorrect requiresAll exhausted)



def targetTable : Nat := 16755827684168738944
def targetFunction (x : Fin 6 → Bool) : Bool := targetTable.testBit (tableIndex x)

def testPairs : List (Nat × Nat) := [(46, 7), (17, 19), (60, 61), (58, 62), (3, 11), (30, 62), (37, 39), (9, 13),
 (18, 19), (46, 62), (54, 62), (58, 43), (57, 11), (3, 19), (12, 13), (21, 29),
 (60, 62), (35, 7), (54, 51), (42, 11), (5, 7), (37, 45), (30, 13), (57, 45),
 (38, 39), (9, 11), (53, 19), (54, 7), (53, 13), (25, 29), (30, 19), (46, 13),
 (35, 39), (57, 59), (58, 27), (10, 11), (25, 19), (21, 7), (30, 31), (22, 7),
 (53, 23), (35, 11), (57, 29), (58, 51), (35, 51), (46, 11), (54, 23), (30, 29),
 (53, 51), (57, 43), (60, 13), (14, 7), (41, 11), (41, 45), (46, 45), (50, 51),
 (3, 7), (3, 13), (3, 43), (5, 13)]

private theorem tableCorrect : ∀ r : Fin 64,
    targetTable.testBit r.val = targetFunction (pt6 r.val) := by decide +kernel

private theorem pairCorrect :
    testPairs.all (fun p => dom_63.testBit p.1 && dom_63.testBit p.2 &&
      !(targetTable &&& dom_63).testBit p.1 && (targetTable &&& dom_63).testBit p.2) = true := by
  decide +kernel

private theorem properExcluded :
    ∀ zs ∈ inputWires.sublists, zs ≠ inputWires → unorientedCov testPairs zs = false := by
  decide +kernel

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

noncomputable def fastTail (dm target mp : Nat) : Nat → List (Nat × Nat × Nat) → Bool :=
  Nat.rec (motive := fun _ => List (Nat × Nat × Nat) → Bool)
    (fun ws => nextD_decor dm mp (2 - ws.length) ws (fun zs => zs.any fun w => w.1 == target))
    (fun s ih ws => nextD_cov dm mp (s + 1) (s + 3 - ws.length) ws
      (fun zs => decide (zs.length ≤ s + 2) && ih zs))

noncomputable def fastLive (dm target mp : Nat) : Nat → List (Nat × Nat × Nat) → Bool
  | 0, ws => ws.any fun w => w.1 == target
  | s+1, ws => decide (ws.length ≤ s + 2) && coversD mp (s + 1) ws && fastTail dm target mp s ws

theorem fastLive_eq (dm target mp : Nat) (s : Nat) (ws : List (Nat × Nat × Nat)) :
    fastLive dm target mp s ws = liveSearch dm target mp s ws := by
  induction s generalizing ws with
  | zero => rfl
  | succ s ih =>
    cases s with
    | zero => rfl
    | succ s =>
      change (decide (ws.length ≤ s + 3) && coversD mp (s + 2) ws &&
        nextD_cov dm mp (s + 1) (s + 3 - ws.length) ws
          (fun zs => decide (zs.length ≤ s + 2) && fastTail dm target mp s zs)) =
        (decide (ws.length ≤ s + 3) && coversD mp (s + 2) ws &&
          nextD_decor dm mp (s + 3 - ws.length) ws (liveSearch dm target mp (s + 1)))
      rw [nextD_cov_eq]
      have hh : (fun zs => coversD mp (s + 1) zs &&
          (decide (zs.length ≤ s + 2) && fastTail dm target mp s zs)) =
          liveSearch dm target mp (s + 1) := by
        funext zs
        rw [← ih zs]
        simp only [fastLive, Bool.and_assoc, Bool.and_left_comm]
      rw [hh]


set_option maxRecDepth 10000 in
private def cutHashPages : Nat → Nat → Nat
  | 0, 0 => 0x1aba32d018ac79e01712700016032ff015315c101498dda014603ba0121e7ae011e27ad010bfbd900f65f5d00f304a000f1d39800de8aae00d1acb200c69e7d00c0c49400bda69800b8489c00b7562900861ba9007ce272007b1c700079c1c3007629170075d02b006bfb4e0063cc400040ad270030d1db001e64db000b0abc
  | 0, 1 => 0x284621c027df0be0278c163027016c2026f9d44026e2d15026e2d15026a1796025ca023025a82a40258045e024dc441024b9852024907fd0235f62502323e8b022e19b802210a910212ab30020999d00201a9d201f2269501e9d70e01e613ff01dd369401da48f001d4dbf601cd311f01c9facc01c0f38301b6763a01b27707
  | 0, 2 => 0x39b3256038d3b9b03882d37037e4f3e036bb4f1036a1f4503684ec2036727e103620f1703522199034ef18c0349eadc032ab82103201bcb031e57920309f57403053d0f02e9c5ac02d2c31202cf3b9c02cd5a1802cbd27702c9a8aa02c8056d02c6c1fc02bee33102b173a702a5169b029f9386029a217d02900b5a02897ac0
  | 0, 3 => 0x4da298504c5b33204c41e5104a41b23049b86930490fead0485864504783d4d04780b720468224b0465ab40045b00540440e83b042c263e04258b4d042047bf041da8960419005b040ba6980406080304046cff04033d1503f82d8803f14f7e03eca74303d5dc0603cb892f03c9884303b0c4e403a9a7cf03a03931039e6397
  | 0, 4 => 0x5e1002805e0869e05d4256f05d199ea05c9124705c7e96105c4fb8205c3ea1205b2700f05b02a9f05a81aad05a809b1059c28f10596b0860583ec7b05764d9f056e7858056dc4ea056871e6055e1ec30558aaca0558a12f055897b705530c6c0530c3d6052ef0ed051df692051ca92d051bdace04fc90fc04f30e4804eef30f
  | 0, 5 => 0x749809a0731320b071e8b08071880ad06ec83df06bf56b106ad90e006a375bc06a1a7bc068decc906859fea066dadd3066cd30d066b8b9a06682386065e24c20656d20706530c060652a493064fa286064f1d1d0647838706438b8f0641fde406404c2706338dc2062a7085060fb8ca060ed43f05fd0e4f05fc238605f24a65
  | 0, 6 => 0x851f21e084ddabf0848dec708322c77083218d0083059b40828b893081af5900819acfb0816f9de0816808c0804838d07ed257707daa3d807d7b84307d7140207d4a29b07d2023907d1a18107c6cb0f07ba5ab807ba3cc407b889a207ab662607aaf768079dd41e078cbb9e077f43340764d9e207578ded07532e67074f2856
  | 0, 7 => 0x9b19a7909906f67098e2f27098ca7310987d0ce096c10ee095eef4c095bbd910943291d092f93800906ec4909056caf0901e5390900c47408f93ee108f3062108efde8408d5eaac08cbb2a808c5f6af08b8729208b7179708b6265c08a22ec1089d2a5a089c280f089ab48508859e4708802af30870ea6008694bec08538bb3
  | 0, 8 => 0xac420470ab1cfd60ab0ab670aad4a330aace3520aa903780a8b5eca0a89a4d20a713f110a6f0c0d0a6cbf350a6cba650a6c54d60a6b92950a62cea40a5a85610a55d2f70a53b8bc0a45802c0a369e120a290c070a1cbc5e0a0817670a03bbdf0a00604809ea16fb09dfbdff09dcf7fa09d8adc309d2770e09d1b01c09b46166
  | 0, 9 => 0xc0199ee0bf852410be9079e0bdf788c0bda30580bd6a9290bc703490bbd16040bb733300bb2df3b0ba717010b93bf3d0b87df520b7017750b65b58e0b5f5b060b5ae3ee0b55f1e50b45e0fe0b43947c0b39a0e80b206f000b205d570b1be3a30b1abbf60b1535b00b0de51e0b076ecd0af864dd0adcb2680ad65c200ac7a7bd
  | 0, 10 => 0xcdc64ea0ccfae980cce96c30cc46e700cc212000cc212000cb115600caed3210cab68dc0ca92ef70ca611c10ca28c630c9474df0c9182ce0c8d92a90c872e340c8266940c78aa7c0c7583890c69ba700c677dbe0c6360cc0c605b410c59e2540c55a1c40c46444e0c3c59c60c35a7ba0c1cd1ea0c1569f70c0ef3190c022c8c
  | 0, 11 => 0xe0a282a0e0819dc0e06a06f0df0efb90def33370ddf815e0dd9a7b90dd3010f0dc9ad180dbdf5da0db5c7a50db552470daa7f230daa28cf0d98fde80d7ffbfb0d79d91b0d72c9f70d6e72350d6230dc0d3ea3f70d3bd3d90d3751580d31f0e60d2ea1400d28f06b0d1dcfbe0d0ef1d00d0bc0540cfb62ce0cf65bee0ce5b9bc
  | 0, 12 => 0xf72afac0f5bd4770f58ab100f47396b0f45b8a50f3286730f306ce10f2b53680f0ed8160f06b7e90f03fdf00f027e5e0f01b48f0effb5cd0efc88270ef72b070eeba1460eda7fcf0eb496c70eae459c0e98a3360e8cec200e8c71a10e74edd40e6f16930e5b25a00e55310b0e4923b90e405c870e3f111b0e257bb00e22a7a0
  | 0, 13 => 0x1063277210616c6d105c45a4104a333f1042fff71040bb8a103e9728103b1414102de1361027491610170bbd10148ba91000457d0ffc57ab0fe82e5b0fe708f90fdf33780fd6c7c50fd16bc00fcd70be0fc623650fc20c240fc05d980fbafeef0faf9a5f0faf8cbd0fae30190f9182340f8276b40f81779c0f774d820f731e2f
  | 0, 14 => 0x11b651bf11a462d8119a846b1198070b118d66e311509609113fe263113663d8112d5fd7112bc8e71128d932111547d2110fd32a10ffa56510fa754e10ea614710d36d9910cbcd9b10c7754410addc4f10acdf9210a5b4e3109e18a6109d6913109afc5d108c6a0b108745d010795ee2107542fd1073b741106895c11064165c
  | 0, 15 => 0x12f475e012e5839b12e0821112d5e8ee12d1b4e112abed8b12a8c55412a802271293319412878a3c12860a8a1285afa6127f5b82127afcec125f6f57125efec9124a138812448e49123acfe7123153a8122668101222ee4a12205d72120f40e312072b6411ec564211e9aa0911dab3da11d1bc0e11d1917611d041fe11bccdef
  | 1, 0 => 0x13cfe01e13bba11213b729f513b7017e13b22e5213b14beb13a414f4139317ae13906dbf138f73cd138b83b3138883481388334e13832e3313738287136e17e8136a156613631ab5135ced2c135cb9e413544f431338740913349219133456f0132d1332132c97b9132b6a2b130bfa6c13081bb913072f57130367bb12ff377c
  | 1, 1 => 0x14cfec1914bbbcea14bba7a614af607314ae456714ac3e7514ac284b14aab45714a698c214a3586314a1c3c7149920cc14905b1c148af08b1476db7d14704feb146f8a9a145900b11455881b1442f1f51442aaf914361914142a7614142707141426ee9e141e30321411fc8c1404fb93140141a113f8868f13f4444113e4cbeb
  | 1, 2 => 0x160d70e9160517b41601288715f1b8e515e4f1fe15c46fca15b6cd2615aed37515aa2b3a1593c3971582684b1577e34b1570d00d1561fefc155a2a0515486c3e1543e5761531cbc3152937e6151d51b71511a73e1509b9d7150616cd150325b014fe435414f9da5014f1921f14ed131814e4928214e1ba6514dba4fd14d7805b
  | 1, 3 => 0x170f97211701c6f517009ff016fa4bc216f6d84216ec97f116dbadd016d5bd1916d3130c16cd4dcf16b0419b16af778a16a98d6216a9852916a2adc116a0f4b7169f8e351696cbca16953d1a168f80be168f63a71673b8b4166dbed21665d35716529a0316514778164c2490164b24cc163babe716368fab1617bd7c160ece2c
  | 1, 4 => 0x18a43fd31895c2b6188bd90d188939e41885b26e188491a9187c1fd11873abb9184ce59f1849c3e4184752a118402e781821eacb181fff1317f8cce917c062fb17bcd55617aa07b31790d195178b8aae177620b2176f0eca176da798175390921734981d1731d0ca1728c63517273e511723abc5171b40fd171a601117102da4
  | 1, 5 => 0x19f4e67619f2828019f23aae19dac44e19d45b2219cc5bb219b86a5319b1da3319a19f9a19970d8c198246ef196b20c2195a845d193b5dba192e010319284aa819243b0e191d3776191987e31908c1d5190249cc18f95f8318e3ce9b18df8ac618d28bfe18d13e2e18cd9c3b18cb003918b63faa18b5358e18a997f718a94766
  | 1, 6 => 0x1afd98d81aefce781ada12751ad93f211ad8645b1ac900861ac1a7681abeec3a1ab0918b1aaa1b6e1aa8a7b61a96cd521a8f950f1a8f72301a8d8e641a8b79d61a7a3e6a1a7488f31a68f3101a5c79d71a59796c1a4750dc1a3f370f1a3b30b71a3972f41a36e1121a35a20a1a22c78c1a1d3e981a094ad31a0927da1a04c5a3
  | 1, 7 => 0x1c17ed901c12ec1c1c0457931bfc77b11bf4972c1bead4821be6c4d21be431d41bdfc3ce1bd680651bd18c6d1bcaa7b91bbd3dd71bb8fe501ba2eeac1b93ae181b8e0aa61b8dc9b11b8bfc5a1b8919b51b87b08d1b7e4f511b659c031b5e42d41b4883231b3c54fb1b3b00651b34b9621b18f1251b0d86821b07a1d81afe2d1a
  | 1, 8 => 0x1d2ad2cb1d1c646e1d1b45d31d1315391d0dc00f1d0695031d055c451d00b8e31cfc13021cf626161cf12f951ce75f861ce693b41cde71211cd7da871ccc90bb1cc852ac1cbf4f0f1cba06da1cb2b46f1cacd6b21caa58f71ca94f5c1ca2d4f51c9beb021c8211da1c63751b1c5b4a751c594f0a1c4ee68b1c3865ab1c265998
  | 1, 9 => 0x1dfd5c4f1dfb4ba21dfb26ac1df78f641de1a7711de0bf091de023111dcd17e11dc8771c1dc671fe1dc5dca61dbe5b4b1dbcefcf1dbb5e651db46dca1db418871da66ce21da20e7a1d995a5b1d95f9c71d9403451d8d8db01d8002271d7bd2eb1d774cf61d71ed921d6f429c1d5deecb1d45f6961d44b0931d380e471d2f36fe
  | 1, 10 => 0x1ef845ca1ee967ec1eddefed1ed9ead11ed872251ecfced61ece5ff21ec4c4ec1ec2c2581eba3d731eb812141eb1777f1eadae851e9e568a1e9e52c91e9b71271e98638b1e92a76c1e7b9b1e1e7901cb1e6025771e5d371b1e5c58ff1e49bcb01e34db451e2a99821e224b321e1ce36d1e10b9551e0c3e941e02c6ee1dfdf9b2
  | 1, 11 => 0x2055f1022052c6d02051a17a204c22772039422a2019a1a020103740200cab09200a716c1fe830901fe58e291fb099141fb099141faf25ca1f8c6b681f8beea51f89be651f7abe0f1f74aa8a1f67cae71f60d92c1f5c148f1f47c8be1f47b68b1f2a0cdb1f29cb791f23f79f1f1daae01f1874a01f08570c1f0643e91ef92c41
  | 1, 12 => 0x2161ed3c215e5fb62151acbf214423e3213b3fe6213628632124930d2121f892211e0d99211ca6ae21156f2c20fa83fa20e0b82420d937ae20d58db920c51d3020c31d5520c1331220bf06b020ba3c4320b6f0d320b30fc72086a18a208471cd2082a648207e2244206ec3f6206b7d082069168620673026205b64d7205a245c
  | 1, 13 => 0x22caf0f722b28a7022a52b3b229787ec2291bcd222881470227838462275b9782275b978226f071c225c91ec224e1bc3222d7cd82229043222279a8222183c0f2214b77c22098e262200824621f921c721f831ba21ebe5ad21dc52f521cdc22a21aa35452184d615217ce28721767f06216d773e2167fe64216574b221639f6f
  | 1, 14 => 0x23c2ef2223bb87b823b9f9ae23b6ff9123b533fc23af5e2223a84ca923a62a78239c414b2396721e2383cd882371adea2360d342235fe4f8235289482351e73f2345aab1232bbe8e232915712325af442319636b2314199c231299302304348423040e372301966322f74fbc22f3155022ef3b0322ebac6522dc2a0622cfc36c
  | 1, 15 => 0x250201f524fe91e224f4e5d124e5569224e54a2d24e1cf1c24d2995224ce527324c8e4b624bdefc324bd4dd824b57f0724a823772494a9d52493a8cd2483267f2473d482246b706f245b6bc824599c642458125624575c082456766b244db11a24365d7924347fa02424457d23ffac5323f6121b23e533db23e2ded023d17749
  | 2, 0 => 0x25cef20125c24eef25bc2eac25b3fce225b0431025a1ec45259eb81a259ac40925929b612592925525901b35258d165f25898ee92583afd22576a4022569b2d82565b85825654caf25555a882553b409254ff398254c8862254a75f0253cbae825353fd3252667ca2522c0f525209eac2513ea56250738e5250732ad2502dc47
  | 2, 1 => 0x26fef20e26fabc1f26f8376b26ec48b626e63b3826e318d226da1f2826da1b4d26cdd81c26ca901726c1efbd26b816bb26b59dff269aebb826974d4e26930d232691d6ea267f855726719fec267102122659e1b326454287263f6cc22634cb6026254f31261660a2260662652605cdcf2602771a25f9437025d79b3825cf8f7a
  | 2, 2 => 0x28558153283c17a32829b23e2825e3412823f855281a58c7280fa6422806b5672800df1627ff9ea227fb051b27f8647227ef106527e63fe027df5e6a27de769d27d7088327bfe0912787ef78278702ee278405eb278259eb27812c212777f01127629e1b2749ed6427376a06273066a92724686f2722b85e271acb2b2717adfc
  | 2, 3 => 0x295d89272958557a2946151a293da65d2937c3f02935b7b7291f11e7291afc2d2917e3f8290e1019290a9c382905b64a28eba8e728e9aad628d957fa28d3947f28d0ed6828cca28d28bb9c6228b2b12428ad3b3a28ac941028985de428931a76288e8439288ad8222883c8f628807937286e21e128630502285e78ae285a12a1
  | 2, 4 => 0x2a768ece2a6a40e92a5597152a54e2912a4f61902a49b20c2a2af7542a18c87d2a15bc882a0f8f222a0c9aca2a04d6982a046b7e29f5b17c29eb6b4b29e6de4c29dde02e29dc615b29d47fbf29cdfd5a29cdb8f029bfd3b729bdd84629ba589e29ad202a29a778cf2998307b29974f1a299024fe298fd2bc297a09502965e714
  | 2, 5 => 0x2bae7bfe2ba558742b983dfd2b6e25302b67ff092b585dcd2b5043202b4b7a3c2b42e0562b41d8232b40bfd72b389ab12b2fd1e52b26f53d2b247da92b11984b2b0c8e082b00ce682affb5672af4fa4f2ad671bd2acb7bc82ac2a0832ab6d4482aae62112aad18432aa2bda02aa1d13e2a93d35f2a8e7aa72a8890622a81fa4f
  | 2, 6 => 0x2d36153f2d3064022d1f17602d1d76712d0d00902d07cda32cf558a12cee55772ce763a02ce5a3f62ce199532cbcc80c2ca9fdc12c9ff93d2c9dbf282c90a73f2c90987f2c8e254d2c718cf72c6f2ea82c48a7682c45d5082c0ea4e82c0a122d2bf8c1d62bf6a48e2bf67bb32be863032be3c30d2bc1ef8b2bb74c242bb6e774
  | 2, 7 => 0x2e4208be2e32c06a2e2e8fef2e2942a42e23fba12e23b31c2e02d50e2e0209a12dea053b2de6e5472de084a52ddf64f12ddcc5e82ddb731f2dd93e722dd3cb982dbe15e12dbbda362db3c34c2db0c5872da3ee662d9e84be2d94ec662d8694232d7edf1d2d77a8142d71d8ff2d6b80802d5ee49c2d5082c72d4f10672d40962a
  | 2, 8 => 0x2f4c923f2f4c65ec2f43a3c22f412bab2f34a81a2f3407d72f21eb642f1dcf652f1311672f06be4c2f05ac4b2eefbe132ee73bf92ee086ad2ed5ea572ece80022ecc2ad92ebad96c2eb87b712eae0dd52eac8f752e9104f12e850a282e84d1942e81a1032e7e198d2e6e7d4b2e5e68d22e57f0032e5421972e4dda022e4b49ab
  | 2, 9 => 0x304ac4fb3042d3e530421db9303f3a7130372b843027b3ad301df0d73011ee2030111b7a3010cee0300afd85300342ad2ff95aff2ff3773c2fe6924c2fe11ecb2fdbb7742fd03e8d2fcfefac2fc7c3d42fc0feda2fb76a172fb414712fa8bed12fa396942f91d8cd2f8a9c2e2f6d485e2f6681782f624e0d2f5258152f4da5ca
  | 2, 10 => 0x3189f3fb3188b2733187d82d3183b0d531805b34317e04ac3163cca031493e8f3149230731307a8c31220b4131199ab53113ed4f31112b6b310e7956310e66433108a34a30fea79c30f6b1d330ec070630df1fee30d73fe930cd8bda30ba77d930b2a40a30a7a56130976ec83096e845309543c2307ecd9530601d86305fc3cb
  | 2, 11 => 0x325e888e325c0156325188a1324ceb40323cb0df32384bc13229db973226b09632215a26321b880e3218536e321238ee320c7b2a320c13d73204eba93203abb231f96c0631e8947b31e7643931e1345a31d8f99d31d76d2731cd078f31c9801931bed5c731ab75af31a8d1d931a6034431a2640a319a283b3193365b3190b9a0
  | 2, 12 => 0x3384914e3383798833700b50336cf912335f1b71335e7eed335aa5f1334c6ce7334b637d3346bc5733450dbd33449edb3330563a332c19de332b94e03322a0c13315966b32ffc0c632f80cf132f7834d32e4931932d104fd32c8c86932c87fb332c4372232c0985132b54dfe32962ad0328cd9df327e9fcd327b458c327182c6
  | 2, 13 => 0x3453248c344d9ba23449d4573447fc4d3446bf2c34450af93431d1c13428f0c7342125953415c841341519eb3411c4013408b80633fad37633f9b0e533f06b2e33f00d8433e7474633dd3ba633d23c4833cbad9c33b5573133a2f40333a223be339f6fcb339e3460339be8553399982a339743c5339241e53391cfa133881a7a
  | 2, 14 => 0x358d89e0357f5b48357f2521356115db35608cf635501e3c354b846935363a0f3534a1b9352fd7fb352bf1e43529f9183522822135021928350052c734fe2e0134eee33c34e919e434e191cd34d3021a34ce98a834bcc0cc34b5bf0b34b17ac93490a89134903ad2348c81213486a97c347b9a89346fb309346fb2e2345d040e
  | 2, 15 => 0x3678bb2e36761bd136696f9336681f4d3662cef1365fd4b9365e15fa365b8ffb36560712364e8bac364157ac363c48b2363b21de363274c53630aa01362d425e362a0e8a361d8863361d5d21361d5c103618949b36182baa3615222a3610d98135efcc2235dad4c035d7364035bb77d535bb4b8635b8989535b62ed435b105e1
  | 3, 0 => 0x374cde93374cb51b374b19a337495a093746f7ca3744b4c23743aa6937427cb4372b1ce6371e15e1371173e0370e6a6037092c4936fad65236f59b9b36e5681836d1ca0b36d0fd6436c13b7b36bd536036b7473336b57f5036ae332d36a9467236a5327036a4d37b369d17cc369bc343369bc3433689e2bf3679eed33679b4f5
  | 3, 1 => 0x38883396388027d8387b000b3875935338752d023873b419386e022c386d797c3866e3ec3863df05386281053860a5c3385d21d2385b1a7c38543df8383db1be3806d2cb3805f62737eec27837e4d84237e4b5f537d66df337d52b3b37d1f82137c4c1a537b53aac37ac9ca537a74cf0376a0d1537668579375b28403758623b
  | 3, 2 => 0x39bfb68c39bc6efb39aec48939aeb88139aca7ed39a3c3d739963a9539826b71397f7ba4397b23693977d893396b96313968caae3959e0bf394a658b3934bd3a391f43a5390722483906211f3905557e38f9066238f315e338e3721d38e11fcf38d9742d38c6453238c1739238bbdf1638ac31ea38a6684b389bd9413896902d
  | 3, 3 => 0x3b75c0b13b655b493b63fea53b612f863b4dd4ab3b4b10653b483da53b3ab4a93b3830833b2d810b3b1443063af639593ae204dc3ad8934a3ab84cea3aad576b3a904e5b3a8701563a803d463a7d00de3a71c62f3a71a2fd3a6eb7bf3a6338093a3c6a6d3a35e4073a2c7fa13a10f42c39ee0e1e39d6190539c7e28c39c3d2af
  | 3, 4 => 0x3c86c5b23c85f1793c73f2003c6f78f03c69712b3c5c9acd3c560d613c55ea103c4e10053c4aefb83c41e32b3c4195cb3c3d80ad3c3cbe0a3c39b5a73c173dfa3be3c0863bddb0973bcdd4173bbf39673bbef0e23bb31eca3bb08d393ba4a1323ba35bd43b9acbe83b93190b3b8e55753b86c7363b7ccadb3b78738a3b77e81c
  | 3, 5 => 0x3dbc6ea33db891d73db8443f3da780513da575863da3413d3d905d8f3d84cb623d7b27393d79f8eb3d79a1673d6d63333d664bf53d5cfe493d5b82af3d4d6cc13d3e61d93d330baf3d27bb9b3d27529f3d20b9cf3d18b99b3cf23f413cee88703cec60833ce518f13cd8b0d03ccb90ab3cc94f4a3cc5a3ef3cc556703ca3f2a9
  | 3, 6 => 0x3ec028d73eb941b43eb0af713eaecb7b3ea45d283e9e725d3e96509d3e8a2f313e7fc2443e7c190b3e7b20703e7a8a7f3e75f0713e5a9a183e40110d3e2946903e25e9ec3e1d74253e01d3cf3dffe8593dff282c3dfa67df3dfa007b3deab9233de9fb623de722343de400023dd3546d3dcd373b3dc99ac43dc4d8173dbced7e
  | 3, 7 => 0x3ff2d8f63fe239e23fdcbd2a3fdc7c4e3fc8896c3fb932c73fb622e93fad1d6e3fa646433fa62be13f8388133f7d29993f781f563f76f6683f674e6c3f6627343f62e89e3f540bc23f4db5983f4ce4c93f4c48d63f4b56bd3f48e63a3f405f223f3c30cc3f3bdc753f28f2e23f169d743f0ea7e23f075c523ef45de73ecc004a
  | 3, 8 => 0x40f8304340f4141740dd1e4540bc27a940b20c1f40a13cfd409788f14095c74040952023409096da407ed1fc407d28dd40783f4b4071abe74062c34840620d01405ba9124058c3b0405385ce40515e9e40442aa44037f62e402ec8d04027dc454022dd72401f9905401d37324019b5f1400d5347400b56a73ff96baa3ff679e4
  | 3, 9 => 0x41da994441d711ce41c6911641c549c341bc159941bae64041b3cfa641af19f341a015f24193da34418a4df0416e06cb4169a12241611a8b41611a27415b495e414e7e1c41445b60413ed2c6413c54db413b23ec412a250d41142e7341142e7341122025410c7fa8410b238d41024def4101e9bc40ffc00340fc388d40f8b3fa
  | 3, 10 => 0x429c013b429963a042926cc3428b5cad427b50824277e7de42771336426d0a884267c4834265fab1425e059e425bbab8425a7e2842570bfe424857364244cfc04240e81b4238946b4229a72f422784494222a06742148b0d420ff0074208448442007db4420003ba41fd33a641f9a6b141f1f3db41edab6b41dfa0d541dcda77
  | 3, 11 => 0x43c2b8c243b59ef643b5597443af2c6043ae9b7543ace13443acbcf943a6570c439f992543916bdd436b811343641d02434a6b0e43463f064344e824433d98e2433b9b164338e75c431a59f743184b13430e7c84430dea1b430741574305143f42fe0fbe42db729b42da0e9942d12eff42b5c1f442ad360442a7e56742a45df1
  | 3, 12 => 0x44b4d59d44b3b79444b2322d44a9113f449b516c44999d27448d0661447cacc844768ed344768ed34472fdd0445f46c34458f5984455c186445265dd44517f784451275a44463d014431ba974431794a442e263344285e7a44184a66440f8f7843ff67be43f520cf43f35e4543eb356343e89eb043d5bf4143c498b443c383be
  | 3, 13 => 0x45b9917c45b8e82645b693b5458df4994581ab23457b51c3455e987a454cb4f6454b469645413c744540343c4536710945199bbf451469874513f7c6451052e9450c3bd644ff6c8644fa5aa944f856ea44f5e76244f12c4644ebcd9444e965a444dd3fee44d921e844ce5f9d44cbaed444bd44bd44ba538d44ba074444b68949
  | 3, 14 => 0x46956ce5468f2f89468d2006468ce0014687190d467f03d7467a44c3467691f3465425c94653d988464db4764638de734637a497463525ce4631a9eb4630a9a8462be1e346230ab2461463274605787745fec7a945fb08b645f9e90645f10c2a45eda32845ebec8245de5c7245d339a745cf697d45c16be445bfe96c45ba7c76
  | 3, 15 => 0x47d9201c47d385f047d3690247cfe18c47c9aa1e47b93f9547b8893547b09f0b47a166a0476cece147663aad475fcc17474fdfcd472c0ceb4728d6f54727a65347266ae4471812de470daebc47028cd846f9f38f46f332ea46e5555446ca61ce46c6e25e46c35ae846c23a2346be0acc46b107db46a552f046a51ca946a3dd0f
  | 4, 0 => 0x4931ace4492fede74927910c491e58ed490e64aa490785f948fcf0f048fc39df48deb11048b26bc948abcd5248a6ab6a48a3a82b4895df55488b754d4886bd5f48827d68487c2cf9487755d9486cc8f748673f52484af279483d1c3b4837e0664837664e482daa4d48212d17481bf1a5481b72ec47fde8b547f1cf6147dcab88
  | 4, 1 => 0x4a764a774a743a814a52c9df4a529e714a464f044a42c78e4a3224624a26dcd44a1c972f4a1503724a1305a74a106f224a02d52e49f9725149f62dc149ef3fc549d9f72a49d15b7949c07d2249bd87f949bb920749bacee449b91a9549a373e8499f6ed3498e925b4975afa8495efc964959c266494f9e48494a71b2494362c7
  | 4, 2 => 0x4bf0fd0e4be895e64bdf4d264bbd82dc4b9f02d84b97706b4b6d20ab4b6b844f4b6009264b5693ca4b409de94b3fef684b3ef2f94b38d62c4b2eece64b2b0c814b1064c94b0e035b4b0df55f4af73d2c4aecaaf74ae19df24adc1f394ac616f34abc2b874ab7e4014ab083944a9eb7234a9b48a24a842e7e4a7cc6c64a78bf2d
  | 4, 3 => 0x4d5b0a744d3623244d31d6804d2b82854d2587194d17bbc84d11e2394d0949534d0435b74cfd6e9c4ce3e5064cce01b94ccbdf884cbf54d04cb5a2e24cb372304c9e12d14c9d0a074c8a8a024c8a1c2e4c77019e4c6d2b824c63ac974c6062354c5b27244c55d57d4c48fcc44c47c4434c2d7c154c186ffc4c0a92e74c0475be
  | 4, 4 => 0x4e4346284e3c27c54e37ae024e33fed04e33e9e04e1a55d74e194f744e04d3c64e01cbe34dfe57b44df864924df0cf134de3648f4dde674d4dddad654dd1fe9c4dd1632c4dcd5d634dc5720d4dc08aa34dbd53544db482974db44dcf4db373a44da57cf44d9462384d89d2524d8390b64d7c9a914d75016f4d7193024d6f2fd9
  | 4, 5 => 0x4f6f33b04f4f4b894f441a044f38ab304f2c2fdf4f281ced4f1c026b4f1805374f113e4f4efe3fc74ef1e9474ef16c994eebbdf44eeace884ee647164ee529f24ee0def34edd577d4edd284c4ec4b1df4ec22a134ea9e47a4ea49fc04ea441504e9e8a974e9810ef4e88cdab4e786e134e782b1c4e771a6e4e5c22654e577e54
  | 4, 6 => 0x5129730b511754085107496b50a582af509c3dcf509a6087507c53bb507ab1065078504c5073e5fa50718b3a506f0dc450688e5b5052f41a5050c63b503353b1502efee5501db785500607bf4ff379634feea0594fe7ddbf4fce96384fc10ed54f9c8f134f9206ef4f8ba1df4f87a08c4f8088b84f8033be4f7d60724f752ddb
  | 4, 7 => 0x5230e600523069655222e3a7521f5c315205413d51f732e351f52c1c51e2256251dea5dd51d284ec51ce230d51c88f9751c7d73751c4165351ba226d51b1796651ad231051aa9b7d51a494cf51a2da75519f96b65186d2d7517d73e6516e89f951610071515dd08f515ccd2c515b27c4514c647b513f5d7551346f345130e7be
  | 4, 8 => 0x52fe77b852fe770752e61bcd52e5342752e340c352dbff4a52dacfbd52cfdf9052c69a1052c6962252bcced152b8610b52ac985952a6311e5296de69529622e25295a35152824503527e47bf527d6c365272d9885269a0e95265b5b4525d5a5f525867b15250be6f5249fb0a5246c1665241c49a523d6b465238b8195230ff4a
  | 4, 9 => 0x54341aba542da7b3542a8e7f5410d396540fe12d53fd3c6053fcdccc53f74b0d53d2dfba53cdfc5053cd205f53be819a53af653c53a47a6953a30474539fd0f45397eddb53954fbc5390f382537c72d85379e1b75367cc2553622d43535d5f505348c83d533ff425532f5a66532bf8cb532a8c5e5328e9f75326cba153239ecc
  | 4, 10 => 0x553bfc5b5536e1bd5526eb1b552291a555146a79550b04255501588e54ffaf9e54fe7c6554fc282854f7fc6f54e8c2f554e0e06c54d3c8a054d1c9e454c0399e54ba3e3e54b3a86754a856db549668ea54936d93548ee58c548a3e7d5486e8d0547ca60d547acb3e5475e2a8544e978b544e0167544cdcaa543cf3795436c1ca
  | 4, 11 => 0x5630db1156309c675627a6e756193a1a5615102856117d825610ed3b55efc36255d9981955cf2fc955cefefa55c6daac55c0e05d55b75e2955b5c68955b0c7e055a311c25596ecaf55922fe7558c0af555845066557fbfc15570272a556ddf3d5562b6eb5561aa21556016895556ea355555c326555336b2554cf2945543d137
  | 4, 12 => 0x577fd5bf5775d89f576e9b8f57489e2b573f4324573afbf25737f4ff572775c65711635e570f1f5c570962b756f7a6af56f690a556ebee2956c8d4c056b6f7a656b69cf456aba8ec569e5a59569cb4885699470a5695f1eb56934e39568478c0567fac575673f7395671ef7656610116565887ad564d4ebc5638ad955634d1d4
  | 4, 13 => 0x58b9cd3858b492f5589988d35897d96d58942be15890a46b5872b31f586137fb585fd32d5856b2425852743c584e3303583f1071582775605811e9bf580938a357ffeae457f05f3f57da660057d7126157d375a457c83d1557c51c4d57bd6ce857bbb4bb57b3b02d57a6e95c57a5955c57a4fa4c57967d9f578ee827578b2e41
  | 4, 14 => 0x59c00a6559bfea6f59b81a3b59b6d7e459b198f159ad3b7d5989c70b5984f9345981b63b59768797596da767596afdd459608565595eb246595dc45f594fbbea594f3a44593ce7ca5935edf35934ada95924b792592066eb59150c22590f0f59590ac60258f7b8fd58eefc1558e6f3d558da34fd58d4a9fa58c6a0f958c0d943
  | 4, 15 => 0x5b1ce5815b0d9ae65af801285af5310e5af4cc845af496fb5aef4c6d5ac83e8b5ac4b7915ac3f6415abfba4f5aa8a82d5aa335e55aa2ed605a8b45055a6379605a6085b75a554d275a34c6fa5a3450c95a31586e5a2a13c35a20f8f65a20b3505a0c45bf59fc8c6259f807b659e8b2de59df113059de8fab59db740659d95314
  | 5, 0 => 0x5c7d793e5c67b23b5c6326065c61ed605c4425a35c34f9845c24c0f65c1bb46e5c1287b95c11308c5c1025c75c0c2bac5beba7125be85b565bde64a55bd19dc75bc9d2635ba4bec45b93cb3c5b916aa35b8f30a95b87ef275b829ef45b7d561e5b7705225b61bf7b5b5c17715b5b75f45b4f95a35b3273ac5b2eec365b2dcb71
  | 5, 1 => 0x5d7afd0b5d7514df5d6d77125d6681745d5bc88f5d533aed5d4c30af5d46c2305d4684695d3cba1b5d30f2895d30e0455d294a295d2831c95d261dba5d1c06f55d0d430e5d03869b5d0170a35cf93a615cf6a2935cf5f43d5cee0eb65ce575e25cc7fc805cc334975cbf0e035cbeb1205cbea2a25cb0cf785caa55115ca1d592
  | 5, 2 => 0x5e6b0c075e67c0c05e6784915e63d91b5e52aa2a5e4bf95c5e3e31365e39a2435e2f71805e2463895e0b25325dfffcae5dfdd4ef5dfa786c5df5482a5df4de085deebabe5dd808dc5dd1569a5dc54b545db735295db603005db4943e5daf87045dae46425da5b5175d9d3e325d9d32c55d9bbdc65d8c982a5d7fa9ce5d7f4ea5
  | 5, 3 => 0x5f4d12515f47c9c05f43a9435f436a6d5f4247175f3de9065f3db6b15f318cf75f30c9515f26dff05f22ac275f0c329d5f0b978b5f06d9f05ef9e3505eec76d55edef7565ec900b75ec0aae65ebbaf125eb02e5a5ea93f035ea837365ea800555ea084a05e9c52275e9709265e9211385e80a3b75e7e96f55e75a7905e73e590
  | 5, 4 => 0x6088ab056073d4ce606fedae606eb042606e3e2d606974a1602dd3ff6023ed1e601651456007191a5ff87dc85fea069b5fe6c19b5fe662fd5fe12fbc5fe093345fe042a65fde03ef5fdd3fed5fcfe0845fbab7605fa866475f9c89495f8f82935f8cdfea5f8bb8665f7dc0915f62ce7a5f5e46265f573b7e5f55a8655f525c06
  | 5, 5 => 0x619b2f46619132826190842c6185ffc46176b103616f851c616b1f8b616ad6346161f64c615be45c614cf07a6143586c61433eac613de55c613bf4ce612607c260ef006160ea704560e7533b60e38f1960e2d46760e15f1360de5eb360db78d760c0091c60be69a060badb9260aab10460a728c260a69f3f60a63a6b609614fe
  | 5, 6 => 0x629878dd628db1256289ed036284e0c26283da9b6271a8f4626b94336269e902625d72ce625b42586247fb46624567bb62431056623c567e622add91622a0bcc6228e4a262110e42620b10e76208fbf76207000a61f4b89f61e96bb061ce21a361cd84c061c9430761c2232161bcc07861bb63bf61b7595061af7db1619cfc4b
  | 5, 7 => 0x6372fdcd636b0938636aa70763622c8e6359675b635884e863574f426352d18c6348b99a6348acf66339169c6336e216632a2317631f80cb631bbb10630e9ec56307143f62f9903262e72b7962e2735062d8d26362cc9b2e62c4dd5462c3c15a62c032db62b846a362b5c09d62a8953262a46aeb62a33f50629f0808629ee945
  | 5, 8 => 0x64717ad564711bfc646f6f6a646f2fc7646e262c646ae11964637c4a64536f0d643a578d643875956437759c642953a864202145641b1dc96412f05e63fd983d63ef290b63e4146d63de393263daa8c063cfde6663c84edf63be7fad63b891b663b332c863afab5263ae592363a9fcd263a578cb6398f2a4638bf26863792e06
  | 5, 9 => 0x65d70f9665c36b2865950459658ca536658a72576586cc18658130596575787c657295f8657132f4656163c66560e08a654c71296547dd7065476d6965314f24652eea57651b6a7264f6059d64e5775664e4f3d464db280364d6327a64c258f064b9b4d164ac3656649f9349649a903364997a8f648acc4c6479be146471ad82
  | 5, 10 => 0x66ffb78766f8700966f68daa66e8ce6f66e34f9766dc586d66db913666da589066d1470266bfe27266bf7eea66bd1c9a66b43a0e66acb72666a0f663669dc7d066899bbc6687cdc666841b8f665d3a5b6652b1ea664b691d664a372b663ac4db66142ee665fb0a2465f8d66765f7610965f5df5965ef203c65e24e2d65de16bf
  | 5, 11 => 0x6826b1726823e80d6813f6b16811a767680bb89c67f8d22067f7e23f67f74a1d67f6908167f0c32c67e5e24267dc28a967d67ce567ca505e67af54d767a7b7ee679b33e167939d18678cf8c967868ad2677f702d676f4367676886206767bcfe675e238267544ceb6750c575674f01926732631c6720eb5f671f2e18670e83ba
  | 5, 12 => 0x6955b2c16943b7a4692a4b8269204955691c853369175e8c690d9440690a7c6869066ed568fa76da68f12af268eae7e568dc99c768bb411768a884c7689a648968884f746887f0e66882321b687b727b68713a14686d904b6865b19568580e3d684afe67684701866842f914683a509968339ac6682e6e30682cda806826fbbb
  | 5, 13 => 0x6a46a1b66a44b98b6a3e17be6a3a90486a3451ac6a323f6b6a2636726a22ef776a223eae69f8903b69f5df9969f40fc869f3e80069e6bc3c69dbb87869db01ea69d2b23c69cadd2a69c97a4669b7a25b69b78f13699012f4698cba6f6987506469848f74697ffbc7697b20d6696f6762696d7889695efa42695abe3369591ad8
  | 5, 14 => 0x6b969c466b78b3a16b5f316c6b56df4a6b4ae9736b4623d06b4505056b418d9c6b4025eb6b3b88276b1f25ce6b1e28ba6b12fdde6b0efec86b0e458b6aee71286ae5c36e6ae33cc26acd412b6acc92646ac818946ac7ba5d6ac66d336ab8e00a6ab4a69a6ab2b5cd6aaa3dbc6aa43ee36a80a1766a7cc7cf6a77e24e6a532540
  | 5, 15 => 0x6c7e4b856c778c916c7572a96c701c156c610cce6c5025fa6c434c506c3f06f26c349cad6c331ed36c2e22466c22ff346c1e73346c1e40386c1d0a876c0af22f6c0465ac6c01c92e6bfdfbcf6bf7f5de6befab1a6beb0a566be5ee916bd79cad6bd0fbf16bccafe26bbc4ced6bbb1b1d6bb546a66bb2af506b9ee9bf6b9cd7eb
  | 6, 0 => 0x6d949cb36d8e36466d8ce05a6d8a6ab06d85df0d6d74bc486d71e4256d6aaa096d66c3156d572f2c6d4ff30f6d482f3c6d4816466d40951e6d3b7ad26d24a7ac6d2024436ced848f6ced80c46ce3ff636cdb59a46ccffde46cc066766cb207196caa20fd6ca348c16ca05b196c9770226c92ecd16c9006b26c8605d76c804ac4
  | 6, 1 => 0x6e7c31056e631e436e5e41946e5670cd6e4cfb096e4c96c96e4c1f8d6e3eeb116e3676bc6e36100b6e2b7bbd6e23c66c6e1d551b6e15d74d6e0b1b2d6e0343fa6dfa9e4c6df344cd6df1e1836de7a6506de218e56ddf75bb6ddd837f6ddcd73e6ddb37726dd6f6dd6dca43946dc396a16dc118266dbb677e6db5d2466d988862
  | 6, 2 => 0x6faaef5b6f9e0aa86f9d62916f98be1a6f97c6b16f94e40e6f8876cf6f8782446f85503c6f804c5d6f730b996f5ead846f50ad156f4a35146f358a1d6f2387426f19c4526f17fe796f0ec4346ef81d3f6ef3676e6ee806c96ec9c5886ec6357e6ea277fd6e94d1c76e8fdd256e8fcae96e8e810c6e8c8a446e86a5ba6e82b8a0
  | 6, 3 => 0x70a02d6f70986b4f708cb77b7089e5f970835a4a7082949c7072120a704dc7ec7048c2997040c9aa70352b5f702ee926702c5d5f702570f370184efc700e314b6fffa34f6ff7a4036ff27d776fedb6cb6fe84af16fdfcec86fdb1f626fd76fc86fd63b256fcb8c376fc7c1e06fc62fa66fbcb6776fb179176faca0cd6fab16b0
  | 6, 4 => 0x7158302b7156c87e7149b2327148dd42713b9fed713508c0712abde471271a6071241163711ef71c711b6d6b711ab140711a3d427115f9727115e65f7112845d70fe621170f77fc270f70b5b70f3155a70eeecc070ee919870e90a8c70e246d870dec30770c643ca70c4c02670c4280f70c3180870b509e370aa91c570a991bf
  | 6, 5 => 0x7266a80e72606f567259ab9b7245b6d1723ea07e72326fc9722c6db67228da427224c0ec7222d53d720c6bc571fef60271e9cf0e71dd143171cb315171ca31b371becc3b71be747a71b6f01b71b4963571b3fbe071af97ac71a4888071a0eade719b64f77194db7771917417718aa7d77182af1671704b02715c25ea7158c931
  | 6, 6 => 0x73446c9a73424ce273405a0d7332fc00732976ec7324fdff73198b9c7313c884730ae6d472fcfb3b72f89ff372ef401572e9041272e78c5e72e138de72dd349072d8216d72c3699772c10f2a72b81c9d72b77c7e72a60a9272a0326f728463ba7280f9667279cd6c727929747272a61e72726bd8726a8b5b7267d51a726738c6
  | 6, 7 => 0x749b842e749a3a1174892d41746ed4917462d43e7418629a7411ff5d740b4a3a7404933f740223cf73ff06a973fe389c73fcfaa473f38c0673f2e3e573ca1adc73bf300073aa741f73aa343573a5913073a482eb73a0da5a739d3ee573804075737d80ae737b82ee73778b6c737356b57368664673666d97735d14cd734f4d87
  | 6, 8 => 0x75d553a675d265bb75c40c1375b3923f75a8f5d575a22a34759b0819759941cf758204757580b106757eed23757adc1375635b8e755f1933755d0cc4755adccb755815c97555f5057530f23e750f4e12750e566774f8e93974f5002974e4979374d1001e74cf535974cc0acf74b32c4774b032ac74ac2d96749f37a7749bffbb
  | 6, 9 => 0x76f76f1176f02f7776eeb13b76e6bf9176ca831b76c6182276b5f52c76a2fb4d769eaaf57690dbf67685b97a768384bc76816eef76809c887676a2357672e4a576711331766ea01d766483d87662d8017651172e7644114776253a4376233fa2761cc6d3761b0eff7616a34775feee6975f8961a75f5890775dcab6075d808ed
  | 6, 10 => 0x77c8197d77c67a2777c1642d77be62da77b51df977acd4a377ac791b77a691a9779253ac779204d4778c9aa477857a12777a8b3f777a5db6776d62c5776bb5377765ac2c7763ba15775e92107756110977452dfa7741812a77382c7c77379a207720945a771ede2977087a927706b4557706a72177033d627702566e76fc3df2
  | 6, 11 => 0x78d7f74a78cf8ae878bfc21d78a406e3789eda50789c319c789c16b97893906c788d93e67874f827786e6408786b271c786a4cb3785a4d7d785a1a92783b6fb4782d1c0e7828dce47824f45678213d7d7819ea71780e5059780d04ea780935eb7808a8127807c4de77fe4a3d77f27c6877f1dc3277d9732977cc41c177cba0f3
  | 6, 12 => 0x7a1018587a03f22479fad10879edb40f79e895c379e870c179e7997d79e7016e79e630f679b79a6f79afe2f579afc27f79ac7a1f7986fbc0797efc99796c2eb3796a5b727954eacb7954c04c7953a75a79508522794887a5793ee172790f79be79076bfe78ff7fc678fddf3b78fb127378fa8f7a78e7a50c78e6e21178d828f6
  | 6, 13 => 0x7b31f9d97b213dd37b11c0527af8b4807af52d0a7ad8d3a67ad5aa497ad4e2837acc79c47ac073ca7abfcd067a97ce777a9326097a8997be7a83d26b7a7cbd5c7a7cab6c7a700f337a669b727a5e89167a5cd9517a51c3227a4ddf7b7a3e963a7a3c49257a36e3807a2e0af17a2bcfb77a27e1e17a26544d7a2269587a187448
  | 6, 14 => 0x7c200a017c191bf27c0aa9cf7bfd08fb7bf66f827bf550197bdff1ca7bdbd9927bd9f0bb7bd22ef17bcefa8b7bcb80527bbbd64b7bb6ec087bb547df7bb4e4547badb6ad7baa500e7b93ef7b7b81c9047b7314ee7b6cdb657b6b7ec17b6470ff7b556fec7b52d8097b49681e7b4722847b45e9de7b43683b7b3ea9e07b3d5861
  | 6, 15 => 0x7d5ed10b7d4cfa747d43dac97d425b287d2be8bd7d28eb3c7d2563c67d223bd57cf964967cedbcf77ce9ee8b7ce6bf4d7ce6b64a7cd6a5927ccbe37b7ca947d27ca835747c9bb99d7c99ff7e7c9242c07c8f795b7c57fe517c557f617c51a72a7c5173907c4990407c3c2b727c3aefc47c3727447c33cc367c2bd9ff7c20761a
  | 7, 0 => 0x7e6bd3fe7e6a09407e6421897e6137a87e609a137e5f794e7e51fcb87e4e935e7e42860c7e3d91fe7e27a5c17e24ab897e1057797e016f7b7df4ac777def503b7de637f17dccf54c7dc7acde7dbf4d257db9dd407db6c5017daf48f27d804ea57d7e8d1a7d7d8cc27d7b05a47d77433c7d7712027d760db67d760db67d653c94
  | 7, 1 => 0x7f7863167f7173757f6c23c07f5444257f5066567f4581f67f2ee3e57f0e722e7f07e99c7f031f507f0198717eff5b2e7efdfbdd7ef5ea7a7ee528f27ee3c5db7edbb84e7ece03197eba726b7eae74217eab8f0b7ea7b61f7e9dd0b97e9bce1b7e9706ca7e95d4347e9589c47e941ae17e7c689c7e7c1e037e739a427e717f5d
  | 7, 2 => 0x8056544e8050ba198048af528042e07c803cb75c80268694801ff14c8019a1a78012d6c3800eb6f67ffd8a6d7ffc89d17fe9e9467fe764b77fe43d467fd76af77fd00a8d7fcba1677fc1f3637fbb73c97fac50417fa93e287fa6f85f7f9fdecd7f9c1c317f99c5857f8bd1f67f8afedd7f89ba087f88ae467f7d98f27f7b7b0d
  | 7, 3 => 0x812f6c8e812bf7c48123adc9811f9858811d7b548115e80a8115414c8115026b8113a227810eda0f810bec6780f99fc380f907b880f1972580da849780d736b480c4124080b7271a80b5f16580b1f6b480abffb4809f3aa0809f090d8099c6a78099b3948093865080740d72806bba4c806b8b968069cd53805f5c6c805ddf9b
  | 7, 4 => 0x81dd757381d75f5681d511d181d2c65c81d15ee981d0528e81b6c25f81b542e381aca77781a6c3fc819ef6988192d3f4819038fa818f66a58183a856816a0fc781689aa78167d7198166d1f18164179e8156e56a8153cc40814f90b1814262238142124d813ffa39813f3ed6813e6bd181358e4d81358e4d81315cc78131540b
  | 7, 5 => 0x833d4a5a832f1bdd8327938283260656830f5e5d830f079d8304a60a82ff622982fb58a182f6668c82ef732a82ee54f582e206a082db78fe82bf69fd82a2d5b6829c8e348286422e8280179f826feee68266197082638e87823edaac823ce83e822ca974822bc82b8224e44b8201413d81ffe08281ecac4c81ec406481e6a99d
  | 7, 6 => 0x8471fae68470a1b484612d758460c10a845bf64f84569276843d60a784379bb08435dbc58412e6d5840e20e683f05eb583eba0fa83eb406083e6bce683dc14ca83d026bf83c8dc0383c505d383c363b683b61b9183b5b97083a6e053838ce0ed8387e4ee83875a258383c7b283838fc7837bd7f683789976836fa28d83416009
  | 7, 7 => 0x8581c44e85781735857378da8568180d8566ca58855613d98555345f854d14278544e4f485429d68853b3e1f8533c44b85337b1e85323a038526b3118526025e8520cc608517d30584f5169c84e1700284e12b8e84d6357784ca2e5284af813984a11d4384a04de7849b5b97848e261a848b70df848b4d92848a899d847c8f41
  | 7, 8 => 0x8656518d8655ef31864856928641df8b8635f2308632fe1086306286862c9b58861c3fac860c695c86086f5386053c2485f2803885f1c74485ee2aa185eb1ee585ea958685d3cb9d85ce266485cd509e85cb20ec85c4232985c2675485b5438085b14f5d85aa539c85a8517d859ef93d859ee54e8597584e85889ded858678ca
  | 7, 9 => 0x8767ea9387500ef6874be65987485ee3874543388741c107872efae5872afe04872a4e71871313df87104bd2870dbd0a8702c83e86fc658386f57a9c86eff50886ec924786e4bac286d7189d86c58b2786afc8cb86a74bb9868b83c0868623a38677b2a8867513b9866a87508662760d86625dfd8659ca8b86590471865755f1
  | 7, 10 => 0x886ab6ae88688bf2885f1d548843371d883f6082883e6c9d8833aa1b8833107188232eca881f91228819045f880fe7bf8808d0338803226187f2313d87ec9a5487dbeff887d22a1787c6ba4787bdc19b87b7afc687b7342f87ae7abb87aad64d87a4413387a0c8a4879c4e7587851cea877fa0ef877a767b876e4f638768c048
  | 7, 11 => 0x89630e7e8962e396895f9d2f89530cbe8922552389218db689109576890ac8f588e8138a88e1132488dc8cb988d8f1b788d7e47e88d2376188cc251688c20a0e88c171ce88bbf28e88bb1fa088b73f2f88a3dd42889aa1028896cb3f888dbbe38879e00e887749338874794b887396b08872770988722c3288719eba887036c5
  | 7, 12 => 0x8a64ee3a8a62d9188a611a558a60d80b8a54dd078a4fa3268a439a3b8a40e4f48a36880f8a2f80398a272d3a8a2422698a1f97988a1d531d8a1b9bac8a1a85c38a0b68028a0b2e7a89e5676589da080589d1dfd989d0544d89bb2ad989b6396f89b2823b89aaac9489a98890899c417d89917f7d898b8b568975ee62896e112e
  | 7, 13 => 0x8ba9d9a68b8e96828b8e533a8b7403308b72386f8b6d83068b41ed2f8b397b628b1d5cbf8b189d068b13ec7b8b05f7288b050d998b03556d8af07f208aef4bf68ae06f218ada00cc8ac9eb0f8ac9b7f58ac2e68e8abe46ef8abca87c8aa0496b8a94c5e28a90cb918a8bae9a8a8b9c738a81299f8a7a98c48a6a7fb78a69e73c
  | 7, 14 => 0x8cd9f5568cd5de018cb239be8cafa4ea8c940d1a8c9085a48c8c2e8f8c81bcb68c7e81ba8c7c2c148c7bea1f8c69db8b8c5f67b88c4fca868c390e318c37e0e38c2ea82b8c2906548c26e7428c26d1178c26652e8c1a1f958c03104e8bfde4fa8bfd10338bd7f1728bd0cad48bbb48628bb99b778baadbc18baa37158baa34b3
  | 7, 15 => 0x8df9c2e88df371bd8dea8de78de3986c8ddeb32e8dd7db688dcfa4628dca4f478da90afe8da859b98d8b10d28d797d4f8d726f858d7210dd8d619b428d5c99fd8d5bfd758d50929d8d461f388d4011368d3022ca8d23b1288d1f3be48d1e46ff8d12f3e38d0e2e4f8d07c2ea8d0613448cf2b8b58cf058518cef92838ce84f19
  | 8, 0 => 0x8ed2866a8ecb44548eca72db8eb48c398eb14afa8eafe6de8eac89ab8eaa2c248ea08b498e9c30648e976e848e8f4e278e8e135d8e8987598e8269ba8e71db408e6fab9e8e6cdce08e640c2a8e5f14448e5d0e5a8e49bab48e42ea628e39d3e18e38cdd48e32ef918e219dee8e05d8e08e05c5a28e0410a68dfbf4288dfac0a3
  | 8, 1 => 0x8fb6bee58fb366c98fb02a3e8faa96fe8fa6a8648fa182588f9d8b278f9bef668f96a3f88f8644e18f70b3f98f70963d8f7022e08f680a7b8f6579de8f6551448f63da128f57e5978f5071e58f4eb7a38f4dc3bf8f46c0638f367d558f200afd8f0d74858f0c11698ef157028eef64298edba0818edb24f68ed4338b8ed40cb0
  | 8, 2 => 0x90d9c43490c4982590c38f9f90c110af90be38bf90a7917c908d76999070a42290638a15905ce1f49051aff490505ebf9041ca8d903c2ca9902e3253902537a1902522a99022d642901b99019013ee72901232c19011912c9010e5cc900246e28ff806208fed5a528fe769bb8fe194258fd6ac998fd682408fc626a88fc2bf85
  | 8, 3 => 0x91e843b791e0ccf691d4903d91c9ac6c91bb049191a4955e91a00b5e919c1045919ae13391977a0b918a4cf79164f5e491547ca4914e8cc6914c55db914bd198914ad2e59142e6ae913a86789139e5b1913700cc912efc7791244b2a912164e4911475189113c6c2911054d991100cf490fbf0c190f25dd690ec91e790ec67dc
  | 8, 4 => 0x93378c60932c1b89932b489d932a24219313476d93069401930574b99303190092fdacfc92e6e7e792dbb4c992c1a41092b80e2292b80ac792b65e3392ae175a92ae175a92a9bc6b928aedc392892eb79287019c927c6c74926ca92c9266fed69250b2fe923c874f9234bda5922d3e2b920eaffa920005b791fd881a91f93665
  | 8, 5 => 0x943fe60b94320252942d84b19426fe22942660f69424ea7893fc27fa93f252e593eac76993e3f46493e32acd93d39c1593cdba5593cd534293aa367b93888a9993864036937e14f3937b6aa893737aea936eb09e936d404d936d29bf936510cc93617bc8935c473b9355380a934ed95b934aa29193497820933dd2569339e8c6
  | 8, 6 => 0x955792ea954f39409547246995360253952eed98952182b39511a87a94faf9f494f25c7b94ee4b4894e8c74894e54daf94dc929894d8d03094d1700494bc4b6794b6ff89949eedb8949ba03a94985dd2949377f9947ea41694736780946b227094645d3e9462e9a19459fd3f945686f994555c7a944ac27d944315b1944153df
  | 8, 7 => 0x9645f12e9633b8f8962d62fa9625d0c6962244d6962188ab961dbb8a960743b795f05ed495edbe8a95eb24e995e5ee3695e14fd395d8be0395d7b36b95c6ae5b95b4459895aad7519599b0039597680195968cff9580abb6957f81a6957b5b0b957a3a8a95784a749577a74695764d4a956d82269564990695624a86955b4550
  | 8, 8 => 0x97142214970d22cd970b546c96fe2f6d96f3169d96f0c32696e62d4196e38aef96d6151f96d45a9f96ce775e96be1d1096bdb19096b9c07d96af5c819693b5a99692f12196907599968f1b36968a32b5968260f0967d88e99673021c966e7d70966976909664f38b9664859c966361679662be3396628abb965e2c6f9657d1b2
  | 8, 9 => 0x98174e82981498fe9808610e97fefebb97fd025897f4e3c297f4d57e97f2eb7397f084cd97e566b297ce660597c9bdca97c32db797afec4997ac5d4797ab001a97aa467997aa08bd97a38b1f97a0ca5c979093ca977f90ef977d42cc97661d0c97640a5b97501e47974ca6cc974721a1973e49fb9737c23a973512f597322fe4
  | 8, 10 => 0x9935bfa0992e19919921a3fc990a5e57990701839906f88398f67c3198e9f97598e139d598dd113298dc660898d5f2cf98d58ce598c9952098c273e298c18e1198b8148c98af245298aa1402989d32b9987a16b4986c59679867286d9862f91798536d74984f0047983f87d69838bcca98339d56982c7d50981fbe39981acbd9
  | 8, 11 => 0x9a42195a9a3e4fb19a39b7b29a23577c9a1bc55a9a14747a9a0f7bcf9a02ed9f99fb8b9299f809a499f68d9299f5bcd099f01ba999ec454899df6ea699df3c6399dd813f99dd27d199d730fe99c70e1399ae2eb699a15f0b999e52f8998012209973601f9971f9e09960a7ea9960807d995e612d995ca8ca994c890699444ebb
  | 8, 12 => 0x9b8b77409b840d9b9b7a46069b7523ba9b7139309b55f2c59b3508d59b33dfc59b308a739b1a46669b151e529b1496b99b09890c9af62f299ae955dd9ae73c909ad54d249ad3b3149acd16679acaa9609ac401899ac349099aa7e5fa9aa6d03b9aa0d61a9a94b6609a90575f9a77c25f9a6ea99b9a6634459a6191219a5e7276
  | 8, 13 => 0x9c90d4619c8c24a69c7c12569c77cc489c6e0db59c64ab079c6434f69c5b3fba9c53dddd9c4940989c452fc99c3f41bc9c05d8519c0389609c024eef9bfdcf8c9bf8604e9bf698369befbd729be937a29be5d9389bd34ef59bcfe3f89bcf90dd9bcad3619bbb51de9bb676899bab82869ba1e97c9b98bf5c9b93803a9b91f72f
  | 8, 14 => 0x9da4b2e19da1f65f9d8c5a829d86cec19d836dfb9d749ac79d7260b69d7199069d6fbbeb9d4adfcd9d481e079d481e079d44f4ba9d4375cc9d3fa1f49d3d0a839d1bc1059d0ede079d0ca4929d0c2f7d9d00ba7d9cff80be9ce6c7119ce568de9ce2aaec9cd6e3889cc131189cbbe4f59cae43cd9cab3ad89ca309199c981564
  | 8, 15 => 0x9ef43ec09ee05ebc9ece10229ec5d05e9ebb67759eb0c4f99ea4e6659ea284a19e9c5b379e9ba4bf9e97076a9e8c84009e8c5afd9e8617119e5a7f489e5379789e4483279e2ad9029e290f089e24fc009e163de29e152fa59e0b9ad49e04d56f9e00ce6e9e0082069de1ee249dd9e6f89dc976ad9dc0078c9db59c619da6caf2
  | 9, 0 => 0xa048521fa03c5c22a036635ca02ae741a029c3f9a0286d27a0260ecba01e5ccca015c863a011b5e19ff9e4889ff0e3d59fd33bdf9fcf33b19fc8f5c39fc0fa2a9fbf3f329fbef9b69fbacbfe9fa5edae9f8c87c79f89ac2e9f861c8f9f808b8b9f65394f9f5bfa4b9f559c699f43b2539f3f96829f3825b89f1d3a889f1b6997
  | 9, 1 => 0xa1b4bdf9a1a92119a1a3667ba1a01a11a19443fba18800afa161a46da15bf61fa14ad888a143b9a6a11b25dca1159c4ea103742ca0f10aa6a0ed4e04a0ea103da0e8c531a0de24a6a0cc58c6a0bfc814a0bb5bd4a0b069f4a0a1ac73a0926265a08f0131a083713da082f576a07d2f96a06fb8c6a05a9e4ea0549cc2a04f5df0
  | 9, 2 => 0xa35c9522a33f7654a33928c3a32cde9ba3229c6aa31f927aa3186e42a30b64cfa302a340a2f3a140a2ebf954a2cf9d78a2b8ebb6a2b54c02a2b4233da285aadba26f0d8ba25b7c2ea245420fa24458d0a23b27a0a2354738a23481aca22eedd2a2255c87a218ece8a20d1e22a1d7c768a1c3ca3ca1c08ff8a1beffb8a1b4f600
  | 9, 3 => 0xa4873f19a475a648a463976ea45f7e18a45eb1a7a459d56fa4525a46a44e5635a4384eb3a4358ce9a43096d9a41691cea4158cb5a404782aa3e8af9ca3d6cc5da3cfb8fda3cdefbfa3c7ef79a3c505aea3c2fa9da3c0eeeaa3bab163a3b08ef7a3a99e5ca396117aa3958a15a38267f6a37f6a51a37c6575a3743d5ea3728954
  | 9, 4 => 0xa5e66c53a5d02a7ba5d007f5a5b3918ea5a2921aa59291a9a5818c24a5620995a55e1fc9a5591037a5497ea2a53fd3dba53c2512a53b9177a539ebafa535273ba52ef367a51efc0ba51d7d38a51a9b48a51322caa4fb747ba4f3b80ea4eaf48aa4d9fc51a4cf1b63a4b405efa4b33a13a4b0e0ffa49434baa48e7553a487b7ef
  | 9, 5 => 0xa6eacfb3a6e7674da6d3eb7ca6c943ffa6c28d09a6b43742a6aafb96a6aad635a69ed37ea69db43ea699d51fa690280ba68dd787a681b7a7a6691968a650b678a641ea45a62fe2d7a625cf11a61d42dba61c69fea61bee3da618b4bfa61897fea610d02ca60beb6aa607a193a603a8e0a6030806a5f44850a5ee927ba5e9ce49
  | 9, 6 => 0xa8196015a81338b8a8116d6ba807421ca7f2716da7ef4c80a7eeedc5a7d34019a7bd5feaa7bd335ea7b7b366a7a739f8a7a6068ca7a56a04a7a51976a79db424a78b8cfaa77ca86da76e6644a76049fca7530f43a740313ca739ddb3a7307078a700a852a6fcf110a6fbb86aa6fa5003a6f5e128a6f3e43da6f33f59a6eeed8d
  | 9, 7 => 0xa910f5faa91039b3a90f59bca90d00eba907c8e2a8d0576aa8be33c7a8b9d2c8a8b700dea8b34e00a8af3322a8a7ab37a8971241a8915938a88758a4a882f297a87e20ffa87a4966a8745c9fa8744b45a86f87d4a8685ae9a8563827a852e804a84fce0aa84bbb25a848114ca83ff916a837df8ea833316aa83314fda82a9836
  | 9, 8 => 0xaa1eb4ffaa1c45aaaa19a12eaa16689faa16228daa0725c8aa05fa06a9fd5fb5a9f09a00a9eb12f4a9e1de98a9da4f63a9cee6afa9c600c8a9c4b269a9c3df6ba9ae4280a9ab2076a9a9d9cea998b161a9965d24a9925b90a990869ba9816da6a96cfa5ea93dd57ba937ecb7a93127fda92bdc42a91e7434a9174986a914c667
  | 9, 9 => 0xab2f7dd7ab2acf32ab29fa64ab23edcaab17a85cab08a565aadf4f1aaabdb828aaabbb55aaa34df5aaa075f1aa94eee9aa8dd624aa894311aa7e0b3eaa7d508caa7b33cdaa58e3f9aa58d0e6aa5892faaa51e79aaa517f84aa455f96aa423c8faa4160f3aa3837d2aa323fa9aa2db68eaa2d4d82aa298a78aa213c0baa201928
  | 9, 10 => 0xac3e94e4ac3b75caac34463aac2d22e3ac2c0da7ac246928abfa56ccabecf16cabdc1b13abd9af7cabd4d0ababc9d3acabc6d427abc425ceabbcbd59abb25837abaf677fabad3378aba573a2aba0ea95ab8e077eab8b135fab7d8e4bab780998ab739013ab6513e9ab602892ab51be8fab44b33bab4131cdab3e78eaab2fe008
  | 9, 11 => 0xad7b0e70ad7292d1ad711e4ead48a280ad2aa52aad288016ad15a550ad146576ad13c196ad0a9bf6ad055f3dacf5c8c5ace71f21ace2d685ace1c650acde7834acddc6c6acdadb62acce8a65acc4a89bacbcc400acb9e93eacb98735ac9d1dfbac9b094aac9a6cedac8ef161ac8cfe62ac899c89ac85a8bcac8487b2ac7dfab4
  | 9, 12 => 0xae8c0a3aae8bab6dae8756a8ae86299aae8455baae603483ae525cc0ae49fe68ae49348eae45b3f4ae4226f7ae3484d3ae2e7d4eae234959ae09e446ae021e68adf45c8aade6f5d7ade27800add9a9aaadd84fc9add746adadd5d740adccb706adbd255badb80244adafcf3aad946076ad93e1e6ad92d20ead85a3d0ad7c75ea
  | 9, 13 => 0xafb58ab8afa90b6bafa75e97afa6c38eaf8d50edaf78a15baf6fce71af6c8ebeaf6c5e12af69ec5baf61b88faf4e309daf42029daf40de72af407df8af395e53af14a3b2af0d0d36af04efe8af0278b1aefae78aaef21d3aaeef6663aeed8b21aee34d86aed75c0eaebb647aaebaa917ae975d41ae93b829ae91dc43ae8ee8ca
  | 9, 14 => 0xb0bb2597b0b9e260b0a89a11b0a7ad8bb08f8707b089d073b082daa8b06e4975b06b1331b0554808b0529713b0519b98b0516a86b0490a40b04708ebb033dd7bb02b315db026e32cb025a2efb01fff84b01ce50db00c6102b0080a84b002fb13aff7c340aff7088eafefa509afd8e8f9afcd6c99afc9492aafc49a51afbbd4b6
  | 9, 15 => 0xb1e7157eb1e57a8cb1d1b1cfb1d19b4cb1bc1651b1bab669b1ab930cb1a41574b1a24c20b19e212ab1986a81b195b979b181e669b17dccd6b17835e0b170530eb16eea3ab16be9ceb16b120cb16232a0b134fc09b1138447b10b02ebb106305cb0fc65afb0e95f5fb0e5ea8eb0e51a8eb0d4e2a9b0d40efeb0cea5bdb0c04ebe
  | 10, 0 => 0xb307a45ab2fe2d6fb2f65689b2edaf74b2e4c971b2d901b6b2d85641b2cea357b2ca660bb2c9a368b2bfdb80b2bf8ef2b2bb321eb2b70158b2aad384b2a5cc3fb285fbaab280a990b2778c9db2709f63b26b219cb2612bb7b260594ab25ec389b256c8b4b248ffbcb2457846b2358115b23398e9b22ec078b22055dcb1f7f982
  | 10, 1 => 0xb3f3c585b3f1adddb3ecee82b3eb5d7ab3e860d1b3e7d604b3db07f7b3d93f59b3d23567b3cfc8ffb3c7c84eb3bcccaeb3b94ef2b3a64476b39fbec5b3986a6ab38c8195b38512bab38477f8b37dc7fbb36dedb3b36d7e52b3651d0db359f8eeb3599a1bb3479a61b3399a3ab3388147b337642bb30fa90db30afaa0b30a4f92
  | 10, 2 => 0xb50841f9b5056beeb4f10563b4f0a8c5b4cda9edb4b8f470b4b25b5fb4b25794b4a5b8b2b49c946eb4925b45b48db30ab48b1167b4828c3bb482292cb467fc88b45febfbb45312c1b452ba93b43e153fb4378d24b435829cb4236073b422b5fab41ec6dcb41e5a7eb416fd4db414ebe0b408f1cbb4084121b406ee01b3f9737d
  | 10, 3 => 0xb62c2146b61e8913b61ac6e9b61a1611b616a697b60504b4b6002fdfb6001636b5f44737b5f2b374b5f084f4b5ef00f1b5e730bab5e42b7cb5e22bebb5d9e5d7b5c7876db5a1ae0eb5a19036b59a4cd2b57fd6bbb5720f75b56f057ab56d9b7eb55b18dfb54a8b95b5414266b53ec854b516e09bb50eb4e5b50d5a19b508fe69
  | 10, 4 => 0xb7490d07b7487b66b748716fb745232db73c2a79b73272e7b70864d5b6f158a3b6ea0350b6e61f14b6d9ef6eb6d3e0a1b6cca2a4b6b83e3eb6b38e93b6a69b4fb69e440bb68e9a1fb68c9f5ab679bf4db6799e1fb66a569cb669a288b65a8939b65a7e42b65a57a1b658974ab6446390b63f3f57b63cdc0fb6380477b636de7c
  | 10, 5 => 0xb86107e1b860518db8465430b8452236b844b464b8425dabb830b95ab830b95ab82b7d89b81faa17b81757a7b810b486b8103e6db80927f0b806bfccb7f68680b7f4cad0b7f3b08ab7d31524b7d1ec76b7d18374b7c73c39b7a2977bb7a1f8e6b79705edb7854ca2b76fc62bb7697c46b7585b8bb758061eb74ab9aab74a270c
  | 10, 6 => 0xb99df7d9b9812ceab9746f8ab95917cbb94c3515b94b7dd7b9458d9fb944e8e4b93eb9b2b9333a3fb90770adb8f9efe6b8ef2528b8ecd281b8e69163b8df8810b8db590db8da4420b8d75b2db8c338e1b8be0a1cb8bd9176b8ba9227b8b80ba2b89cd565b88e889eb88bac8db88a91b2b878a9f7b86f6895b8684306b863e071
  | 10, 7 => 0xba80491bba7d3ee8ba7cea97ba777cb8ba73c1b6ba711f55ba6b68c3ba555f97ba40fc7dba3ea43cba3742a8ba2cabeaba2c0f96ba25beacba146870ba0c82e3ba0b7445ba085e64b9f79655b9f19f6ab9edb112b9ec1ad1b9ebc31eb9ebbb3bb9d33828b9d32464b9d1facbb9bf1a8bb9b5b33ab9b183c3b9aea5deb9ac77a4
  | 10, 8 => 0xbbaee0e3bbac6266bba27e62bb9d3847bb998b46bb947eebbb8a1abcbb7a516dbb6ec8eebb65e151bb5b44fbbb572918bb2e1e57bb2d3d16bb268285bb245a23bb2314fdbb1e9051bb1a188dbb140e92bb0a64ccbb08f22cbb037431bae9d4cfbacfbda4bacb42e4baa19c30ba9aa625ba9525e3ba916f0dba85e5faba84460d
  | 10, 9 => 0xbce7db58bce6c1b3bcdfdc93bcdf4453bcde9c3abcdd024cbcd6afc3bcd4f611bccba1bbbc962984bc942a29bc9067bdbc782aa4bc76df3bbc533c02bc52f7c5bc3d546abc2b511fbc28f138bc1e3a22bc179aa5bc10d5b1bc0919b7bbfa4824bbf421bfbbebd4e0bbe02829bbd16876bbd16084bbc3dd79bbc35667bbb4e002
  | 10, 10 => 0xbdde7aa7bdbd34cebdb356a6bda7168ebd916f5cbd8cbe95bd88e2e3bd87b800bd85eb9dbd7fe1f1bd7e88f9bd7bf085bd78690fbd6ac30cbd5f7e68bd5ce55ebd50c171bd496061bd418339bd3fb2e3bd3ad791bd377bc4bd32cf9cbd2ec868bd2bc8f4bd2a9ebbbd1ac470bd182dabbd10294ebcf739fcbcf05504bcee3666
  | 10, 11 => 0xbe9e1862be9cab83be98bda5be957043be8a464dbe8a464dbe8333f3be7eb4bfbe7865c9be71c045be7103b7be670fecbe642cffbe63e5e6be5966f0be57279cbe4f4c22be4a904abe40bc4fbe301392be2b02ccbe27aed1be27819fbe274ac3be1b2a76be1044cdbe03c333be025d05bdf9a867bdf953fcbdedb80dbdea3d84
  | 10, 12 => 0xbfed23b8bfe8136dbfe68f56bfd9153dbfd77407bfd32729bfd3096dbfd2ef5bbfce0cbbbfb7aab0bfb4c040bfb4812dbfa00312bf92470ebf902e62bf8a5186bf8339aabf38ac04bf322d73bf294976bf22f84bbf17cf6fbf1215c7bf0a04cabf06ca99bf038058beccc654becb7df1beb30f27beacf241bea8d703bea34cb6
  | 10, 13 => 0xc0f14607c0ebaaa8c0e4155dc0e3ee93c0d5be14c0bea736c0b99141c0b976d0c0b93c97c09e56ddc09dc014c09db40cc097131bc084b0c8c0818502c05fee7ec05eca06c05882bac047b442c046f75ec0306e02c02b7ac0c0284ea7c017b927c0123d32c00f386ec00de526c0027158bff998ccbff6a4adbff1f2debff16962
  | 10, 14 => 0xc196e6c1c1946322c1900973c1900905c189fa81c176f18dc1748b45c16c848bc16b9841c16631aac1557f04c14c5b8bc144c95fc13fe386c13d0e69c13d0e69c13496e6c12be3d2c12b2de5c128554ec1237a7bc121998ac11bcf29c11a6792c1187e2ac11113dcc10cda11c1060f82c1011fdfc0fe6b42c0fe0c8ec0fb9853
  | 10, 15 => 0xc2bbd411c277f5e2c26e3ff9c26ae5e5c25cc898c2464425c243a8b5c2434097c24299e0c23e5126c225290dc209f852c20880cbc20476c5c1ee29b9c1e847a4c1e69fbec1e4f8ecc1e4f58fc1d79dbec1d76bdac1d0c6bbc1d04b66c1ce351ec1cc6660c1be826ec1bacaf3c1ae040ac1ad6c93c1ac704dc1aa6f72c1984de0
  | 11, 0 => 0xc401082dc3e05dccc3c92600c3c30882c3be108bc3bd398cc3ba7bc8c3ba26e9c3b9c1ebc3b17c83c3a944c8c3a7309dc39a3ff6c3946109c3911b15c390719dc3905722c380ad1bc37ef0c1c37b90f9c36befa4c3683b10c349b951c342ed5cc33f4d86c33afd2ec316de79c303e6fcc2ff4977c2f1bae8c2ebd497c2e80c82
  | 11, 1 => 0xc52ab94cc5284c7cc520a2d9c5167676c50d9113c4f8a4f5c4eb8e2cc4e624b3c4e463b2c4ddb593c4d9639ec4d458efc4d448aac4ca8d65c4b0d243c4a7381bc4a4e3a0c49e89fcc48fcee3c4842a5dc464266bc45045bfc4431451c43f3834c43972c2c42943a4c4249436c418c7a3c4169eb5c415e327c41254dcc404267c
  | 11, 2 => 0xc61de4d5c61cdfddc61aaa8ec609b076c601b74cc5f91f0ac5f0f0d5c5e2f775c5dc647fc5d77b1cc5d6286ec5ceeb41c5c8555dc5c7a163c5b69068c5b5024bc5af21ebc5a68987c5988beec5980a4ec58f1e1fc583e36bc57a68fcc56d593cc567f8b1c56644cec5642a46c55db30cc5518affc54e2ffbc5493c54c531851e
  | 11, 3 => 0xc7589212c7576e92c74db1f1c742007ec73a34a5c7300820c72cff26c7153d26c6fec65dc6ec3adec6ea878ac6dcd74dc6d9f547c6d348fec6a324b9c6a08f1ec69f02dfc69a7945c68981a0c67b85b7c66c8cefc6694dbac6651086c6644010c660a4ebc660848dc65a6094c655b418c6516c97c6514708c644ff61c63ed23b
  | 11, 4 => 0xc87d6671c87ac835c8748319c8748319c872f25dc86f0ac0c86342f0c84d2e38c84a8c20c838e442c83780dbc8306266c824333cc822bf9bc821c892c82070d4c81a5ca8c813b835c7f84d21c7eab5edc7e95949c7d3e2acc7d21dc8c7cc97a7c79ceeacc793d440c7850255c77af327c76b9611c76b85eac75f3c38c75e95e3
  | 11, 5 => 0xc965f398c95e4810c95e09e8c95b21d3c95a8cdac956af9ac9543d75c953b85cc942e7c0c9372f45c92f5d6bc92e26f9c926ecc7c9230840c9114a00c8fdec93c8fa651dc8f94458c8f6a2b5c8e85e68c8d941d6c8d21619c8d15d06c8bebf4bc8be7693c8be4be1c8be4be1c8ab5d5ec89ea8ffc899d753c8988fa2c88bc82c
  | 11, 6 => 0xca4e6fe0ca4be823ca4b5a8bca4a3dc2ca40335aca2beccdca24d339ca1e735aca125d41ca030c86c9f72223c9eb6809c9e2084bc9d92cccc9d5ad9bc9d32cbbc9cc900dc9c16960c9bfa92ac9b63810c9b11734c9979d2cc99635b9c9903a9fc984d597c982f445c981b232c978eb67c9754269c9717e47c96ea33cc96e8f5b
  | 11, 7 => 0xcbaa3e66cb68cf5ecb60c60dcb47239ccb3d7046cb2f46b8cb2bd4aacb201d22cb1c01f2cb18dc54cb0fc824cb09fa41cae1216dcadbfc00cace6400cac42898cac133bacac05efbcabe7c4fcab8cd29cab3cc13cab0545dcaaad0a5ca9b6b05ca87a39eca874915ca71a686ca6c7cd8ca6bc12dca6bc12dca5600c0ca4fdf37
  | 11, 8 => 0xcd396c84cd319b0fcd262375cd22d749ccfd05deccea34ebccbda628ccbb0510ccb1f12accb0b384ccaeca11cc9b8bb5cc9b0c47cc7a5bf9cc72039bcc712a60cc63d00ccc6217cecc5f2b13cc5ef30bcc595962cc568f4fcc28dc96cc1aa0c5cc15ac80cbdbcf57cbd50d94cbc6ace3cbc3ac78cbbaa810cbb402bdcbafb314
  | 11, 9 => 0xce7d6373ce6d67adce5ebb41ce505a90ce489a19ce4040e4ce3c8978ce39ea89ce36dc5cce27f03fce272049ce265004ce15b215ce138f55cde9f2c5cde6334acde0c8abcdd7a0cbcdd2dbf9cdcc86cecdcb75c4cdc54888cdb7c663cdb30171cda8944bcd89d9c4cd739b16cd71fa9acd718542cd5f81f8cd435f37cd41ed7c
  | 11, 10 => 0xcfeb5b75cfe91e71cfcb96f0cfc804adcfbae6e5cfb9ff17cf7af698cf753697cf6cf9facf6afa99cf64c69bcf6426cccf632806cf618b26cf4a0595cf40532fcf21f988cf1e9f49cf13fb97cf0d2d7ecefe288aceebafdacee907b1cee87be5cee0bb26cedd9047ced3f173ced2c470ceb16917ce979268ce89e9d6ce856c04
  | 11, 11 => 0xd10db52ed10c6bd0d0f05ebed0ede583d0e06402d0cad7b6d0c9770ad0c0db9ed0c0db9ed0aefb1ad0ae65afd09e06abd09c64edd086cf10d086489ed084ed14d084e9efd0848493d07c66ffd06e6307d05b4c01d0586ff6d057dedbd0506760d04c7f0cd0475585d042746bd03d4405d0357983d00e9b99d0080dedcff73679
  | 11, 12 => 0xd21605c5d20f8452d20a3b7cd20909ebd2087287d20785d3d1eea4d9d1e229edd1db6addd1ce52edd1c7dd57d1bc52bfd1af7549d1abc714d1964eb0d18407bad17bdb42d171f6eed168c2c4d1649d64d1583dc0d1525301d14f9bd5d14efd0dd1495a00d13ac532d138a2aad1314e59d12f0ae1d12c9577d11ab3f6d1101ad7
  | 11, 13 => 0xd342cb08d33a96b5d338c208d3370f3fd3331252d3182e3ed317142fd3153ddcd3146851d30e141dd2fd61bed2fabed6d2f1c343d2d939fad2d87c0dd2c2b8ead2bf9662d2bd3bd7d2b5679ad2aae589d2aad374d29d4b70d29aabaed296941ad291333ed280674ed26d8734d25fb4dbd24e916ed244510ad239fd58d21ee7f4
  | 11, 14 => 0xd4ac19b1d4abf0ced48ac871d4847fffd46182c8d45d251cd458b506d4536e75d44df1efd44b8cdbd44b5bacd44102e4d422d14fd41d0e29d410045dd40ba984d40732cfd3f37efbd3c89163d3c442e5d3c28df5d3b9186cd3aaa217d39cea41d39c094ed395a1a4d3725b40d36f0de5d36c026bd367b3a1d3647daad34516d4
  | 11, 15 => 0xd5e03e1fd5dea80bd5d86c59d5d815d9d5cf2c75d5cd651cd5bbe06dd5bb6357d5b2576dd59bb7cad59917fbd5978e50d575e2d7d56d2651d56b5a2fd555579fd54e7fedd54e3e69d54378f0d540b678d53e541fd538ca2bd5314f46d5095162d508f7dbd500007cd4f78876d4e6a646d4e412b4d4b62cc2d4b28b73d4b0367b
  | 12, 0 => 0xd6990a5bd6960738d691690fd68e17b0d689e10cd6806a65d679e124d674bdaed674bc38d6700813d66d5398d66ae94dd64e222dd64a210fd643a4b0d6432f0cd63c5809d6391d05d638857fd615cb53d60e9184d60d70bfd6087982d6074e10d6074082d60105d6d5f98b40d5f7def0d5f6b3fed5e451c2d5e43ff6d5e258ba
  | 12, 1 => 0xd7a62fd3d7a0d00cd78e6365d77fce13d77c83a6d77ad1f0d76fc31cd76d8f5ed7682aabd75b43a6d7548774d7539dd0d74697d3d72bce1ad72a50aed728b0e2d7277235d7268e46d70aee40d6fcd30cd6fb5425d6f2eb53d6edb98ed6d2db9cd6d1f5c2d6d0e839d6c9d465d6c78eded6c51b60d6b7daf3d69d0764d699de75
  | 12, 2 => 0xd8de5a0fd8dd72ebd8db92d3d8d7e2e0d8d43845d8cfb7b9d8c1cabad8b81c35d8b734a6d8b44957d8a75f1ad88458f1d87e907ad872928cd86ea889d85de92ad8507246d8428c80d841619ed83d1449d83b017dd8211166d81eb836d7fdbce2d7fc559ad7d70991d7d040b5d7c90198d7bf558bd7bcdcf0d7ae85dbd7ae36ef
  | 12, 3 => 0xda1c2b38da121ad5d9edcba8d9e3d636d9e365c9d9dcff33d9d99fa2d9d62c4bd9c48050d9af581ad9a8a06ed9a5a3c6d99d166cd999aafbd98bfc8dd987923cd9839b1bd9792261d960e715d957be34d94bed83d9377d13d91d3487d9136396d90ead42d9085a00d9076a69d8fe4685d8fbd79cd8ee38f7d8ea582cd8e4914e
  | 12, 4 => 0xdb265feddb1d9650db1b6a21db1a0edadb175336db029020daf7ce46daf6acfedaf01f6ddae0546bdadff04adad81e3ddacfe7cedacfd15edaccca9bdac7efd0dabb8301daa6cc5cdaa54743daa3ea57daa1fcfdda9f0b79da9b164bda8944f3da867ae0da7a1f4cda729cecda713306da6e933bda6e90bbda47f5cdda24ee64
  | 12, 5 => 0xdc63de6fdc5f6eaddc5e9d8adc5e6c61dc4c1ee4dc478cc0dc437ae6dc358893dc1ed40fdc1db169dc12c4e6dc0af3fcdc0a1cc1dc09f0fcdc046122dbfe1852dbf87815dbdcb1b8dbc3d911dbc0fecadbaf9e39dbaa7dbadb9f8984db929125db88dadfdb87ea87db7115f3db6af5e2db593215db4d9fd7db42ebc3db35c470
  | 12, 6 => 0xdd9b6918dd9aeeb9dd7c1ae3dd6a007fdd55455bdd51e774dd4b8805dd4031dbdd3b241add1cf84cdd19e7ebdd186776dd1424aedd141010dd0d7b48dd0b7e1ddd0700dadcea20c6dce9e0f9dce65983dcde2507dcd84e7bdcc36a75dcc2d187dca822d2dca7c34edca429d0dc9131a5dc87d42edc80d313dc7de2f2dc7191a9
  | 12, 7 => 0xded1905ddec46c89dec31be8dec1920edeb86d59deb6ebd9deb5176fdeae8a96de9e8786de85b77ede842f7bde819a9dde7f81fbde661ebdde5691a5de4fdfccde34e68dde202ff8de1dbdfede1ca882de0db70bde09838cddfbcbedddfb8393ddfb46d2ddf88fc8dde15df3ddd9e14addcb4465ddc4b819ddc3f101dda363b7
  | 12, 8 => 0xe01ec38ee0199fcde0117c36e008f296dfdfa2a9dfdbac10dfc6f966dfbce1c3dfbbc8c0dfb9ba92dfb86289dfb55b9ddfa443eadf8f4002df882acadf849824df64803bdf4f684ddf4b30eedf441302df416bb6df3eb41adf2ffe9bdf2af3dcdf06fc53def334ecdef2da63def0c72fdee8e6c7dee13403ded5d18dded3f9ce
  | 12, 9 => 0xe1577104e15727b3e145c568e1423f95e13f895fe1368e30e126965ee125574de1217f9ae11dfc85e109258be0f18ed8e0e15fc7e0dc9022e0d62036e0d38714e0bd8d03e0bb3a7ae0b78694e0a45a47e0a13cd8e09a63b5e0953bd1e08e6bf0e07d92f0e06a076ae057f395e045d04ce042b308e039b021e02a4f67e0213680
  | 12, 10 => 0xe2a6cb20e2a49c28e291e152e284db3ce26f02c6e257f877e23f94aee233806be20a77a0e20598ffe1fee00ee1e82e4ce1dd8be8e1d52800e1d4529de1d39f4ae1c03c2fe1bb531ce1af1523e1a643b2e1a44576e1a2382ce19c7317e198e5f4e195c3e9e18b5308e18219ade181f4ace1813e4ae17d55f9e170d745e15cb0a9
  | 12, 11 => 0xe3eb3f1ee3d73919e3c86030e3bb6f06e3b49442e3abb9b9e3a0cc8de395d784e3959fb7e394c4e5e38d8ad6e38a3097e386a36ce382867ae37b4d59e376ae36e375ae41e368d1a8e3504e10e34a3481e34330f5e326231be31cfa77e314710ae3092e30e2f9dfa5e2f57b24e2f56143e2e2e544e2df1d36e2b86529e2ac61ec
  | 12, 12 => 0xe50b1e66e509cb8ae501e153e4fb5c2be4f7f13ce4f000aee4ef41f7e4d8e858e4cbd06fe4ca8980e4c94e7de4b7b632e4b6cec8e4addd28e4ac4562e4ab9de1e4aa57d8e4a9591de4a3a800e488c8c2e4731a9de467dfe9e467b19de4618955e461558be446bba3e43cbccfe439f550e41873d4e40590d8e404188ce3f82c37
  | 12, 13 => 0xe5ea3beee5e1de22e5c9ac3fe5c01ea5e5b78a15e5b1ad0de5ae2fa0e5ad96fde5a6a9b0e59d96d9e5997427e58f06cae58e4d7de58a3997e58425cde57f48f9e57f464ee57bac25e57703d6e56989b1e5640b54e55dcc93e55a4090e54852fee544b869e541c8b0e53833d7e53624a2e53492bbe52fbd02e51cc283e517c753
  | 12, 14 => 0xe6ffb2cce6f6029ce6f4ef21e6f028f1e6ed9d6ce6ecde9be6d6d791e6c7e01ae6b942bde6b51996e6b27bb2e6a715abe69abfc1e695105fe6858c30e67a9c29e67a2245e6755a27e674ae4ce6749b39e671dc28e6507e14e62d4b44e623ea1ae6230491e6216717e61badd5e6185048e61467a2e60dae41e5f93f11e5f472c8
  | 12, 15 => 0xe7e884c7e7e3e801e7debfc4e7de26a9e7da9f33e7da1bafe7cdb08be7cd01fde7b30667e7a4ae43e7987e26e7922cdde79099d8e7901614e78e12a2e787bb6fe7878f1ce7842708e782a57de78022cfe77fa2cee77232fce76b209fe7569037e7515e97e74bb371e728cd25e71d78ffe7179938e704712ce7046d52e7033886
  | 13, 0 => 0xe8c57394e8c1d16ee8b63bb8e8b1a64ae8afb846e8abc5e6e89aecfbe890fecae87d46e9e879f257e86e094ce86a68a0e8685e83e8614020e8574e26e84f9168e84c6640e848c7c9e8420666e83c1b59e83c056be8262a72e82012b6e8163365e814ea49e8141c73e80ec238e80132f2e7fcbb6ee7f8c228e7f275bee7eefbc0
  | 13, 1 => 0xe9ea9812e9d3b75fe9caf2e7e9c30a42e9bcc7f8e9b92ddce9b873dae9a794c4e9a45b79e99ef5d0e99c77b6e98a43f4e98414e8e97cda20e976c802e97471bce96542fde9535d48e938544ce9362641e9335c5ee92a4b01e91e1cc1e90b5f71e9089076e904cab9e8f659bfe8e1cba7e8d64046e8d4993ee8c84afce8c769a8
  | 13, 2 => 0xeac53844eab5c499eab157f3eaab8522eaaa32a9ea9d5a80ea992264ea815dc6ea814c7dea805a00ea7a22d2ea79020dea696927ea693af3ea62c0cdea545572ea4d621eea35eb22ea25bdb9ea237738ea1de8bbea0e2a67ea0c4137ea0bd1feea04a949e9fffe70e9fcd2eae9fb81a0e9f3c4a2e9f2c8c5e9f10ce8e9eb67c7
  | 13, 3 => 0xebe992f6ebe3fb48ebe023c9ebdf7fe0ebdf3365ebd71185ebd2d777ebcd6b15ebc459a9ebaf6758eb92c68feb8f85f7eb81e587eb7f8833eb73ee43eb64abfbeb5dc9f1eb4d0c5feb4410c1eb40d967eb376024eb2e7e61eb2a72d2eb28d592eb241ae9eb16c7a4eb03f199eaf9a8feeaf1b56bead31309eac9744feac8030f
  | 13, 4 => 0xed1f3650ed111ae8ed0cdf59ed08cce9ecffe818ecfbba79ece9466cece6a109ece3dbcdecde23daeccc28b7ecc5ec2eecb88edeecaf4ffeeca692cbec9da45fec9a45b9ec97f1e3ec964efaec8ace0fec82a3f3ec71f567ec6b98cbec610b48ec5c4ec5ec5bac30ec51aba1ec50f171ec384d12ec351536ec286e3eec0bf865
  | 13, 5 => 0xee18e903ee12a065ee125f70ee0d3015ee029bc7edeac3b7ede9f81cede4728cede28a0cede232f3edcd18e2edcc7863edb0f00fedacde5deda69c56eda336bdeda18b33ed9c6e4aed9a43e3ed91fb2fed8d6c4aed7e0737ed72db69ed6768eaed623ed9ed576879ed50229ced3aa938ed2af69bed29d8c8ed2766c2ed26b3d8
  | 13, 6 => 0xeee5b09aeee354feeed9f95ceeccede0eec1db6ceebfca0ceebf26d3eeaf2ad3eea498c3ee8aecdbee816442ee809499ee7c80dcee7417ddee720066ee6fad05ee63aa4eee628b0eee59dcdcee588651ee54fedbee5098f2ee4ef717ee4761d3ee3a00acee35619eee2db44cee2cd47cee233208ee2254bbee1c3300ee1a8489
  | 13, 7 => 0xf01e81e0f013e11ef01091f5f003dfd1effc90fdeff8083aeff68351efef6f06efec47daefe97617efdd6a80efd06f1defc8be71efbeaad8ef9f9ea2ef9ee1eaef998632ef8115f5ef772922ef6e8538ef6b2973ef5c7046ef5c6009ef584112ef40de6fef377967ef147c28ef12fc8aef125daaef11b5c5eefb84e0eef5ab3b
  | 13, 8 => 0xf13fe41cf13ed332f113e2edf106b7baf10438f5f10013fff0f380d0f0f28d75f0edf0e8f0ed197cf0ed0669f0e97440f0e8f00ef0ddd751f0dc2056f0dba0c2f0cfd531f0cfcf49f0ca339bf0c4bac6f0c3129af0c1cce3f0b88693f0b6293bf0b31e0ef07bd7aef078daeef0768653f0723d74f04756eaf02c0636f027c22c
  | 13, 9 => 0xf242275cf23e2bd4f227d5f8f214a499f2123b19f2102f20f207135ff202eba9f1fffa4cf1f852dff1f780c5f1f0e833f1e38bcff1da9b14f1d1cbcdf1c2a984f1c23685f1bf2520f1ba1c28f1b301c3f1a6b568f192ffabf17fb5fcf1729228f16cd6eff1689421f15de2b0f15265a7f14d5928f14cc09af14596adf1435485
  | 13, 10 => 0xf34eab76f341f10af33a239cf32f282df32aa811f32a8c2cf31c5eb9f31670d8f30e164ff30b7aecf3098a0bf305ad8bf2f0a006f2f00331f2efa602f2ec498df2d19fdef2bb6676f2acef5ff2986354f2944ed2f289ee59f2794859f276331bf2674b15f26714e1f2654556f25cd4eef25cb913f258c791f2542255f24fb2eb
  | 13, 11 => 0xf4953326f48bf72ef485760cf4741a6df4707b6cf4574fa7f453c831f43823e1f42a51a5f4275a0ef425da9af41c6bfcf4042d90f3fd68b8f3fc8593f3eeb199f3ed295af3ebb669f3e522c0f3dfcb13f3cea1bff3c278b0f3a76c4ef3a20e0cf3984a1ef391fe90f3819429f3743e4ff362c0a3f35b064ef34ec96af34ec718
  | 13, 12 => 0xf5ad59d9f5a7b74ff59c1d7df59aae10f58a9beff58895f1f581fc2bf57cd914f579a5c5f5718b9df558b8b6f5588de7f55851dff54d8809f54cf115f542f220f53a33b4f52eb9f3f50b39f2f5075374f503e01af500cd1ff5007fa0f4ed56e6f4e2ad88f4dd5c89f4c7188cf4ba9f95f4af1b30f4a486caf499db61f497a88f
  | 13, 13 => 0xf6c3e90ef6bfbe5af6b43d33f69e8d1ef69c8111f69a5c8ff68a83fbf6883e61f68705bbf684e2faf66e9bb5f6609f31f6609b66f65f6de4f65d092af6588ef9f6574710f653bf9af641b8e5f63648e7f63529abf60a8ac4f608606bf6000147f5fdbde7f5eaa733f5de1bb5f5dd7b83f5d9c9f9f5bff492f5bae514f5add0e3
  | 13, 14 => 0xf8272a33f816d546f80c3ee9f8013105f7f5f9aef7f14c19f7e2bbf5f7db1b5bf7d35e9df7d27c4cf7bf66d4f7bbdf5ef7b5c5cff7b44128f7b21f98f7a361cbf79c18b3f7928f6df78fa8e8f7877206f76769f5f7641c12f75227bdf74ff1e0f7428582f73758bcf72a3dbdf728063bf6e1b960f6d97a82f6cb6baaf6c74f81
  | 13, 15 => 0xf908cb4bf904877ff8fe1ff5f8ddae00f8dbf201f8da03c8f8d511d5f8d318e9f8d26522f8d1c826f8cbc00af8c51192f8bc2181f8b72993f8b3687bf8ae362ff8932ca9f88f0faff88dc20af88c7a22f888c956f8752c01f8668210f8630575f859363bf8545dd7f84dd44cf846e4aef83c9dfbf83494daf82fea01f82c2a18
  | 14, 0 => 0xfa490579fa436db4fa2f2740fa2ee969fa20e053fa1cac61fa19c0eefa123afef9ffd21df9f98962f9f86fb9f9ef9452f9d822a7f9d13910f9b3e44cf9ab251df9a1b5f0f99fbbfbf99c43bbf9918b68f97dd5e5f97c7a6ef97c5888f96f16cff95e1bcaf93761bdf933dd2af932a71af917d6b0f914d06bf9114daef90a4087
  | 14, 1 => 0xfb567ad6fb558327fb537443fb429ecbfb4268dffb2e02a1fb2d6204fb136ca9fafdc279fafc3afbfaf75e1bfaefca07fae8a4c0fadf8721fac5de34fac4810efabb2d59fab28f52faaff994faaae569fa98ef29fa96ed10fa95a758fa8e7a38fa8dcbe2fa859efffa7ff8f0fa7687dffa6f7c70fa64d05ffa4d60f4fa4ad27a
  | 14, 2 => 0xfc7e0176fc7d01f1fc6d13a1fc64f2b4fc616b3efc4ff5ecfc3941d9fc3536dbfc3429ccfc32358bfc3049fffc29aedafc265e93fc1b1aa4fc183d8cfc103f91fbfeaceefbfc63f4fbf082a4fbe80a64fbdceb39fbdaefbcfbc22185fbbddc79fbad8550fba0ad7bfb9641ecfb74a4cbfb704861fb649595fb600734fb5ed100
  | 14, 3 => 0xfde35fe3fdddaa11fdd6cfe1fdbad6c2fdb029e1fd9e155cfd90dd9afd8b49dffd72214bfd6dc551fd6c8fc1fd6c3c1afd612f8dfd51f9a7fd3763c0fd33dc4afd3227cbfd22448cfd18691efcffd672fcf47513fcea620afcdb80e8fcd4f74dfccdd539fcc70423fca4bf61fc90ac8efc8623c9fc7f6596fc7f4596fc7e5f57
  | 14, 4 => 0xfed322d3fecd3d27fec9fc46fec5b677fec4aba4fec2c361feb006c7feaaf5e4fea0de41fe98b90ffe95b591fe94a8cffe8ccc5efe7b2630fe74f0c3fe730a63fe6b6602fe672233fe5b7ee4fe598909fe5319fcfe4eb533fe351e40fe3311bdfe2f2d6cfe2f18bbfe291cc2fe1f6009fe1bf8eefe027c2afdf5a5a6fde82d1b
  | 14, 5 => 0xfff94eb5fff6fdfaffea6374ffe9f6cdffe70827ffdedfb5ffd58b56ffca87c6ffc778b6ffc7594bffbec220ffbb5d50ffa94d87ff97ae53ff88f7fbff83dcc8ff793a9dff5b45e4ff58c2fcff48d7ecff3db608ff2a7867ff278660ff195fd1ff0f907aff00e025fefe8418fefd9bfefef749b7feecef14feecddcb
  | _, _ => 0

private def cutHash (i : Nat) : Nat :=
  ((cutHashPages (i / 512) (i / 32 % 16)) >>>
    ((i % 32) * 32)) &&& 0xffffffff

set_option maxRecDepth 10000 in
private def cutCodePages : Nat → Nat → Nat
  | 0, 0 => 0xa3f000359e000e09793c0025a3a8f800a4a769d000000b4be001ca2badc002a532bd80088e705f000704825e00000247f800400794f8009e9389f0013bce0de000ed1707d590f80ce58000007e9f
  | 0, 1 => 0x12b9593e000001a7fc00000601fb7738266ed90b000b81a002764003c002b2527d8003a84b1f0013621ebe002620b47c002b2328f80090b16df0009711fd60000034afc0022e383e8008c4769d
  | 0, 2 => 0xf746de747e27c003c003b4564f80000042bf001300febe002001bc7c004426ef78008109f6f0013882abe704db19bb4003d3374f80047e8f1f000ed4da7a000cd9937c000007d3f80090b0f6f
  | 0, 3 => 0x1360b83e002711da74003b5519dab24e28fdb0000028f7e00000067fc00000503f8009df0b6f000000d5fe000768cbf80048d89ef8003a8321f0000011e3e00223a1478001971f1d80065019ef
  | 0, 4 => 0x135849be00289ce27c00269168f8000009a7f000ae80e3e0016f8b4bc004d83b4f80022219fe0010194cbe0026596c7c00000114f800000227f0010b4825e000002c7fc000003f3fce280cac8f
  | 0, 5 => 0xe4949b6000e094dbc0025c3a97ca35323e2b00000291ff3895d27a6c001d40faf80076aa25f9470013ece00204170b40000091df8008f232df000000a2fe0014a91dbc00000897f80093a751f
  | 0, 6 => 0x5647045a1eac9301c13dee9d4382780088e2d1700113d587600289c08be77ce2574d8003962d3d000980e5fa0026ec857dc919b196e800450852e428750b83800161ab27c00332564f80088c139f
  | 0, 7 => 0x7c4f73e0026dc423c0039a097b8000005cff00000272fe00227aba6c004000f8f800382166f0000001dfe0000013cfc000005d7f8000000bbf0013bd61760000045c7c002681c8f9d4382318f
  | 0, 8 => 0x62470465da750b80b4540023f46dd80000134bf00000007fe000000a0fc00000429f80000096ff000d4146760020025c7c001d400ef800650852f000001817e000ea8673c0052a3a8fca34fa7067
  | 0, 9 => 0x697e002232a57c000002c1f800a1a77bd000f74cbbe00286c007c0044206479d42e8099d00085088fc002321da74000004f9f80000036bf00113db35e001ff35cbe712b21f0d8004a432fd
  | 0, 10 => 0x10b4b45a0025c0593c00295168f80066e5c1f0000014afe0010a059b80042d565780000015ff0010016c9e002309be3c004cc2f0780069e643d7ba9f433e6001e8a7ddc0036b6b2f8000013aff
  | 0, 11 => 0x3a87047c1e001eea687c004a3527d800000769f0000018dfe00000298fc0050281b7cdf800474f0010b42cde002001747c00420800fb66564706b3826f8bc9e0000023fec00394533b8003a86c5f
  | 0, 12 => 0x88f01a001e0024f4797e712ba564d8009f3018f0009811d76000004fbfc00000520f800824072f000ac90e3e0000013dfc001fd3f4f800574704b00000187fe00000484fc0034f3a8e8000011cff
  | 0, 13 => 0x12459bbe000ec0f87c00312564fab21f03b5b00113d9c3f37ce091d3c004ef8f2fcf99c4af9b001000acbe001592937c00305383780016816670000012f7e001f1b43bc004003c07800000513f
  | 0, 14 => 0x3a8704cd9e0023b400bc00447686f800650752f9472153ee6001c1328be322b21f0d800382246f000000f0fa0020036b7c000001f9fcec3826f8f000002287e00149a7dee51c00168780053264df
  | 0, 15 => 0x1001e33e0025c05e7c000002dbf80087e3e1f000e39c05e000004d87e000cb18c78003a8447e00000249fef01590f86c001971f0f8003a82d1f000000ea7e001301d47deea7d4299800000e0bf
  | 1, 0 => 0x12e242be0012e0cbbdc9214168b000000c7bf000dace0be001591117c0044f3b5e8004fa46330012153b5e0010a17478005023b4e8005265c3900000000fe0026fc007c00392154fce280c9f4f
  | 1, 1 => 0x22dfe001590593c00000661f80033665df001330e0de0020017f7c003a73a8b80000004ff800d0c7c36001340f87c003b2168f800800ca1f0004d87c7c0000002a7c004763837800001075f
  | 1, 2 => 0x9f6f753ee600203067be6c1c1196e8006a6706f00000235bf38a031703400338382780089e9e5f0000005afe0000015ffc00204406fd0d9c5030f0013fa713e001082047e7144f38278008b62d1f
  | 1, 3 => 0x113c635e001b5a147a604011683800000907f90a70465da0000041cfc00000461f800a3f36df000c8cea3e00000376fc00174168b80000119bf0000012d5edbcea0cb76714063b468009be705f
  | 1, 4 => 0x6f8b83e002261d47c002ff337d800000bc3f9c4e505c2e002712c1ec000003e7f80000107ff0007042ade0000044efc00000821f80088e9c5f001389353e0013419b7c000003d3f8008f2ac9f
  | 1, 5 => 0x100157bea654a9c13c0000004af80088e4c1f0000013abe0013b2757c001c12e16ce24fa3e1b000a94b87600265bdd7c0047c564fbdd4fa7533000000a67e00251b2cbc0027145de800724a45f
  | 1, 6 => 0xca192de0000019afc0042d4fb7800a26706f6ccac8e09f3bcea0cb740000066ef80000114bf00137d0a3c0026da527c0024b1f1e8009f2ae9b000e487a3e0019bb283c001da3836d025643e1b
  | 1, 7 => 0x9e4e09e001a6a797c000005b5f8008fb018f000ac82f3e000000b8dc00000a17f8009402d1f000000bc7e000004e3fc0000064bf8006d62d170013745a3f38a51aba6c002331f0f8009b619cf
  | 1, 8 => 0x137c5a2e00216970b400485564f800564385f000a3ce0de000ea16c7c00000475f80075c2d2f0013186dbe00000361fe7127d336d8004fa17bb0010190a5e00237a687c003c0763b80076aa4fb
  | 1, 9 => 0x925233e00265ab57c0000099bf800000ba7f000002797e00277a5cbc001b4065e800001477f000ef0ca5e002594857c00000034f800000db7f000001687e001f83e97e712ba4fad9c1196322d
  | 1, 10 => 0xa301976001d627ddc00392114f80000032ff6866d0d75a00000244fc00397564f80080c5c0f800ddc8e9e002429bebc00000173f80065032ef532750e09e00129a3fdc002f438378005646c9d
  | 1, 11 => 0x21e7f01a0011d3c004dd646f80000070ff0012e003be001c98f87c003776b2f80037c474f000f9d945e000888cbf8002531d5b80074c32f7001018ed1eac8e08f8ac004e2818f8009963e1f
  | 1, 12 => 0xa4b388f0ba000004e47c00000689fce2574769900113ce43e0015912c7c002ba0cfd80069e707d000a3144b713cea1cb750a170169a0007a60c9f000002967e001d6911fa712ba2e0c80054a476b
  | 1, 13 => 0x111c8ebe00000336fc0044287f7c858f2a64b00132ccdbe66c7c0cbe00029932ef80000142bf000e65593e001f4bdd7c001781976ab23a832dd00000260be0013e92cec0050a6517800877001f
  | 1, 14 => 0xabfe001eea697c00000353f80052a3e3b000d98ea3e0028b1b4f4004c013cf8008129c6f0000002dde00000340fc004063a978009471e5f000f4c3a3e001590c87ddabae56478006703d1f
  | 1, 15 => 0xbf7e002714db7c000006dff8003ee2d2700145946760028fb5cbc002e55c4f8005329a1fa3f000b81e000ca0cbf4004f93b5e80087224ef000001bafe001b5b437e710f8196f3776d6704f
  | 2, 0 => 0xdf3e001ee9cbf400392446f800336583b9f3388e09f001bb91179592142e0e0009c4b05f0011e53ebe000002f1fc000009cdf800564972f000bfd4cf600199299ac004e2368ec858000c8f
  | 2, 1 => 0xecc5a3e002620f87c0029935fec0037c32dd00138946360026fb437d591c118c7800000a97b00101a003ef75591c13c0039247fd800574853b000001a77e002231c87deea7d3a8bbdd4fa32f3
  | 2, 2 => 0x9d7c001b39cbf40000093df800000453f00138093be00000385fc004b8168f8006989f5f0000025c7e0000027afc0045d37cf800000ca9f4e28fc65f20013c98f7c000007c7f8009c40c9f
  | 2, 3 => 0x37e0000032bfc00425564f80093c447e9c4ed55d36000004effc0040026cf80078cf0df0009e47a3e001342597c002b200ef8008f25c1d00125e323e00000037fc0052a564f8009deca2f
  | 2, 4 => 0x3826f865bb388ed1bf34000002f2f80080c705f60a75065ba000001a4fc004ef223f0005745c1b001020195e000004b67d59170168a800000a0bf000d794cbe00000104fe1ac00428700072aac9f
  | 2, 5 => 0x1935e0000042bfc004080d37d1690b000f000dad38be001eea957c004cb02cf9c11962d2d4c070465da0026d8ed7c002691f0f800000ca5f0013f8e0de0026219b7c00400396f800574769b
  | 2, 6 => 0xe40cbbe00000082fc0026a383799b32e3e1b000000aefe001b59307d590d8054d8000008a3f000c68d67a0010820c7c0000038f78007e0751f0014926dbe002651687c004db8c8f8003a8221f
  | 2, 7 => 0x767f361388cb740000016dfc4f884a96b0013895f360020321478000009bcfc2d8545c0d000c61593eac8e08f83c0012c197f00080012df00138a05be00242aa5bc0000080c78003963e3d
  | 2, 8 => 0x974e0be0026f9307c004853b4e8007240a9f000ec8443e0015d0677c00000167f800000043f001388f0be0015d1d4ec00269336fa7d3823e2b000000287e0026fa717c00337368f8004aa8e3b
  | 2, 9 => 0xce0b83e00000049fc001d418cf8005642d1f000001597e001592607c0006b0ce7ab238266cf9def753ee6001942b2bc001cb337ea7d3a832dd000000273e00265a997c0000029bf800001257f
  | 2, 10 => 0xe39343e002001937c003371f0d80032e641f000a547c3e000f70677c000000b3f800564447e00000014fe002714083d3e9c133758000010b3f000000bb7a002030cbbc00406168b8004fa427e
  | 2, 11 => 0xf653eee001dea936c0046847fd8002f00c8f001389ae5e000ed1bf3e001c10ce7800001235f000001757e002412ba6c00400038f8006c6705f00128d3eee0000021dfc00392130f800780e8f7
  | 2, 12 => 0x768b87a001720b4cc0006b05c78007248fdf000ae90a3e002814db7c001780b36800947082f00116deebe0013ea5cbd890f8197d51f8bb000f0012801ebe001ae3593c00000061f8008007c5f
  | 2, 13 => 0x127fe0028fc467c00000056f8006ccacbb0006f8bcbe001c90f17c00326564f800001027f0005140e3c000e09937c00295336fc855643e1b001382323e000000d4fc0044f369e8000009b3f
  | 2, 14 => 0x9e4b83f388ed1c13c00392272f8005260cbb800850339c001d7088bc0036b23af800000ac3b9c4704b81e00227a8cec00323564f800724445e9470007c1e0021e8c6bc00000641fb433a86d1d
  | 2, 15 => 0x115d4cdf38a2791d3c001d4300f800898ac9f0013114cbe000002ba6c003cc792f800554751f0006d0d77a00227bd37c0047288cf800a3e841f0010d6193eeb13e8f8cc0025c2e16800000ae5f
  | 3, 0 => 0x130200bf28e0019b3c003d94f2b80088c19cf00000045be002712c46c004006b87c00428704f00137c8ebe00000305fc00000203f8003860c8f000d3d38fa9c5341c13c0051f980fbdd5649f73
  | 3, 1 => 0x9251ff6001d90f87c004476eef8009b076bd00000048fe0023235cbde0293520d80062e9f5f90b000359e0013f032ec004ec37cf800000335f000000e9fe0010a01c78e08f819774e280c0c8f
  | 3, 2 => 0x116d553e0000037afe0029538278007dcac9f0013be035e001080673c003c06b978003826d2d00116c7c3f38a169703c00406686f8009b6706f000000aa7f0005a0671c00000957f80088419ef
  | 3, 3 => 0xae865f6002600673da1b131f19800000f3bf00138835be0006c0b45c0006704c780088f019f000704de7a00000453fc000005aff800000253f000c8d903e0014ca697c002991557800700d0ef
  | 3, 4 => 0xb3c15365c06b8b4c400516527dcf79c4704f0000021f5e000e0832be42c4f800780038205ef000940ea3e001461c1ac004a36517800800d95f000ac8b63ea654a91d3c002ba3a8f8006309f5f
  | 3, 5 => 0xe51592e000e09bf7c00000201f80053272fd00138801bed98e08cbb4000008edf8007a6704f000ec8cdbe002651707c004a3223f00000021bf000001c6ff49e8fc003c000006b578001680717
  | 3, 6 => 0x337e000000d5fc003284fb780077a1fdf000acc33be002712936c000009e9f8006ae9f73a3f000df1f205592993c0040116838008b666df000002667e0019c3377d5929938278009bc461f
  | 3, 7 => 0x12b8e9fa00227aa27c0052588cfc003a8704f0011e4e6be00221214be27ab2396e8005324b2b0009f488fc0000007afc00174196e800000173f0000013efe00000353fe7119b196e800000ce1f
  | 3, 8 => 0xefe00000055fd4c9d423a7800000933fa3e704df1e001c92a5ec0042d0657800774a4ef0012807c3e000002967c0000037e780000067ff000dbccdf7001bb99b6c0044f81178009ba3e1f
  | 3, 9 => 0xed7a0013091d7c004c05cafb385646c9d000a654abe0028135cbc003ae1f17800816706f000e0138de00000170f6714db574db435643e1a000ca0b85a002032717c00000456f80029a156e
  | 3, 10 => 0x9c4ae81936002001977c004dd336f8009c4af5f000ea87c3e001779707c001500f9f00000144ff000d99593e000ea0167c002794eaf8002e0447c001019595e002031307c001da168e800800741f
  | 3, 11 => 0xeb8cdde00206343bc0036637d7cef811000f0013f14676000cb8937c00000347f8000009e5f0009e53b3f1d9eea7dcc003923faf8005749ebb0000011afe0025019b7c00513223f0009c5119f
  | 3, 12 => 0x1388133e9c4b80cbf000446544f8008b06d3d00000039fe001c80aabc0040857b7800000a3ff0011dd4676000004c77deeab24fab8009c4841f000002387e002429cd7c004ef575dc85564a65b
  | 3, 13 => 0x1108ea5e00146286ec0048132ef80080008df000000fbfe001e98727d0a1d4382700074a3e370012e1eebe000e09977c000008f7f8008009a1f00138a603e00271127780035a564fca3800a64f
  | 3, 14 => 0xcf7eac87c0b46c004f59b6f8009c50b4f000000f87e0025f8aa7c00000a41fc4287e3e0fa3f388ed3a00227ac4ec00000375f80059e751f00138a2bbe00000506fc000005e9f8000005ebf
  | 3, 15 => 0xdefa001341c17c0005906478005682d1f00051411bc000002b4fc00406574580057432df9c47940e3a001c91b47deea7d2e18800750a17b001436033e9a52d1d43c0000054df800000a93f
  | 4, 0 => 0x850cbbc750e08b41c003b2532f800864851f0014596176001d299bdc0046488cfca34fa3e3338232c635a001dab28bc002e3168bbdd38232ed800704bc1f45a712ba6c0049488cf80045c751f
  | 4, 1 => 0xfc1593e002641707c003b5223f4e22e019cd00116d4cbe000004ca7c00000285f800664cbdf000ac8443e002710aa7c00000963f80083c2d1f0000020f7f37e0311d3c000000d4f800885001f
  | 4, 2 => 0x777e001d98f87c000000b4f80092f215f0010188ebe0023c8327c00485419780082c751f001191083ef753ea794e71214168b00000054ff000d253edf388ed06734003433a3e8009d1001f
  | 4, 3 => 0x13e55f7600000105fc004000c6fa521f032fc00113d49f728d3e99bcc004c92c0f8009703e1f0009a10a3c001bbb6b7c001c118b7800000c52f000ae95976001c82957c0042d53d7800981191f
  | 4, 4 => 0x1289593e0027cce27c002f25def800690447e000e4952be0026719b7e30c003a8780086b001f62466c65f2000003c97d1721438368009c45a1f6eedac88bc000cb8b45c004e20e4fc0038232cf
  | 4, 5 => 0xe29593e00000339fe7144f80c780076666df00147d1ff600000350fc002b218cf800000721f00137dbbbe00000439fc003dd564f8009b7215f89f00152b6000ea1cb76711c137c7800670c9af
  | 4, 6 => 0x147ced3e002710f47c004a0532f8009bf019f0012ba001e001961aff4004064fb78009baa65f0000020cfe001340b45c004c015ef80097066df00000043fe000002d5fce08f819768003821aef
  | 4, 7 => 0xeb94cde0000016afc000003abf9d43363e1b00145a3cbe000fd9d47c002ba4f4f8004d238df0010a8b83b184ea1c13c001be18d78008e48ffb000000305e00265c007c004f98117800000bbdf
  | 4, 8 => 0x120627de000004fefc00293383580087432df000001c07e000898b4f8000009b2f80089e706f0013bd5d3f38a311da7692ce23b4e800000a29ba3f000f01e0012923fec0050288cf80080ca58f
  | 4, 9 => 0x132ce0be001c71d47c0051f3c3e800a04841f000d7088de002031dab5a19d43827800784a53b00098065fa000e0981bc001d4088f9c133632ed001018b85a001c91dd7c0050d819780047e19eb
  | 4, 10 => 0x704d75e0000026afc001b42e1ec0023a19cf00129958f6002309977c00502980f8009b1011f000ef9593f11e001c974004005fef800800cc8f000768339e002210cbbc00000455fb435646d1d
  | 4, 11 => 0xa30b876001c92047c002ff564d8006703e1b000ac9553e75065832740044416978007282e37001388c4be000001f2fd38a684b878009c4f31f000ef5483e0000030afc0051f9b0fc643826f8f
  | 4, 12 => 0x17cfe00251abaec002bd383780000098bf000f4cb83e00265a1478003b1564f8008c84b7e0011047a5e9f4890f8ce77c00382780068665df00113e16de0015527dee764e238278003a8641f
  | 4, 13 => 0xeb94676000eb0b45c0000047bda9952a3e1b00138a2e3f28e0003a3c002fc428f000000065f001360339e002041d47c004578017800000737f000002643e00265c2d7c000001f7f80088c706f
  | 4, 14 => 0x704135e0019c2ba6c004c4564d80049e3e1f0007501d3e0000046c7d389d43827800574ac9f0000024d7e850b8032727144f574d800420706f001214e9fa001a1a687c0025c065780080069df
  | 4, 15 => 0x1188ed3e002929da7e003b5518d80000073bf00100033be750e09303c004cb168b800888c8ef00138a3ebe0003382a3c002ba4fbdc00428474f9807045a1e000001aafc004c038378008e51adf
  | 5, 0 => 0x2067e0000001efc003b3532f800574a59b0010010e1f38a321da74004004d2f800000f9bf8002d0551e002000aabc00457383780080c1a8f0009e47c36002212a5ac004e287af800000493f
  | 5, 1 => 0xae8b8720027123fec001b4362ed023826f8f2e02d0192a704df1943c000000a9f8009c488df0012e14cbe00000052fc00000808f800a3ecddf001215ae5e002001457e0029523a7c858005c0f
  | 5, 2 => 0x6dc5a7aa64ea0f86e002b23827800000ae1f000001677e002929e1f4004e22e0f800766a2bb001000e5fa0015d1dae400000a45f8009df10af00000162fe0000044afc0027132ef8003a838df
  | 5, 3 => 0x6f88d3eac94c91d3c0000092ff8008c9171f9de750193af01c92936c00400278f8004d2705f9b67047c1e0020002e7c001c11557800001005f001388ed3f206002b23c003563a8f80032e4c1f
  | 5, 4 => 0xac80b3e00000445fc003ba16978000003c3f000001477e001ee9da74004082e178004e29a1f000cdc339f3e6714063d4c9c11976800000c57f000dadae1e850e08b49a712ba382580000056bf
  | 5, 5 => 0x1000b03f000ea11d3c001b7325e800000d51f902ac8e09e002711e1f400337369e8004d04c1f0000001c7e000e59c1f4004e24b87800970acdf00134a003e001b3299ac0040001ef800800851f
  | 5, 6 => 0x6d45a3e000e09a5bc00000369e8004d2851e000b845a76002620b45c004db168f80000136ff001019bbbe001941b4b4001c12d1780000028ff0011e627be001c92497c001c10e57800000a1fb
  | 5, 7 => 0x102c8ede001880cb7c00000405f8009c5361f000850a2bc0027c9c1bcea1c12e8780000023ff0010011fb600250a7ddc00000583f800000e23f90ae494c9e0026b8cb7c0040052af800700ddef
  | 5, 8 => 0x3a87048e9e0010a1cbf0003c047fd800430751f0013de713e0025727dcc00000065f800996d0df000000a3ff40a711da740000002ff800000a33b000ca0195e0023223fec0039213cf8009400e9f
  | 5, 9 => 0x144be00167ab27c004fb800f8004280b9e00128d5d3e001a19aebc000002b9f8009c40a9f000e445a6e002212b2bc001c11e9780056a5c1d000001e9beac90a1c138004643b4f8002220cbe
  | 5, 10 => 0x11ebe000cb9747deeab21f0d80085a5a2f00000034fe00240a957c004004bcf8006aaac9f000b885a3e001348b45c000005c5f8007ba6e9f000b7c5a4e001daabaec00295382f80000059ff
  | 5, 11 => 0x6eedaccdb60000009afc0033b66ef8009c5209f000ce13cbe001e02907c001d4148f80089846af0000003a7e000ed1bfb4001da1f0ece21ae2d13000000017e9c51fa3c6c00145168b8004d0971f
  | 5, 12 => 0x13884c3eac8e08b41c000000d9f80032e475f000d3cea3e000e58b4d400348337d8005749f5f0011e4e09e00000215fdda912169b0005648b9f0007506dbe0000048cfc000001c5f800000dc7f
  | 5, 13 => 0x205fe0028b328bc004d88c8f80052a851e0000025fbe002712f27c0051f54bd8003a824df000000957e0012f1c17c002f33a8f8001680b9700147cdf3e0000039edc00000011f800474707b
  | 5, 14 => 0x1277a0015d170740040116978009c48fdf000000f0fe002713377c00516223f485564a54f9f33895d36000002beee711da38368003b466dd000704c4de0020b2b27c004858007800798706f
  | 5, 15 => 0x1c3bf108ea0f83deea7d0659800902751f000ae8ed3a002713283e42c5d8007d1f800468f000f4952f60000037bfc000009c1f800000213f0009a08ebe00265a717c0032c52af8008e4a97b
  | 6, 0 => 0x9c51f6031ef75e9a7d4c004cb260f80000090ef000e49453713cea0cb740050247fd80000052bf00000153bee48e09943c004c4686f8009c49d9f000002713e002710f17c0045b800f800766a29f
  | 6, 1 => 0x13889cbe00235c647c003e9686f800000027f00118534be0025a44f7c004e28baf800848ac9f001216233e0014a8b45c003a3564f80054a19eb0014615d370013e9c13c004e2222f00037c19cf
  | 6, 2 => 0x116ce0be00242a107c00210416f8009c4069f0010b4c4de00000183fc0022e34fe8000007fff001000f4be00000408bc00000544f8008004b0f000ac8e5ba000000f2fc005023b4f8005265c3b
  | 6, 3 => 0x4b87c7c0000030cfc0000034dfce238232dd0012d8339e002604857c0042d3a8f8009e3301f800704b81a001a1a697c00406038f80088e19df001176045e0028fc063e0011d1967800526a43b
  | 6, 4 => 0x128e215e0024a3377c004c117cf800724265f00000096fe002712647c0032c3a8fce280c768f0000014f7e0021e9c1bd5919b1f0d8006b82d2f00113d2e5e000002e1fe714062e07800000ffff
  | 6, 5 => 0xccfe002002da7da1ab23827800a05361f001392713e750e08cb3400223383780068672fd001000bc3e000001c9740000048ff800800c95f574ac87c36002739c1bc0046466efca38002d07
  | 6, 6 => 0x85b000b81a002710437c0000065ff800000b33f000768e0de0022127dbd349da3a8e80076aae9f9c4f753ea600242994bc001c12e17800800d85f000e39593e0022da1478000008837800780cddf
  | 6, 7 => 0x132cea3b216001be3c00400172f80032e32dd000f4c8c3e00223a147d592341f0d800564641f000ec85a2e000000c5fc00310564f800000e2ff0000007f7e0000011cfc004006daf800a4aa97b
  | 6, 8 => 0xd0d4abe00221170b4002714d2f800a4f389f001389cc2e0026591d7c004060657ca389ea96b001000039e00283cd87c0045b168b800000b13b000000a47e000002defc0052a8007b924f23e1b
  | 6, 9 => 0x4e2970ea1e8510817070004e254bd8002263e3e001021593e001349307c00269196f00085a5c2f000a64ed3a002711be7c000005f1f80088ea55f6ee704cdf2002031bf7c0031a3a8f800000339f
  | 6, 10 => 0x148616df3be0011d3c002b2074f80074a24f70000011bfeac9389c13e429c137c78005646c9f0009c4e5fa000db888f4005278117800450852f0009a065ba0000006bfc004d838378009c4049f
  | 6, 11 => 0x1fe00000501fc0039d687bab23824c0f000db4cdfa0028faba6c00000880f80054aa8bb00072c987a002813377c004613a8f800001369f0007a4e1de0027b9c1bc004da1e2f800000ab3f
  | 6, 12 => 0x227fe002711fd7c0000055bf8008883e2f000e49293f28e003433c00000609f80090a4b7e00113d945f0014a8f86e712ba2e0d800622751f0011188ede000da0f8e4001c10557800a4b018f
  | 6, 13 => 0x8505cbc002711187e60170168a800000817f00141665be002500b45c004006def9c11ae2d2300113c88fc00220ab27c00000303fb773a8704f0013745a2ed0d941d43c00000527dce2574769b
  | 6, 14 => 0x125152f6ac94c8f86c002954e2f800946e8370008b8ea7a0000022cfc0040054ad80075c2d27000ca0d75e00230c5b7e212b21f158000001eff000a4d483e001c91b4f4004473a8f99b1f032fa
  | 6, 15 => 0x1216239e001daa94ec004b8800f80052a4c1f000bc8e0de001dc293ec00392519d8000009fbb001110cdde002322a5ec004e280c78008c86f9f000000d77e0000002dfc001c1131780057419cb
  | 7, 0 => 0xc4cda7a0022db437c00420155780026008fe00000185fe001bb9977c0000030bf800382096f0013b2713e001e02a5ec001eb097e8005ac19df0000010dbe0024f4007c004db575dc5d800704d
  | 7, 1 => 0xefccbbe0026c3127c0000057bf8003de19df0006d8cbbe0000031dfc00400208f80047e706fa4b47e001e0019b9c1bc004e2368f8001722d17000001237f38a429da74002692e8f8009df001f
  | 7, 2 => 0x9a48ebe0028fb387c004db7baf8009d9022f8af000cd9e0027ca5cbc0000038378004ec706f000001a6ff0015911d3c004274e378003823c6f000ce07c3c002230b47c0000088df8005740cbb
  | 7, 3 => 0x8405a3e00000210fe27bdd4fb98003824e6f001174e0de00215c007c000006b7fa714a68ff3000ddd343e00000251fc003bc5337800382446e0012e0e0bf000e08cbb40038966ef80074c7067
  | 7, 4 => 0x6f8bc1e0026e3777c0000004df8000000e7f001324b83a0023c9707c0036b0cef80000080ff0009c4ea3e00000490fc0000021df8003a86f1f0010b5795e001d72b23ce08cb12768006ccd72f
  | 7, 5 => 0x2fbeac8e091d3e6e377222f00036e3e3d000ac90c3f38a412ba6dbbab2336c800396477d000000cafe00000456fc004be168fd1f9c5000f0000025f7e0008890ef8004c0168f800001303f
  | 7, 6 => 0x1375a1be0025c214780051f3b5e800000c87f686ca1929e0000022ffc003380ce7800a4aae9b001132001e0000036c7c000008aff8007242f9f001192031f388ed1bf3c004bc168f8000012f3f
  | 7, 7 => 0x116d38be001590a47c000000fff800000f51f001000a6be000f281cf40050237cf8007743e2f0006f8ca3f388a281c78002643837800940d0df000d0d92be0026f8677c004e254af8000010b6f
  | 7, 8 => 0x85b0a8b81e0022bc547c001b7337ece24e232dd00147d3cbe001c92235c00000501d8004fa293b000ac86dbe000002a3ec004cb804f800a2caebba3f388e09e002812a5ee92ce2588d80000009ff
  | 7, 9 => 0x7ba9f4e0c6e41590f86c00502275f00036a3e1f000ecc5a2e002000597c001d40f8f8009b63e1f000000557e000002dffc0044c88cf80090a8ffb0008fc70f600152aa27c0034f564f8008b64c1f
  | 7, 10 => 0x1214ed3e000e0843bc0036b428f80036a601f0012e05a2e0020021d7c00000085f8000000dbf00076833da000001e6fc0029523af8009c4ae9b42870465d800251ab1ec002b2126f8000000d3f
  | 7, 11 => 0xe67e00000436fc004e23bafd1f8c9000f00125246be000004fcfd4c8f8197d00077466ef000704405e000000287c004df278f8004b8751f0013896cbe000002c2ec0027d127dca38009f57
  | 7, 12 => 0x4d28f4ea360026d99b7c000002d1f800000fddf000000397e001c88f8de212b21f078004f219cf0000023bfe00240ab27c004e27aef80000029ff001434ea3f0f4ea0cb7400447196f800946a56f
  | 7, 13 => 0x750ba3e0000005dfc004203a8f800000f87f000e49463ef01dea936ce08cb169280032e64df000000d2ff1093e8f8ac00226223f000888a66f00149ce0de00000342fc000002edf8009be851f
  | 7, 14 => 0x7f44f7a00265b777c0044f80d780000063ff000a4c77f6000002f6fc0050280c78009b6ae9f3826f85a1e000e09bebd301c137c7800001163f001388f03e001ee9d3f40000050df8000013e7f
  | 7, 15 => 0x9c4e51592e001ff3d37c001fa168f8000007ebf000ae8193e00000151fc00000219f8000003d3f000e44cdee768ea0cb74004e2408f8009b1215f0007bcea3e00000291fc0042d08779d42e032dd
  | 8, 0 => 0x704bcde002929daf4003c0574d8009c4ce1f000cb1593e00000169fc003d64f2f800800c15f8009f48e9e001eeb5cbc001d42b2fb66564705b0000008cfc002322ba6c0042d564f8004d232dd
  | 8, 1 => 0x7048c5e0019811d7d591c119668004b85c2f0013b2005e0000000cfc000008bff8000011e5f000e4857be000003e4fc004006cc78004926d3d000dacea3e000fe9c1bc004623b5ec4f88c72dd
  | 8, 2 => 0x137cea3f216002992e6c1d4196ed1fa05000f0012e1a1be00000427fc003c63a8fc002e0474d7ba9f4396600000374fc0000009af8009c4a59f00135865be002711bf3e92ce238278008b6475f
  | 8, 3 => 0x457e001941d47c00000871f99b1f032f99c47685a3a002711daf4004b1074f800000627f000001e67e002659337e001c106478000008f3f0010f48ede001c90985c00000698f80087c3b6f
  | 8, 4 => 0xe48ca3e000002eefc00000425f8003826d2f001311bbbe00000211fc003af50fd800000a8df0014595d3e0025b8677c001d42fef8009df11df0013b0e0de0023b4007c004d8190fb433a83e1b
  | 8, 5 => 0x22e7f389e02936c003ba5337800634ac9f0011919c3e0000020b7c00000471d8006b83e2f000e4949f6002712797c000002c2fb4338232ed001389ff3e00216c2a3e51392532780090acddf
  | 8, 6 => 0xdb95d36001b09d474004db8857b924e28fdb0010002abe000001b2768fc0058678006469f73001330e0be00227abaec00000199fca3800abcf0014095d36001e03387d592714b87c421f032ee
  | 8, 7 => 0x138924be0000025a7c0000087bf8006cc652f0012e138be002001da740035c337780071e2f9f00101833be00230ab27c002af3a8f8000011f7f00064065fa0015e8f8ec004db532f8006ee9a5f
  | 8, 8 => 0x91ccdbf38a42a993c000009cffb7733665db000a94e0de0028c28cec004b8260fce280cae8b3a8704cb9e001268f8bc004420657800a27001f00092521de002321daf400000275fa143820c8e
  | 8, 9 => 0x9c5190e09e0027109e7dc91c11687800722a6770008fc5a76001a1ab27c001c438378004f23b5f00000111feddd591c13c0046137d78003a8629f0000020bfed0d942b23e1ac0042878006ee72fd
  | 8, 10 => 0x7685a3e000001dafdde27d3833800000827e00000085fe9c4e08cbb4001da382e8006dadadf0000025a3e00000170fc004644f2f800000427e00111d593e00000090fc003282e178009c41a9f
  | 8, 11 => 0xdac65be0023e1be7c002ba38359c126032ed3822d0190e001943257c00111217f00069e753d001000631e000002bffc00170223f00000061bf6c8ac8e09e0025b0593c004e2580f8006aed51f
  | 8, 12 => 0x774e0df001590f86c000004b978002f05c2d0010190a3ed98e09be3c00502670f800000803f001000f05e0016c9c1bc004f980d78004b88fef00000290fe0027ea93ec00000521f8007489f77
  | 8, 13 => 0x780e0de001c88bcdc004cd2fef8009be32df5643e049b600000491fc0051688578009c5048f0013be04de0010a1da70004467baf8007246edf0000019afe001fdb6b7c004ed397e8006eea55f
  | 8, 14 => 0x72c193aac8e08f86c005023b5e80039612fd000001b07e00242aa5ec002b2378f800001347f0009a92dde002429be7c004e28847b4f4fa706d000f75083e0020f4007c004d8168f800001363f
  | 8, 15 => 0x7685a2a0000002afc0041d168f800001077f9b666c7c36f01bb9d474003b84fbb80096a19df000810e0de0017eab27e40ab21f0d8000013dff90addd593600242a60bc004c07baf800940abdf
  | 9, 0 => 0xac895be001b7b6b7c004e9369e8000006f7fa05388e09e0000045afe711c132878004c8972f000cdcd8be0013b11dbe51c006ee7ce280ca58f0005d0133a00000184fdeea7d2e19800724a4df
  | 9, 1 => 0x235fe00251aa5ac003773a8f800670706f000ff949f6000001b17c004e2418f800000c5df000001547e00000149fc0051f82d7800a049e5f9b6ae87c360025c11d7e42c0023478005b217bb
  | 9, 2 => 0x1018ea3e000000a1fc0019418d78009c4469f5648507c340006c02a6db6b5a56478003683e3c00110a1fbeddcea1117800000663f80000120bf9c5018ed5a002741977c0044f574f8003a8411d
  | 9, 3 => 0x1797e001c91fe7ce091d19768005641f1f800704359e002713577c00443223f00093cdadf0000004c7e00000503fc00000630f9d437c32dd0011187c3e001ae299bc00000887f800a3e6d3d
  | 9, 4 => 0xac92e3e000ea1367c0045b6eef80090b018f00000012feef1da9c19c002101f0f8000009d7f0000011b7e000df0c87c002a54efd800a3ea33b0013bdb5be00000499fd591c13267800724445f
  | 9, 5 => 0x1216265eac87c0b44c003b5749b8003a8441f000704735e00000334fc0000047ff80066e2d1f000001c0fe00000337fc004c01f0f800a3ef4df00113ce85e0027cabaec00246336f80066eca2f
  | 9, 6 => 0x111d3ebe000000eafc004fe800f80086a832e0013be6fbe00000276fe27c0038278000003c7f0006d033da000ea1cb7e8fc7c80078000003e9f001118cdbe00286ab27c004d91daf800000ca2f
  | 9, 7 => 0x9cfe0010819b7c000008bbf8005645d1f000ae8e09e00146067ac00420564f800000fcff00000088fc002710197c002793837800000e9b7000000a37e001ff1c1bc0047d80d78005682d17
  | 9, 8 => 0x1001353e001e98673c004c0336fce2670ae9b000000107e00000065fc0042a2e0f8000008eff00000270be000db97bf400295326fbc0526706b0010785a2e704df0c63dee9c137c78000008c7f
  | 9, 9 => 0x1018b85e001d42b27e8fc858007c004fa3e1b9c5018351e00227aabec002b2365e800000fd3f000000af7e0022397074000003d9f8008007c9f000d0ced3a000004547c00000035f8003a812df
  | 9, 10 => 0x6f88ede00227b9adc0036254bd800000993f000924e0de001298b4dc004063b5780087632df000001933e002503777c003b876bb80091b215f000ac8acbe00000040fe712ba52cd8009badddf
  | 9, 11 => 0xe3134be000e089ebc0027d231bcdb5323e1b0013905a3e000004e4fe712ba3b5c8008bd018f000a3144f6000000fffc00348223b00050a32fb00136e02be001b5ab27c00000043f800724179f
  | 9, 12 => 0x130057ae001e32b27c004e28e4f800935001f000750c9bef753ea76cc0000061bf8000003a3f000000387e001eb3d37e0027d336d80089f10af0010e465de000004c1fc00000175f80000037ff
  | 9, 13 => 0x1389293e750e08673e713dd3b4e800000203f0011b2323e00000048fc001d4038f80048e65de000002147e704df0f83c0051f811780000010ff0007502c3e001601c1bc004df564fc8589e72ed
  | 9, 14 => 0x9c4ed3a0028aab27c000006bff8005645fdf000e59593e00000131fd349d4382780071cd72f0007c4ea3ed0d590f86c00328564f800000d17f001000e73e00242aba6c003773a1e80082205af
  | 9, 15 => 0x3826f8cd9e000b8059b400000797f80089f0d6f0010b0b85a000003f1bc001da260e8009c46d3d000001977e001829d47400392258f8007fcfddf00000293fe00000398dc00113169b00080c32df
  | 10, 0 => 0x1957e0027caba7c00000403fcd880832cf428750339c00000012fc004e26b8f80032e19df0013894676001dd293ec0019b31ef80054a2d3b800474191e000df0b47c0000037df8004c06f9f
  | 10, 1 => 0x428840e09c001592af7c004e27acf8009c449df000002247f388980327959032054d8008882d27000f00fefa002713d37c00000511f800000186f000000f6fe002232997c0026932ef800000d26f
  | 10, 2 => 0xae8ed760000033afc000003fbfc001f032de9c4768dfdb388ed0f874000002f3f8004d019df000ae8b8760014ca107c001b4362f8000012dbf000ff88cfc001ae1d43d0a1d438278008003c1f
  | 10, 3 => 0x2153e001b81da74004e25cafab24e23e1ba3f000039e001061c1bcea0b40ce3800a3eb13b0009a5343e00000329fc004c0532fd2aa3f000f564704cb9e00242ac0ec00000240f8003786e9f
  | 10, 4 => 0x5643e065b4001172107e50c004fab8009c5189f001250da7a00292ce27cea03204ce8002b232fe0013899dbe001eea3fec00000231f8008006d1d4e297065da00000418bc00485670f8009b7001f
  | 10, 5 => 0x10185a1e0010a1977c0000080d7c8589e750f000f74ed3e0020028c6c00338364e8000003bff001434ed3a001b29d47c004b86eef800946dadf00136c49be002321b4f5591301f0d80038246af
  | 10, 6 => 0x2377e002222b23c00000843f8009c4afbb0005d0b83a0023228cee601c116838000004fbe0000026f7f388ed19b767148580078009c42f9f000001d16e002000327c0035738378007806d3d
  | 10, 7 => 0x8002d0550ef00db0b4d6712ba3b4e8008c8f4df0013be033e002001677e6dc421f07d1f3a86f8f000a3144be001941b4bc003c0519d8009b6705f7245c05a2a000004ecfc002a523b7800718751f
  | 10, 8 => 0x1010659e0000040dfc0051c7a6f8004d0851f0007504ebe00257299bc00000739bb7738232ed00000042fe0017fafc7ddc27d33798000006d3f000a54cbbe00000220fc004853b5e8006d69f5f
  | 10, 9 => 0x137d3ebe00000467fc001c10b3eb773a866db00000052be00242a797e42c795327ce290a704f000bc87c76d0c7c0cbe80051f527dd189c4ae9b000000277e66c7c0cbf0001da23ae80088c72dd
  | 10, 10 => 0x131c70be0020012a7dc91c11f0780047e3e3b0009a11fb600222343bc003371f1d8009b6851e000ad4b83e001b597074004d818cf8007b4ae9b0006dc5a6b28d4ca953c004d87baf8009c5022f
  | 10, 11 => 0x137c0ebe000ed1bfbc001da1f0fc9490b000f00000246fe00289b6b7c001d43a0f8000002dff0009d87c76002412baec0000078ff800817001fa3f0005a1ef753e918ce8fce280c78006503e2b
  | 10, 12 => 0x152fe000ea1977ce59c11976800924ac9f00000180fe0026f97074000001c8f8006b8d66f0000001ebf216324003c003ba16938000004e3f000a4c33d6001dea93ed4c9c137c7800664a66f
  | 10, 13 => 0x136c5a2ee48e099b3c0023f337d800000713f001452713e002210f4bc004e2928f8006eeac9f00132c33be002711de74004e2518f8007e0cddf0000010f7e00000266fc004e21daf800a046d3d
  | 10, 14 => 0x7244485a2e001c9111f95911d1f0dc4f54a72f900140946760028f9c1bc001b5168bb77564445e0000000afe002322a77c00000593f800a4ab13b000b845a66001c90b47e77c083a878000000aff
  | 10, 15 => 0x1409e9be002044003ce08cb0646800336447a946a64ea1e000002b9fc00364564f8009ae704f000ef13eee0028e4e27c0000059bf8003b466df000efd593e0000020ffc00406564f80037832fd
  | 11, 0 => 0xe6d593e0026c0f87c002ba3b4f8008b2ac9f000704e05e00232408bc001d4046fce26eed70f000ae85a36000002baec00472383780000055bf000001277e0015d1707e7cce281278004d0751f
  | 11, 1 => 0xf759bbe0000000dfc003ba56478009c4b13b001001ae5e001710b45c00000183f8006cc6f9f000f75d46e001291c1bc002b226cf8008000e8f00070c195e002573d37e2ec088007800000b67f
  | 11, 2 => 0x9c4a64ed3a750e09783c0051f85b780056472df970704339e00000108fc00000974f800000f5ff000d99305e000000cdfc004e215ef800000777f0000020afe00272ccb7c00000976f80000022ff
  | 11, 3 => 0x13a0ea3e002659607c000003c1f8009c4af9f001360cdbe0013e9acf400348337980000121bf001388bc1e002211d47c004c64faf8000005d7f800474359e00265a147c001130f9f0009707c5f
  | 11, 4 => 0xf4ce0de001dd343be8fce2574d80059e0abb0000017d7e0012e0cbf400000409f80056412df000ac8e7be001ae1c1be8148580078005f8851f000000a97e0023c9297e001c12e0780072445df
  | 11, 5 => 0x75031bed0d9b9b47400000392f8008022d2700100062be001a40c1dc003d6383780038249ef001388ca3e000004fdfc0000094ef800728acb7970850339d13e0011d3e574858007d259c5018f
  | 11, 6 => 0x141fe00140067ac0021434cf0009c52b9f0010d4ea3e00000352fc0000009f780000122ff00136da1be0019c0b47c00000671f8009c4db9f0010f61d3e00271293ecea1c119678009c4191f
  | 11, 7 => 0xcece0de001269c1bc0040d6ef78006da65df85b000b81e001348677c0050281178008889f7789ea94ea36000001a2fc002e538378008045c1d00083105be001ae214b8003371f0f800000ad5f
  | 11, 8 => 0xef549be0018c2797c00000300f8008001adf9702d0338e0000008cfd0a0b40cf30000012cdf9c49c51fb73895d0672c0000052df8003a8499f000000dfde002929c1bc00482574fca3940a64f
  | 11, 9 => 0xcdccdbeac8e08673c001da169eb92532704f000a651ff6000e5867f4002b2038f8003822faf000002347e001de3b5dc004cb3a8f80000032bf00065c65be002238327c002b2326f8000008aff
  | 11, 10 => 0xed4fa7a000000a9fc002993b4f800800ab5f000640c7be001591f17c0033864cf8006b82d2700138961be000000e6fc004e2664f8006246d3d000a48ea3e00000035fc0030c19778008845c2f
  | 11, 11 => 0x10193ebe001340cb7c00279168f8000009e7f00000073dedbcea1c13e0019b196e800000ffbf000e515d27388e08b43c00400526d800000ac3f9c4980e09e0000009f7c0044f800f80056e32df
  | 11, 12 => 0x207fe00134a147c003dd54bd800780a4fb00136d38be0000003cfc0000098ff80037c319f00147e3cbe000002507c002ff3a8f8007ba6f9f0000015d3e001ff111f8002531f1b8008c8a4fb
  | 11, 13 => 0x9c5192031e0014a8677c00000339f8009b64c1f001309bbbe001bb9da74001b41f1d800724ab9f001389623e0000047ffc0026018d780061c706f564850339c001b0b5e7deeb77564d8004c4475f
  | 11, 14 => 0x1465593e0010a1cbf6779d4382780080c769d000dbccbbe000003dffe92ce2574d8004281ade0000007b7e0010c2107c004e26d8fd2aa05000f000900cdee00203170740045b08cf8003123e3e
  | 11, 15 => 0xee83e5e0023c8673c005179b6f8000001dbf000fb99c3e00000242fc004b3086f800000927f000d71591e001239d4795921438278000012f5f00138a16de0012999bdc004d8532f8000007b9f
  | 12, 0 => 0x4f7e00240c003c0025c4b27800928706f000e3c5a3eac85a0671c0028c383780088d001f00051411fc000e08edbe659c12e0680080caeab0010015ebe002713d47c001c1371780047e8e7b
  | 12, 1 => 0x2d035ae001c90a57c00400420f80097c291f0013890e3e002600a47e2ec003827800001273f000002657e0000003ffc0000020ffc81564a54f000750d3be0000014e7c000000d5fab252a704f
  | 12, 2 => 0x1302003e750cb8f86c004e2526fc8589eac8f0006f87c3e002000267c003574fbb80080cf74f7ba9f53ce60000018dfc00000581fbfe7ba9f73001470e0de002779977c00490800f800000a87f
  | 12, 3 => 0xe411ff60014aa147d172143a8e000000f7bf000d71a1de0015910f7dbbab21f0d80088c705f0000002d7eed5461d46c001d40cef8009c4c49f000768cc3a0026f3dd7c002a51f1d80023a157e
  | 12, 4 => 0x840e0be000e08afbc00000793f80090b05af0010b6001e000ea1457e65c2d2e06ab236c3e1b000a64965e000002abec00457800f800418476f000000577e001349d47c00000835f800a04a4fb
  | 12, 5 => 0x100151b6002649707ddabb2518d80071c8ffb000ff9f8de00171ab27c001be336f800980705f3a83e065b80000043a7c002994eaf80000104af00119216de0000039adc0000015bf8009de9a1f
  | 12, 6 => 0x14a76002711117dbbab2336d8008b619df000cdd4cbe0016c8f8ec00485369eab23a8704f000c4c7c76000001c8fe8f9d4196ed029c5018f00132c65be0015299bec00392110f8003a872fd
  | 12, 7 => 0x8008505a2c000002effc004e20b2780090aa33b000001387e00000403fc004ae8017c002e019cd00136c8ebe00000442bc004b50aaf8008843c6f001000553e000ea13c7c001d405cf80088c851e
  | 12, 8 => 0x23d3f2163cc003c000002e5f8009721c9f000ac8e83e002692107800214420f00000015bf9c51915d3600000433fe574854fb980038e3e2f000ac86e3f47e003dd3c00415064780090a72ed
  | 12, 9 => 0x9c4f015d360026021478001c132978004fa743b000850133c001d60eddc0040652d78006266d35001215e9be002100aa9c004d23a8f80080c3e0f00085101bc000ea00f7c002143a8f8004d2968f
  | 12, 10 => 0x1067e0028fa5cbc0035c4e378008001c9f000e21b5be0000026bfc00170038e800780b0bb90b1f2001e001591977c001d42c0f9d419619cd0000026cff28e002953c00000515d8000000cff
  | 12, 11 => 0x1001995e0000011afc004f9800f8006b84c2f000000c8fe001e03acdc002041f1d80047e751b0012e031bf3be042b23c002953a8f80095c706f0007680e3a002714797c00446168b8008005a1f
  | 12, 12 => 0x116d0a3e9c51f9c1ac00406336780088e1adf000fd5ae5e001080b45c004724b97c858f2704f00138a3e3e000000bf7e001c137c78000004a7f00000159be001b58327c004e28127800000965f
  | 12, 13 => 0xed4acfc001590237e6db431f0d8006703e3b0012f85a2e001eeaba6e7136638278009802d170012154a9e001592687c000b404cb8007282d1f0000019efe002718677c000006affca3564a64f
  | 12, 14 => 0x1f7fe0012f1d47c00000133fbb575ca32b0006d4bfbe0026f8327db31c13295800a050b6f000002567e0017f2107c004fb3a8f8009782d170010195d1e002000f47c002ff565db4f4fa66f9
  | 12, 15 => 0x13be65be000003f9fc004e21c2f800001323f000001767e00227c477c000003c5f8007a2a55f0000009a7e001c812cbc004618007800000febf000b0ce0de001991c1be8fc001f078009c4179f
  | 13, 0 => 0x9a465be000004f0fc004446ef78008f3191fa053895d3600251c0bbc00442564f8000007f3f00132c823e000001d97c004948f2f800000067f0011d5593ef753ea795d591c12f07b926866d1d
  | 13, 1 => 0x428704df1c002003cc7c001da37ee8000007edf001216045e001c91807e42c002587d1f80066cf000e49553e0019c2baee7136e574d8000010c9f000002367e00295ce27c005166d6f8009d0ac9f
  | 13, 2 => 0x1ae2d033c6001eeac0ec0038e66ef8005743e1b9d9000e09e00152a99eda1b37382780080c1aaf0009e47c760014c9be7c000009d3fbdd7a6704f9c5000ed3a000e0962bc00400312fb6d564704f
  | 13, 3 => 0x8710dbf388ea0cb740044788cf800000b6ff000002027e001eeb387c0032a532fab238232cf00000053ee002233437c00000992f80056418df00116cea3e0027112c7c001cb197e800574a5bb
  | 13, 4 => 0xd854abe00000158fc0022e3836c4f396721d000968ea1e001ddab27c00000a3ff8006b8476f000e299c3f000b811d3c001b4363e80072427df00111ce09e0021aab27d3e9d43827800a3eca2f
  | 13, 5 => 0x200fe00242ac3ec003c147fd80000135df000f01297a000002d1fc004e2190f8000004bfe3826f85a0e0028f911f800000571fce23b4705d000000adff13d592a56c004a332ef800686841f
  | 13, 6 => 0x1453e00194a997e712ba38358004923e3b000002397e000003107c0036d52af80057466db00000241fe001ec9977c0021c383780092111df0007f44f6a002603437c001e93a8f8008022d1f
  | 13, 7 => 0xa5465be7047c0cbf00027d32ef80000094bf0007e85a2e001891c1bc003dd3b5ec855323e2b94713d3ece00265ab27cea1c12e068006de9a5f000a4ce0de0027145e7c0036b6b97800000703f
  | 13, 8 => 0x9c4f74e09e00088867ba712143b4e00080ca64f0012e033be00000354fc005028f2fce24285c1c001412603e0019791d7c00252223f00000019ef000ef45a3e0021ec007c004e24b9780087c3e2f
  | 13, 9 => 0xfc0defa0019c0f87c004464e2f80061e32df000000d93e000003d5fc00447546d80095d1e5f0010011ff6002002237c003dd4f2f8003682d3d000b007c76000ea1787e711c118c7d2a90b000f
  | 13, 10 => 0x138803be000e0911bc000006b9f8005182d3b724a648e9e002954e27c004002e0f8000008fbf000a94e5f200277a697c002ff564f80032e5c1d0009f5343e0024bb777e321d4196e8006c2751f
  | 13, 11 => 0x998704bc1e000f88cbf6711da168a8007a62d1f000001e9ff47deea7dcc00271420f9c119619ed9c45c05a2a001ae111f80036d3a8fc2d3a85c0d001000ed3e002231307c003844b978008db119f
  | 13, 12 => 0x136dbbbe0019c19b7c002682e0ecef564704f0008fce0f7214ea1be3c001d4172f8004204c1f0013bce5fa0016019bec00000513f800000f5bf00000093fe002602717c003ba51b78009700b9f
  | 13, 13 => 0x768e0be0023225cbc0028c325d80000023bf000e21bbbe000004057c000004b77800000ac7b0007687c7a002601307e6fc4f23a780000038df0010012e1e00159247780025446fd8000008f7f
  | 13, 14 => 0x9c47047c1ef753e8678c00000a4bf800000ceff00000126fed0ce09be3c004793837800670ae9f00000172fe002622b27c003dd37be800970851f000000c17e00242a93ee8fc005327800878751f
  | 13, 15 => 0x1018193e0022d8cb7c002ba52cf80047e853a3826507c560025f8b47c0000097ff800000207f0011f0e0de0013c8f87c0044254b7800000a73f001362003e0013ea4bf4002b234ef80000118bf
  | 14, 0 => 0x1000153e000003fdfc0044f6d6fa1438232ed76aac9463600277a957c002b20cef8003b466fd90b0005a1e0000014bfc004858017ce290b018f56465c7c36000000befc000005cff8009b024df
  | 14, 1 => 0xac8a2be000002a7fc004e2168fab252a474f000002717e002712607e811d4196ece238266cf0007042f5e00000387fc002ba3b5e8009c4ca2f000ac934be0023b44fbe0011d1e27800428769e
  | 14, 2 => 0xac815360028c2baec004e2223f45d800474f80035c5a26000e09743c0036f3a8f800574a65b000000497ef75e9a7dcc000006b2f8004f266df001001543e001c928aec004d8382f80076a65df
  | 14, 3 => 0x704c5de000002a2fc00400259780000146ff000a94ea36001a71d47c002b2397e80000006df001214e0dee48e08b41c001c11c3780047e2d3300137e27bf3895d1c13c00400662f80088813ef
  | 14, 4 => 0x1302103e000000f7fd389c137c780094cac9f0007685a2e0015913c7c0036653378009969f5f000ac8173e001c90bf7c000001a1f80071e3e1f000001877e002000987c00408169780088c475f
  | 14, 5 => 0x8408ebe704df1303c005024b978009b0851e0010013abe00000287fc0051f80d78007329fbb001278ea3e0000000efc00000709f800a20d72f001001793f2ba003dd3c004b83a8fce2686769d
  | 14, 6 => 0x13008ebe0020023f7c0036b3827800800cddf000001b47e002692b27c001d4208f80056403df000ac90a3e000004f8fc00000972f8000003e7f000750133a001ab99bec004df8007c004c8474f
  | 14, 7 => 0xabd563e0000028cfc004001e2f8000001d7f0000008cfe002713237c002b22c0f80000086bf001251945e000000edfc004cb2e0e800800ca0f000704965e000001b8fc00000443fc425643e1b
  | 14, 8 => 0x3a870465da00000514fc004ae4fbb800980565f001191945e00000306fc00000929f8004280a9e9c517a031e000001c9f4000003bde800000aa7f000002003e002002767c0038f336f80090b0b6f
  | 14, 9 => 0x1176003e0027144c7c0049e8b6fcd838232cd00000055be001e0328bc00000a49fa714b88feb000ac91fb600242b2cbc0036b21cf800001193f000ac94abe0020011179bb99b197c8000002a3f
  | 14, 10 => 0xdddae5e000ca11dbc001d0197e8009f3026f000f0088fc0000041cbc00337382f800670a65f0000028e7e00277c5b7c001c11917ce27ba9f730013605a2e00232111f8004df38278008004e5f
  | 14, 11 => 0x14aa005e0014ca967c00000411f80032e32fd80070465ba00138a3c7c00000823f8001680a970013ed593edddae111b8002d70cef80083a2d170000026afee48cd8f86e71485574d8004fa6f33
  | 14, 12 => 0x9c4768983a000001a8fc0034347fd80097a279f000750a6bf000df11d3e51c005647800800991f428704b858000e0977bc004e2731b8000002bff000e9465ee000f48267400000367fce24e2769d
  | 14, 13 => 0xd0ced3e000002befc000008e3f80000028770011094cd600000178bc000002abf8003e2167d0013647c3e0014c9daf400337428f0006eeaf7b001388b63e70433859b60003205c780000033bf
  | 14, 14 => 0x100021bf28d3e9d45c001c100f78008f91e5f9c4a64e09f001eea7d4c0052a3837bdd4fa3b730007502cbe00271cb87c0022e456f8004d032fd4e23e065f8000003dbfc004472e0f800336447c
  | 14, 15 => 0x1496035e001352687c004ae78d7800a3eaebb7baf4d3eae850338323800000881f800724a29f3825c05a4a704df11d3c0027d4d2fca3564704f8c8f753ee6000004dafc002994f2f8003a0735f
  | 15, 0 => 0x1001afbe00251299bdecab23827d1c7ba9f73000cdc5a2e0000017cfc00000a05f800000653f85a850b858001d92b27c00000853f800a30ae9f000e507c3ec48ea0cb7400000491f800a04ca2f
  | 15, 1 => 0xac8afbf389b81da753e99b32ed8007a2ac9f000ecc5cbe0000036efce097819768004a466fb00140888fc0014c8c6bc00293169d8008b6ac9f000000327e001982b27c00000058fce289e72dd
  | 15, 2 => 0x9a4ed3a002001be7c0000038778009b0d0df0012e065be0013497074001da0ceeab24fa704f000d70191e0027140c3c0000095dfcef6ee66f9000000756e0013e9cbf400527800f8000010bbf
  | 15, 3 => 0xa304476001591e97e7140616878009c501af000e50cdbe001c903a7c0027147fd80057419eb000d3ce0da2d0338321e86ce23b4e800800a97b0005c0a2ba001aba99ec003f0369e80090b1e5f
  | 15, 4 => 0x9c4ed3e0000021bfc00000413f80047e4c3b00121623de0011f8cbe800000a0ff8005e0ac9f000fc146760000037ffc0000043ff0009c4d99f001001953e00000109fe169701692800946a55f
  | 15, 5 => 0x768983e000002c3fc00000665f80088e474f000c14ea3e001f83d37c002e51f1d8002e00b9d000cc9945e0017fa04e8000005d1f8009c42c1f000d98ca76001eca957d591c12e06800728ae9f
  | 15, 6 => 0x768b9ba00227c067c002954faf8008007f5f001000bcbe001529c1ec00000163fce228a0c9e0011c134be00179160e40033b1f1d8009ca5c1d0000007afe0027194d7c001c137cf8008585c2f
  | 15, 7 => 0xa04f753ee6001250f8dc004e4168b800800461f000001cfee001ee9b4f4004a0564f8005645e1f001375593e0023c92c7c001c116978008ed1cdf000980e0df389eea7d5e212a51f15ce23b4475d
  | 15, 8 => 0xec54cdf2b9eea7dce51ca04fab8005ca66fb000e3c5fbe001eea8cec004734faf8009110b6f000eb9595f000e091a3c00000713f8006c2ac9f5643e033b7389ed2ba6c002143b4eb925323e1b
  | 15, 9 => 0x9711ff600111a227c000002c5f80000017ff686cdd941f2155927d6c0036d564f8004286f9e00000267fe0026c2717c002952e0e800000b13f00136cec3e002034003e16ab22e069d43820c8f
  | 15, 10 => 0x1119bbbe001e12b27c00525575d80085a706d001132005e0026c1307c004ec800f800000db3f0011ba003e001a1b377c004763a8f8000006b7f000001f1de00232406bc003dd7a6f80054a853a
  | 15, 11 => 0x1389f83e00277cb87c003233837800000f53f00000223be002710887e3b4004fa7800658a97b0000006f7e002001b47c00000377f80085a2d2f0006d4cbbe00247c467c003703b4f8005642e5f
  | 15, 12 => 0x1e1be002603777c002a5169980038241af6de750cdb60022ec477e429d4196e80037c2d170011ad38be000cb8327ce09be19668006ee841f000ce0d93e002869da7c00406382780077a3e1f
  | 15, 13 => 0x750b83a00000293fc0052a8f2f80047e477b9c4ae85a36002712baec000001fbf800382272f0007502abe002711e575592141f0d800000873f0006d07c7a002261c1bc0051f574fbb5564704f
  | 15, 14 => 0x1118e5be001de99b7c0051f0d678004d00c9f00116d3ebe00000082bc001da3a8e800658ca5f9de70465da001460f8ec00000625f8000000a3f000001145f216003dd3c00279320f800000f8bf
  | 15, 15 => 0x12152e5e0012e0e1bc004e218cfc000d60b8f00100152be001ca2997c00392148f800000fdff0010214bde001e98f87c005133a8f80080c850e564a547c360000028bfc00312223f0003b4475f
  | 16, 0 => 0x75433be001daa957c001c12d97800000017f00069c65fa0012e9c13c000004fdf8006d65c1f00136e213e00000265fc0036f564f800000053f0006d0cdfa00000225fc002ba0ce780066e9c5f
  | 16, 1 => 0xff7f001388cb740051632ef80051866fb00111825be000e59c874004703a8f800a0501af0000024b7e0022d970740019b1dbd80045a841f0010d5065e0019b9307e8fc0038278007726d3d
  | 16, 2 => 0xb9ba0000042cbc0048584178007a666df00035c1536704bc059b40040616839d4196321d000ecd593e000004d67c00392156f800810f76f00000088fe0025c14d7c002b254ad80072424df
  | 16, 3 => 0xa04ac81936002002d97c004d823af800841075f001184df3e001348cbf4004cc2f0fcd83b432dd001279593e000f70673c000000b37800850412f00137cb83e0025c2b27c00400574d800000cfbf
  | 16, 4 => 0x6eed70cdd6001591047c003ac564fc427243e0f001054151e00000258fc000003cff80000031ff000d8ce09e00277ab27e51a7d4ed38003a86e9f001388ef3e000004f5fc004b80b2f8008c8aebb
  | 16, 5 => 0x9dfe0023c8b47c0034337cf8000011e7f000000d0feddce09be3c0042d2d97800800d9af89e72ce0db389a19b4768fc004287000800775f000bc0b83a001e02baee42c001f07ab23a83e1b
  | 16, 6 => 0x1000f03e002712aa7c0000009bf8009f3019f000704c99e002392abec0044f3a3e80088e6f9f001388dfde002710f87c004e226cf00098aa65f780ee9591e0015d1c16c0034354bdab238232ed
  | 16, 7 => 0x9c4c4fc000002227e42c003367800a1acddf000001a67e000000bbfc0037725bf000382070f0014955d3e000ca0f8ec004e2014f8000011f3f000d2088ee001932b23c002aa54ef800001026f
  | 16, 8 => 0x2f7e00134a3d6c00000547f8000001c7f00091ccbbe00242bc6bc001b435d680000118ff000ac8763f13dc8aa5cc0000029ff8008103e2fa3f0005a0e002002047c003663837800a3f10af
  | 16, 9 => 0x1215945e00000187fc000005acf800000063f000000ba3e002003387c000002c3fce2728ae930010b6155e0027f2957c002433377800574851a00132c193e000ea1057c004226ef7800000a03f
  | 16, 10 => 0x5c05cba002761be3c0033723af800001217f000e485a2e000004f1fc000001c3f80088494af0013895d3e0000020bfc004c08027800000df7f7ba9f4e0ce002279ebf40023f197c800564535f
  | 16, 11 => 0x11047c5e000001b2f40027137cfce26ee769d000001ec7e001590597c004066867800a04aebb00076865ba0000018bfc003bd532f80081066ef000000f7be00242911f800000585f800001403f
  | 16, 12 => 0x12059c3e00000341fe51ab24fab8005326d3d000ce0e0be0015d0b44c004e190af800967191f428840339c001b72baec0044780c780054a9c7b000704de5a001618f8ec00000a57f8006643e3b
  | 16, 13 => 0x1008b83e000000b87c00299519dbd95649f5700000060ee0000036b7c004d803ef80000096bf90aa650a540000033cfd829c1197680054a4c3b001000ed7b38a031da740046e88ef80037c4c1f
  | 16, 14 => 0x9e46dbf38a001c13c004fe3a8f8009df036f000001d86e002000a97d0a21038278006d6445e000f7549f738a032baae279d438278003826fcf000e2d343e0000012cfc00434420f8008ec9daf
  | 16, 15 => 0x137c78be000000317c00104197f36d5643e1b000fc0e0de001d5ab27e7129923a780069e9e5f0010013cbe001598673cdb0f8197e000382222f000f4d4cbe002003fe7cea0cb168e8007ec706f
  | 17, 0 => 0x12e13ebe000000c8fe600b40ce38004fa9e9f800f0149b60020003c7da1b371f0d80066eca1f000768e0fa0000017bf4004e1258f8000012d3f000ce10a3c00000277fe42c4f88c780000137df
  | 17, 1 => 0x90af753ee6001e02ba7c0048d686fce23b4661d00136c33beac87c0cb6ce09be32678009c4059f001000635f47e003433c000009a9f8004d4751f9c5019ee9e00252ab27e42a9916918008c8ae9f
  | 17, 2 => 0x12ba53be0000013efc004b80aaf8009029e5f001126045e66ccb8cb7400279382f80080c9c4f0011f6033e9f4ea0f86c0000093bf800000932f0000022f7e00000256fc0044f32efd1f88f000f
  | 17, 3 => 0x4fa70465da001bba3fec004401f0f8009705c1d0010200b5e002031303c00400492f8000005dff001000e81e0026d0f87c0025c16978004c0972f000c15593e002721597c0022b428f0000001f7f
  | 17, 4 => 0xa4c7c760026fa647dd31c118d380089e9a1f000750e6be0020411bbe42c00532780038231af0009a4193e002601327c004e2825780042876bc000e49123e001311d47c00338168b80082c0b8f
  | 17, 5 => 0x2957e002031707c004e288578000001e3f9c4850e09c0016bab27d3e9d4336d8006243e3b0007a465fb192001c13c0023d3a8d800800279f000000a1be002779da74001be2e8f8006ee769f
  | 17, 6 => 0x136d0a3e0021597074002a523bd800000d8bf0006f88ebe001c8287ed591c10647800800b01f001018ed3e000e5832f40000000ff80000007df00138967bf215592992c00279428f000686ae9b
  | 17, 7 => 0xfbdf47e002713c003d9564f80038265cf996704b81e0013011dbc00476564f8000008e3f9c50187c1e001c81b4f4002951e0f8003b42d35000000fa7a0020005a7c0035a56478009c51e9f
  | 17, 8 => 0x686704da5a00000474fe8fc002607ce23b4071d9c47045a0e002812ba7c00464557d800720a33b000000d8fe00000317fc00312337d80085af76f000000c53e00204299bc004e245cf80052666fb
  | 17, 9 => 0x9a0e09e00000206fc000000b7f8008ac65df0000009bfe000001acf40050d80c78006dcae9f000002633e000002617c004d86eef80071c6d3d0009e45a2e00191a7ddc003dd7a8fc0023a468f
  | 17, 10 => 0x2447e002214003c0023f064d8008ae65df6ca704df1e0014a8327c004421db7cef5643e1b00116c923e001551c1bc000007d4f8008505c2d9c5018cd9e000ed1987c004e282cf800000c63f
  | 17, 11 => 0xa2cac8e09e001e0294ec00433800f800a4910af000e8870ee001190f8bc0019b223d80090b01af001192215f38a032ba3e65c2d2e07800001009f9c4f755d360000006a3c002b20aafbac5643e1b
  | 17, 12 => 0x7d7e00289ab27e8140038278006502d2f3a83e065bd000e09943c0040623a7800686ce1f0013609b3e000001c5fc001a734cf80024e3e3e000ae938b6001e7a997c002b23b4e800800159f
  | 17, 13 => 0x750da3a000888b4f80044c23b78009b6751f0000004afe0020020c7c0031a4f2f8004c8985f0000021dbe0000042ffc00000169f800000b83f001388e5ba00000260fc003f77baf8005744c1b
  | 17, 14 => 0x270fe001c907c7c00000537f80090a72ef0010008d3e00265c4f7c00000955f80086b000f00000209fe00000285ec0035c0cf7800574706f0000025bbe002779e9f40042d1f1780071e2d17
  | 17, 15 => 0xc97e001bbb377c0000074fb800a2ca55f000d0ced7a00000454fe711da37ee8006266d379c466c7c3600000273fc004006aef8000010e6f000000a87c000ea0327c002b20e6f800518751b
  | 18, 0 => 0xe3ff47e0011d3c003b2518d80071ce1df000d5d5937389a19c13db31c13375800000c9bf0007680e3e0021699bbc003dd233f4e25743e1b00137e031e0000041bfc004dd03cf800001066f
  | 18, 1 => 0x116c193e000df0cb74004797baf8007f8ac9f0012854abe0025c1d57c0045e80d78009b4a65f000002033e000cb98f7c00000647fc4f88ca95b0000010b7e001a1a797c004e271cf8006902d37
  | 18, 2 => 0x7ba9f45a660019c1307c0035c429780032e3d1f000002267e001728a4ec003131f1980000041bf000850d33e00281442bc0000022ff800a1aae9b000001ee7e00000380bc00435420f8006709c5f
  | 18, 3 => 0xc698a5e0016cad67c00485575dc4f396476d00128d52de00000207fc004c03acf80038205af00102cea3e0026c4043c004f94d0f8009c4641f00132ce09e0014ca93ec00000139fce257466db
  | 18, 4 => 0x5feac90a34001a19bdf4003920fcf8009c5021f000000cc3e704b803236714065327800574475b0009c4ed7a002658267c0045789f7800572475f0007f4fbde000e0935bc003922b2f8002b2263e
  | 18, 5 => 0xc687c74000ed1bf7c002794e2f8009970b4f000000b2face1932b23c000004cff800312413c0013881d3f389389c13c0040e564f8000005b3f00144e06de0000025d7c001da261e800000d63f
  | 18, 6 => 0x11ca003e0013e9da7400279260f80098e9c5f000eb946560027faa5ec00394168b80089e9a5f00113c555ef755927d6c0000090ffce23824c0f000bfd083e001ae3597c004791f0f800810750f
  | 18, 7 => 0x9965c0339a001ae1d4bc000006c6f80036a2e5f85a5c0191a002002527c004db196f8007245fdf000750d33e00000455fc004df572fb926863e1b000000537e00000526fc00481533780059e706f
  | 18, 8 => 0x9c4a647c3720627ab23c004fe564f8008f266df000ddcdf3f13d591c13c0000096af800000483f0008b8e0de002279cbf400000667f80094f215f001000339e000001a0fc000004e9f8004d08f1f
  | 18, 9 => 0x1577e0014a86b7c0033823afab21f032fa000000c9be000004043e51ab21f0d8008006d3d3a832c633a0000040cbdee9d4196e8000010abf000ddd52f600000322fc003703b5e80048e751f
  | 18, 10 => 0xac9353e002030b4bc004460cef80042069df001001ae3ef65590f86db329938358006ee4ebe00100146760020b1c1bc00000038f8009965a1f000ce0d97a002869daf40042d53379d43825c0f
  | 18, 11 => 0x75062bf38a0011d3d5927d1f0d80053217bba1b388e09f13cea11d3c004007a6f8008004f0f0009a4e09e0020002e3c00000243f800001004f001111595e001c92af7c000006cdf800720a4fb
  | 18, 12 => 0x222df3895d2996c004c00cefa2e428751d00127a4bbe001eea5cbe20ab21e8780089ea55f00084033be002003d67c0040024ef800382514f000000707e000000b0fc00516733b8003826d3d
  | 18, 13 => 0x1057f0b4ea1703c000006b5f800800b95f000f5959360027101b7c00464563d8000010fbf00072ce0da001081457c002a5397d80032e5c1f0007688efa002231cbf4004041977800518707b
  | 18, 14 => 0xe8faac93e99b6c00485574fce2382474f000f695d76001e02b1ec004e2430f80088e469f001496003e002033773c00400676fab22e03e19000f4ce0be0000002f7c0000014bf8003820b8f
  | 18, 15 => 0x72ccafa002232147c002682e0f80054a12fb000000607e002752b27c00214369e0004f2475f0000008fbe0000003efe3e40038278004d08ffb0010045a2e0025712ff8ea0f8196e8003a81adf
  | 19, 0 => 0x727e0025c0327c0000023df800000497f000e4552e60000003dfc004e2148f80090a1acf000a310a74ee1c919b5c004a488578009df36df0010005f3e001a799be4002a5064d9c13363e2b
  | 19, 1 => 0xa54e09e0010a2037e3240023a78009c5001f00132cc4be001e9a1478000002dff800526751b001349083e0010a2107c0000037ef8009c436df000d85ae5e001de8b45c003fe6d6f8000004a3f
  | 19, 2 => 0x6d05a6a0026000f7c004c0428f8000001a6f000fc1945e00000088fc003ba1057800902a54f000e38e0de000a6855f8000007edf9d433632dd001389a7be00000347fc00000107f8009c477bd
  | 19, 3 => 0x38232c195a001cc01c5c0028c1699d1f800ddcf00135ce0de001161d47c0011d231f485800704f000001e47e000001ebf40000008ff8009c424df000001f87e0027b25cbc0025c1f178004d0970f
  | 19, 4 => 0x147cdf1e0023ca997c0045b89ef8005b61f3b000704c85e0011d1c1ac000005f7f8005742d3b0000014bfe000002bbfc000003cbe80037c64df001388a2bc001ae0cbbc004d856ef800811002f
  | 19, 5 => 0x25dfeac8890f86c003ba56578005643c1f000000d87e0012e19bbc000005ebf9c137c19cf000c8c7c760023e2956e714421f078007629f7700138a40be001e98b45c0025e3827b776b8d64f
  | 19, 6 => 0x724ddc88bc000e5976f40000018df8008003b5f001020e0de000003ddfc004463a8fb433686c5d0000025d7e0015e9d47c000005c6fc85800850e0010a4b05eed5590f86d590f8196f0007baca2f
  | 19, 7 => 0x7041d5e00271214780035b3a8f8008c9001f00147e23be001591b474003a618db800000e2bf000f7488fc0026dab27c00494800f800800725d000ac851be000002f7fc00400518fa7d1f032fa
  | 19, 8 => 0x12fc5a2e000ea0267c0051c800f800a11389f001281563e0015928c6c000003b0f8009c50b5f0000006e3e00242c463c000006cff800420751f000ddd5d360018d28cec00000937f80000089ff
  | 19, 9 => 0x10210a5c001deb437c004cb2e0fab23823d0f00000253fe000002e6fe003776b87c858002d07a050008e9e002032ba6c004e2658f80090b10af7e0f753ee60022b1d47c002b2064f800980751f
  | 19, 10 => 0x21fbe0000030cbda1b283696ce238232cd0010b4ea1e00242c7a7c00406038780088e19cf89e47433dc850e09be3c00000393f80000077bf00115cea3e0022d9c13c000003c7f80000065df
  | 19, 11 => 0xa07e00222918bd4c9c11f15800696706f0000015bbe0013423f7c00521996f800000ad7f9c476833ba000002d2fc003d052afcd838232cf000002357e001a19b4f4003da574f8008002bdf
  | 19, 12 => 0x18a7e000002aafc0044225978009ded72f00000259fe002001783c003b832ef8000013dbf0000007c7e000002687c00343519d8000002b3f9c49a4ed3a0024f35cbe42b7753358006503e2f
  | 19, 13 => 0xa547a3f21627aa5ac0000025ffa143a82d160000026e3e001e9b437c00304196f80000002bf000ae8cc36750b8067340000063ff8002223e3e000d94df3e002040b49c00000301f8003a82a9f
  | 19, 14 => 0x7f5e978e09be3c00400328f80065066ef000ddd9c3e00000079fc00440800f8000006bfd001459593e0026e1117a0033223a78009e68ffb000000257e002493387c0040b564fa993a832dd
  | 19, 15 => 0xe515d6738938a5c3c001d42d0f80069ea4fb000750393e00200293ec0000013ff8007a6f0df9c4768b9ba0000019bfc004e2634f80000098ff001408ef7a002729897c00502800f800000b4ff
  | 20, 0 => 0x123e750e09be3c000004a1f8006903e37000c4849f60027c9d47c004a1564f800000183f9c4850ed3a0015d0b47c00000575f8000002a37000001af3e001f8bddbc004ae800f800336447e
  | 20, 1 => 0xb37f38a034003c00408564780000040ff8009c51fb6002032967c004e28c2f800430706f6ee704cdd2002031bf3c001d431ef8000002cbf000e505c3e0014ca5cbc00271369e80000092fd
  | 20, 2 => 0x1c37e002230cb7c0047e81178003822e4f0007507a3f21623c003c003b5583d80047e19fb000a3138f6001499c1ec001b4261e8009be469f0008fd1e37216003433c003773b5e8008a866df
  | 20, 3 => 0xf4d38be001b319bec003d3378f80097a2d1f000a309876000004bdfc0043d397ece26ee704f000e1da1be000001eefc000008dff80080c76bd9c4d0d941e000001eafe42a990645bdd4fa3e33
  | 20, 4 => 0x84065be002714477c001c11b7780037c65df000ae80e360026da7d7c004cb5e4f8004d25c1f000ddd3cbe002002c37c00348337b800800cc9f000704525e000ea1697c001da0cef8006b8acaf
  | 20, 5 => 0x12e227be0000014efc004988f2fc00438474f00130065be001592477c0048180178004b8966f000d3ce0de000001d67e001c11687c004c0704f9c5018e09e001e99307c003bd0f8f8004d2769f
  | 20, 6 => 0xb7e002033ddbc004db2e0e80090a4bfe000c1ce0dece1590f86800000996fab23825c0f00000224fe0000016bfc001cb2e1ebdd4fa66f3000a4d0a7400204343bc001c11277800882ac8f
  | 20, 7 => 0x9afe000002fc7c0025c473780000072bf0010002fbe000001aebc001c131d7ce23b4751d001310153e00179160ec0042368778009ca5c1f000001a37e000ea1897c001da331e800798751f
  | 20, 8 => 0xaf938f6000ba0673e279c11976800a1a6d3d90b001389e001ca0f85c004b88007800000119f00136033bf38a032143a761d4382780047e853b001204e0de000ed1737e27ab223a780000046ff
  | 20, 9 => 0x7bc339e0020b11dbce09be2f078000010ebf000e1d38be002239c97642c002607800428769f7242d0338e000ed032740051f6d6f8005262d33000e8d3eee00216c00bc00000a5df8005ac19cf
  | 20, 10 => 0xca14cde0000013ffc0026a197e80075ca1af001018353e002212a5ec002952e0f800000fcbf85aac8b81e002324477c00400547d800a24706f001388de3e00291cd87c0044654ad9d41f032fc
  | 20, 11 => 0x1aafe001d0ab27e71400574d80085a706f001388b9ba000002cffc00000533f80000028bf0006d08efa0020021c7e71406168380072866d700147e6fbe002210b4bc002b20d6f800970704f
  | 20, 12 => 0x1388582e0014611dec002694b578000011ebf0013be08de002003127c0032c3837800728ae97000dac339e001592ac7c00400526f800532447e00102138de0020a832bc0000017bf8009df119f
  | 20, 13 => 0x61fe001592936c003d323af800a51389f3826f8659e0025d8887c0000045df8009b0851f0013bd083e001c725cbc004082617800396476d0010f4ea3f36d590f86db6ab2336e80080c3e2f
  | 20, 14 => 0x4fa66c65f2001b5b5c7c004e23caf800000fa5f0008fcea76ac87c0326e3e40023a78009c41f1f9c4ae8e0b60026f8673c004a36b97800446751f8c2750df1eac8cd8cb74001da039e8009df301f
  | 20, 15 => 0x1108e3de000000c2fe711c1038780000105bf001389b83e000cb8f86c0025249978003a85c1f00000137fe000000bffc00000567f8009c5026f0000012cfe0019b8677c0042d42973926ee66db
  | 21, 0 => 0x6866d07c72001941b4f40044126178000002f3f00000134be001c91d07c000005bf78007baaebb0012154ade000003cdfe6b9c118c78003b4751f0013892e3e002001117c0040633778006cca67b
  | 21, 1 => 0xe48cbbe001e9bc67e712ba428d4a38009f47000d0d49f600000239fc0000091cfcb82e019cd4285c033d8000001457c0029523a7800000c5bf001436713e002032babc004000b278006b89f6f
  | 21, 2 => 0x1119593e000e59c87c00000397e80057aac9f00116cb83e0018d1c1bc002aa1f1dc85800474f001388ba3e002714207c003b6336f80085a2d277baa653ee600230c00bc0025c3a87800a0511df
  | 21, 3 => 0xb77e780ea1c13c004e223af8000005cdfa2cac87c3738a033433c000009caf800564945f9c476865ba0000002e7c000003b3f8006b85c2d000af53ef60023cc007c0034d564f80000071bf
  | 21, 4 => 0x1184e0de001592037c005136b978000010cbf9c511e031e00182b047c000006bbf8009c45b5d2e02d033ca000002abfc0047c800f800564841f000cdd0a3f28dc92993c0040009af8009b0751f
  | 21, 5 => 0xea47c3e001781707e0036638278008acac9f000a553abe9c5340cb74001da37fe80069ed31f001301593e002711597c000005b9f8003f62d1f000000fdfe001590267e712ba16898006c0751f
  | 21, 6 => 0x227e000004c9fc00400546f8009c42e1f9de704df1e0015d0f8ec004e2594f8009031e5f00115d593e0023e2b26c00479382f8009c4dadf00129deebe0020411dbc001d4054f800720447e
  | 21, 7 => 0x136fe0000036afc0031c527d800000a53f0000014abe0014aa767c00000a19f80085aac8f000a5478be00000096fc0038e6517800946ab1f00137511be0020005e7c00321564fce23826fcf
  | 21, 8 => 0x26bfe002714df7c0045d52af80090b001f00100070be002713c67c00400416f8004b4752f000e3888fc00149a71ec0049e25bf00088e706f3a835c5a260000038efdb32b23825800728a657
  | 21, 9 => 0xaf0e0de000da1aebc004120387ab22e019cd9c4d0c7c3600000310fc00479428f0009c4ca1f000ae8cdf6001590aa7c000004f7f800000013f00000187be00149930ec001d4130f8000011cdf
  | 21, 10 => 0x1ceee000df0677c0000084f7ce280c9c4f00000121feac90a0b458000004bcfcdb4fa3e1b000000a23e0027117f7c000000dff800000593f000000c87e0000023aec00000515f8005e4751f
  | 21, 11 => 0x18cfe00129a3fcc003a0564fa9923a3e2b9c5018981e0011f9d47c0026937cf80066e751f0008fc65f60000021ffdc91c117278002e01add0010b5a1de001e123fec002a50cfd80067065df
  | 21, 12 => 0x1191b5be001f53d37c001d41e2f800001023f00000072fe0017fa04ec000003b9f8008004b1f0010194cde0023b4003c000000d1f8000003cff000ca0ea1e00000327fc003b3114fca3564a54f
  | 21, 13 => 0x75088bd13dc92a56c00479168b8005261f3b80075065ba00216922bc00000931f9c132864cf0013e26fbe000ed0cb7c002b22d0f800800ec170012dc339e001590727c000003a8f8004ec751f
  | 21, 14 => 0x1d7e0027cab27c0045d3a8f8004e2706f0011654cde000e09bcbc002b20baf800a3f019f0012662dbe00000451fc003dd574f800780dadf000000d97e00223aa3ee77ce23b4e8007a0ac9f
  | 21, 15 => 0x88f0008e9c0013c8dc7c00214416f0009bf191f4d275065b8002000c87c002b231ef80089e769d00138957bedddb5b5c3e71343574d80069e427e3a832c49baac8e09be3c001d4272f80096c19df
  | 22, 0 => 0x71fe0020025cbc000007d1f80095cabfb000a950a760022327d7c0027932ef8004286f9f000d7d4abe00000441fcea1c1196e800800154f0000022dbe001590f47c00000660f800998704f
  | 22, 1 => 0x10b538de0000017bfc00000861f800000968f00145960f6750df11d3c002dc111d800001017f00136065be0026d11d7e002142e0e0008bb16df7ba9f4c866001321d47c004060ce78006ee6d3d
  | 22, 2 => 0x1783e002712c16c0042d2617800526477b0007043e5f132001303c0027d420f8006eea33b000a54df3e00000356fc002cf1f1dc00382318f000001b4ff436714063c00000697fc007ba704f
  | 22, 3 => 0x9407c3e000ea0437c004a3329780080001df000970e0de0015d0f87c0052a800fa143a832dc001388351ef753e9d44c003d36eef800654a55f001118b83a0000050efc004c04faf800a5aac9f
  | 22, 4 => 0x840b83a002869c1be1e9c119768009de8ffb9c4ae938b7389591da74004b82e0f80066ec95f000ac8c4bf000b80b454005026d6f800798ac9f000ac91e3e001249977e27ab21f0d8003b4704d
  | 22, 5 => 0x9c4ae89836002601707400000170b80000084ff0005c0133a000004e37c0000064af80076e65df9d8ac8e09e0012f1be7c0000086ffc0023a2d0f9b63e065bd38a0311d3c004a34ed3800650c94f
  | 22, 6 => 0xae8cdbe002814df7c00474800f80080c850f000704ba5f47e000673c004754f2f800840706f000ae94cf6002939d47c000006b3f8008f2d0df00086c8ebe000002c6fc004ef3b4f80000008bf
  | 22, 7 => 0x10acb83e0023e4477c004db064fc003823e0f0000010c7e00292c067c0044709af80054a753b3825c065da000ea1be7c0045b086f8004b8852e000000c67e0000001bfcea0cb168a8005640abb
  | 22, 8 => 0xa30193600242aa5ac001c12b3780090a6f8f0000005cbeed5c928c6c004292e1680000101ff00113ca6fc000004cd7c00337196f800884f76f0006d0193a000001f4fe42c006ee7800000fb3f
  | 22, 9 => 0x111d51be001b59c1bc00000149f800000a77f0010f5593e0025a8673e8fc0027878002242e570000013c7e000004b9fd591c11f058003a809bd00137e005e00293c5b7c003876eefce29bf018f
  | 22, 10 => 0x2007e002002607c004e280cfc0038266cf000ae833b6001529cbf400000359f8003fa751f001001945e000000dbfc0000084df8003a85e5f9c4ddc88bc0012e0b49c004ef9b0f800000df3f
  | 22, 11 => 0x121623be00204377be86ce2574d8000007a3f0007508c3e002904c07c00400223f51f800850f000ac911be0026fb327d3e9c137c7800000e9770010a0b85e0016c85eac0000069ff8008002d1f
  | 22, 12 => 0x42835c5a64002554007c004794e2f8000009bbf00137ce0df360e08cbb400000157f80078c706f00000181fe0003381c3c0042d23b780000024ff724ac8e09e0015923fec000005e7f8004fa63df
  | 22, 13 => 0x11e4983f184ea0cb74003283837d1f800a54f00145a6dbe0020e0b4bc004063a87800564769f0013889b3e00235442bc0032c23b7800000c1ff0013015a3e001591707c0044287e78007240edf
  | 22, 14 => 0x13e4ed3a002711cb7c002b2520f8008843e2f000e4807be00281cb87c00000903f9c137c5c0d000704bfde000001c1fc00000563f80052a3e1b00000075fe0000018efc0025f3837b433823e2b
  | 22, 15 => 0xe494abed0cea0cb74003ae564f800564970f0007a4137a001c91607c0040826d78003a86d1f001388cc3e001e0150fa712ba23adc8553219eb00070488fc00000171fc003a6383b8009d8751f
  | 23, 0 => 0x13bd9bbe000004b87c004423377bdd4fa36f30000013d3e00000214f80046480cf800650852e00138825be000c80f8ec00000a25f8007248fdb000ae90a36000004a8fc001be2f0f800800c8df
  | 23, 1 => 0x1020191e0015d2997c00000659f800000196fa3f000ea1e00196328bc00000a11f80055e706f7bad3d3ee60000042dfe7127d3b4ece27282d17800f753ee60019c0677c004d8564f800899001f
  | 23, 2 => 0xa9465f6001940b49c0051f8177800634c5df0009f415760000006dfc001be196f8000000b3f000f75d06e0000027ffc0000022bfc4f88c704f000ac8153e001a1a5cbc000005b1f8009be871f
  | 23, 3 => 0xdac88be000888b4d800000535f8003b419fd000001931e0000042b7c0035c06578009c5032f56435c5a26f753e9c1cc000003c9fb38564704f000001847e000000b4dc00000205f80054a751f
  | 23, 4 => 0x778ac8e09f388e08673c002b2130f8009ae319f0000020a7e0014c9d0bc000005fdf8009c4071f000f7497fc00000373fd590f81e8da713a832dd0009a4ed7a00000045fe8f9d438278008005b1f
  | 23, 5 => 0x1156003e001bba93ec00000385f8005649d5f000b64ea3e001d22b27e0029938278005e4ac9f000ae8ea36002711f17c00338428f8004f219df000d3da4de750980cb74004a347fd8008f2475f
  | 23, 6 => 0x89f000e5ba00242aafec00000635f8009b0c15f000ce14abe002814067c001dd3a8f800526a37b0000012bfe0028f9977c002b247ef80066eac9f000d0cd8be00000428bc0044723b7bdd4fa8532
  | 23, 7 => 0x14be0025c1317c004061967ce242819ce0011e149f6001b79be7c002714b97800000ac9f000ac93b3e001590f17c0022b428f800000597f0009f51ff6000c4904f8001da2e7e800650ac8f
  | 23, 8 => 0xb945266001591397c0045d564f800000867f000970985e000f01d47c0039007538000011fbf0009f4ed3e0010a1daf40027d379b800000837f001459ae5f38a033773c002b2222f2b24f2704f
  | 23, 9 => 0x188fe0027135c3c001970ce7ce2428704f0008fcb872001021d47c003ba527580080d002f000000fb7ef01bb9c1b4001b613de800001187f00147d343e0000050ffc003b2116fb4f4fa751d
  | 23, 10 => 0x13bd52f6001bb9c1bc001da2e0ece216819c700136e27be001a1b28bd591c1196e8009de6f9f0011c9343e000ac898d8000009a7f800000a13f0009e50a3e000000307c003b8564f800800d99f
  | 23, 11 => 0x1903e002238b47c0000049ef80000111ff000d0c88fc001592647dbb9c1223700090adadf000d9959360019c1d47c003c5564f800382412d0011094cde00000343fc00000449f8009c46fdf
  | 23, 12 => 0x2827e000003c3fe8fc0019678005260c9b9c5216279e00000122fc0036438378009b09f5f0013bc9d7c704df0cbb4002680ce780080c706f800f753eae750ba0cb74000002fbf80052a9e5f
  | 23, 13 => 0xac821be00216c2a7c001c126d78006eedb1f7baac93ea600000123fc00000579f9d423a32dd001250e8fa0026fc857c003903a178009c4797d000000377ef758d27dcc003d322cfce27300717
  | 23, 14 => 0x100092be0026c1da74004cb2d8ec007ba474f0010190a5c000e59c1bc0027e064d8007242e5f001360b83a0021aa99bc0000053ff80085addef000768ea7a000003cafc0022938378009f69e5f
  | 23, 15 => 0xff8ea3e00251ba8dc00000639f80032864df0013be031f389bb99b6e42a9952a7ab22e03e1b9c4750e09e0028140cbc004db3827800000f97f000d7d593ee48890b95c000001bbfc0023a318f
  | 24, 0 => 0xde7e001e5ab27c002ba196d800946cddf000974e0de9812e9c13c00170054e800800221f000ca138de000002d77c000003a3f8004f2751f0000004dfe00293ab27e42c003a0780071ea55f
  | 24, 1 => 0xac952f600194130bc000005fbf80038212ef780a4cea36002230327deeb434fb9800396723d9c4ddd5d36001591be7c004051f0f800001036f000ed51ff60012e11dbc004007e0f8000009c7f
  | 24, 2 => 0x147e65bf38a032ba6c0032a564f800382166d0010185a4e0013ea757c000006e5f80000018bf000000987e000004d6fc004e23a0f800000faff00000236fe000002b6fc00271223f00069e66fb
  | 24, 3 => 0x65c493e0021011dbc000002a1f800000327f0004e465fc000002ddfc004e232efcec38232ed000cdd3ebe001080327c00000257f800001331f000e6d407600098111f800400575d8000005cfd
  | 24, 4 => 0x74fe001591fd7e2119b1f158000014a3f4fa9e4e09e001b6b5abc000003d7fcef9c5020f000924ea3e0020a82abe7140603878009800c9f000000586e001b19c1bc003f76eef800972f75f
  | 24, 5 => 0xac88c3e000ea09e7c000003cbf8009c49a1f000cdcb83a0000007cfc0042d0647ce2946a64f000ae8e0f60022391d7a8fcef8007800800319f8004747c1f022001c13e42a993a8780096c165f
  | 24, 6 => 0x146549f60000025cfc001c10397800000dc3f9c4ae8cc3600000324fc004e2046f80064cacaf000db59c3e001960f8ec002e1155d800000075f000704c9de001c92a56c004cb0ce7c643a8704f
  | 24, 7 => 0x2e019c191a0000050dfc004e2824fbdd4fa9c730007c4e0def753e9bccc00338196f800a1aca2f000ddc8cfc000001d7fc00406564780000088bf000000ed3a00227b5cbc004a554bd800580751f
  | 24, 8 => 0x145a603f1922d9c13c004796eef8005646d1f001190cbbe00000480fc0030538368005749e9b000ae90a75388e09783deea7d2619800800725f0009a51ef68505a03258004ec564fc00336474f
  | 24, 9 => 0x20adf302008b43c003c032ef800981006f0013bd5d36001fc3d37c004b70bcfc006866d1d0000016b7e001b31be3c004b85b2f8000005d3f00138a213e00000420fc003c623b7ce2728aeb3
  | 24, 10 => 0xdb53cbe002002aa7c0000023bf80080cd0ef00076865fb38a031bf3c00000a23f8000007bff000750e43e0019411dbd7fab2428d80052a469f000000dcfe0000044dfc004ec37d78009d1389f
  | 24, 11 => 0xacfe000001ba7c0031a1f1d8009c418df000000cb7e704df0323c002ba16998009b63d1f00111e035e0008e911f8000002dbe80074c4777001191343e00222223bc00000a35f800884750f
  | 24, 12 => 0x3a8704ca1e0000007efc0036b168f800000daff00138a1abe0012e0cbb400279196f800a3e9a5f4c070465d80021616cbc00279172fab21f03c5b000c4c5a6f47e002b23e711c11967800946a97b
  | 24, 13 => 0x1388321e0013e9be7c0020c3a8f800564a95f9c513d52b60000037efc004004c6f8006d6447e000704dfde000002b47c003b566efce2574071ba04750e09e000000b8fc0021034cf800000b2bf
  | 24, 14 => 0x92c76fa0026f8b47c001d4234f80000137ffa3eac8e09e00242c067c0000078df8006ca706f0010015d3e00000031fc0051f397e800000509f00000258be0000041e7c002a54fbd800000313f
  | 24, 15 => 0x1408cbbe000cb9947c00472397e80000097ff0013bd9c3e00000328fc00000a0bfc4f88c474f000d5cea3e001348673c004444fb38000006bff686ca07c5713d52aa26d59271196e8009c532df
  | 25, 0 => 0x7ba9f48ee600000309fe713941f0b8007449c77000e3c5cbe0016cab27c002a52e1c80080c9c6f0006f8b83a0000017ffc000001b3f800574ac9b00046065fc000a28673c001b40cfec425323e2b
  | 25, 1 => 0xf4c33be0019c3263c0006705c78009c4bfdf001058175e001591dd7e711da064ed189c4b05b0007e0e0de00203130bdbb9d4196e800800742f00072c33da001f83e3bc002ba382f80051819fb
  | 25, 2 => 0x144c9d7c0020014e7e0029923a78000002b370008f4ea7600000143fc001c10d678009de76bd76aa3144b6000004fafc00519585db7738266eb00147d4abe002812687c000002c7f80000092ff
  | 25, 3 => 0xae90a3c00252ab0ec001be18c78003a0706f0009a51ebe0000004cfc0000055ff80000007ff90aac94cd600000469fc00343575dce272866d76ccd8ce09e0020c07cbc002b23c0f80080c9f4f
  | 25, 4 => 0x850da7a001f1bddbc003774b97a714d08fdb000d69595e00277a797deebc64fb9ce2728ae9700000165fe001592047c004cb8c8f80000035bf000000eabe002000167c0000065bfcef9c4704f
  | 25, 5 => 0x1388d3bf216000673c00338564f80080c768d000a310a7600251b9bdc004062e0680000062bf0007dc5a5e0014a8673c00000017f80038265ef00113e233e00172adfbc0045e80cf80047e32fd
  | 25, 6 => 0xed552f6001eebc37c002683837800382436f001494e5fa0026044f7c004db2e0f8005742d17000f4d0a3e00286c06bc0051f3a8f80000131bf0011b22dbe00000261fc0044f420f80088ef75f
  | 25, 7 => 0x138934be002391d47c000000d57800885002f0008fc197747e0027d3e0021438270008b29f7700070411df389daa8c6c003bc564f8009c419df000e505c2e000002c1ec000007d5fc85724a64b
  | 25, 8 => 0x1313e001320cbf4004080cf7800001443f000ae938f6001591daf4000007e3f8003b40c9f000948ea3e002711457c004a3561d80088424ef0012d025be0013c8ec7c00000805f800800b3df
  | 25, 9 => 0xfb59bbe002711cbf4002ba261d8008008b9f000000e6be00000077fc0000041df8000003edf001118e09e000001dffc004a3574d800a3f16df0012f45a2e002239c97ce09be18a780080c476f
  | 25, 10 => 0x30fe001592797c004e205cf8003a86d3d000ff9593f000e08b41c0000047ad800884706f000001a4fe000002edfc000006f1fce2564704f0000021dff3607c0cb78004578007d1f8005c0d
  | 25, 11 => 0x111c7c3e002002597c0043580178009c45cdf001396713e002814cb7c004e838378000013fff000840e09e0025744fbc004728b6fc85800850f0000025bfe0012e0323c004e2278f80000033ff
  | 25, 12 => 0x138a693e000e591dbc004e201ef8009c4851f001214e8fb28d3ea795c00416800f8006b8751f90b1e6279e000002c8fc002ba4fad800518753b001300e09ef01592936c001c104c78008002fdf
  | 25, 13 => 0x20c7e0000001e7c00000707f8009c4581fa1b388ef3a001bbb28bc001c10c7780000124bf001000551e0026c0327c003d33a8f800a2c8ffb00084101be0018930cbe42c0052a78008b619cf
  | 25, 14 => 0x13891fb7389ca2995c00377223f000564925f000ec946760011e9d47c004e252af80086a706f000d5d59760000048ffc000006eff8008c89a5f0011090a5c001eb1d47c004df80d78003a849df
  | 25, 15 => 0x8b8cdfa001d9a8a6c00400396e80080c2d1f000002037e001a1aba7e27aa53835800574769900130da1bf13ce09be3c0000033bf80089eccaf00111ccdbe0000028dfc0040842978005745c19
  | 26, 0 => 0x90aa653ed6000002d4fc0050d575d800888ac9f001190e5fa0025d07c7c000008f1f800000d93f000edd593e0000008dfc002e53a8f80037c32fd0006d888fc0024a1cbf642ab253278009baae1f
  | 26, 1 => 0x116c93be00000188fc00000789f80097018cf000000edfe0024e2b27c000002b4f80087c9f6f0000024bbe35c5a0324c003b2512f800946ce1f8c8ac8e09e0015909e7c005253a8f800676751f
  | 26, 2 => 0x887e002020cb7e42c003a87c003363e1b0007505f3e0023c9d07c00000453f800580ac9f001362025e001ecb387c0000026dfbc0564704f0013ee713e002210b49c004cb3837ce2824070f
  | 26, 3 => 0x9808505a2c000fe8cbf4003dd55fdb925643e1b000ce13ebe002711e17642a992e148000013b7f000000e5fe0019b9b4740045732978007fa751f0013587c3e851080b458004c0154f8009c619cf
  | 26, 4 => 0x1c43e001ae10bbc00000267fc00686704f001388ea3e00242c0bbc003af564f8006b85c2f0000026dbe00000198fc0000045bfb776904476000ae88ef60026d8f17c004e2420f0009b8445f
  | 26, 5 => 0x90a750e09e0026d9397c001131dff000001197f001388b6be002322957c003281f1d8005fe706f88f000e09e0019b8327c000004bbf8004c0975f00000061ee00089098f80040071cf8003a8249f
  | 26, 6 => 0x444193c002812697c002ba4e2f80076aac3b001020ea5e00149867ec004d6336f8006705c1d9c513ced3a001e02957c00000064f80000012ff00132e16de000001cffdeeb774fb98006500c8f
  | 26, 7 => 0x116d53be00000460fc004e28b6f8000002f37001461593e000002e27c002ba260f80076aae9b0011d93cbe002001907c0027d3b5ebdd3826f2d001109591e001ca0b4dc000001a7f80017219cf
  | 26, 8 => 0x8c870433db409591c13c0000050bfab2382650f001214cbbf38a030673c00502397ece24fa704f0000003a3e001eeb6b7c00432428f0003b46fcd0013c25c3e000da0cbf4000006c7f800990411f
  | 26, 9 => 0x704d3de001831d47c004943a8f80055e3e3b000ac9063e001549d47c0028c3a8f8008c87c7d000a3065f6002044007c001d41daf8009ae705f0000025afe001e128cec0027d4f2f8007e2ddef
  | 26, 10 => 0xac88d3e0020003a7c0044268778009bef75f8009c4e09e001e98cb7c0051666ef80000064ff88f00151b600000404bc004643a8f80094ca4fb001388f4be001d708ebc0049b6d6f80000127ff
  | 26, 11 => 0xa4d0a760013c97076711da3826bb5518706b00070433de00242a687c0051c3a8f8004d0385f000ee9593e750e08c83e711c12e06800000073f4e29712c9e002518be9c004df18cf800000163f
  | 26, 12 => 0x9a4e0de0020002ebdbbb5c3a878008022d0f00000200de001d928c7c000003e3f8003f62d17000002057e8b90a1c1b00025c1cf7800728ac9f00111d4cbe001abab27e001c12607800a3f2e1f
  | 26, 13 => 0x1388bc3e750cb8cb74004e39c4f800a04a55f0007d0447a0014a9947c001c128b780055e66fb7ba9f4192600000237ed3e9b61f19b436266d35000002703ece1590f86c0000012ff8008004f2f
  | 26, 14 => 0xdac7c3e980e59c1b4004e26c2f80076ace1f000000e9fa7047c0cbb27140642878005569c7b00075057be001898f8dc00000913f800a1aae9f0011922dbe00227a3fec004e2170b800a17389f
  | 26, 15 => 0x1389b6be000ea1783c004066ef7c8580032cf0007049e5e0000002ffe7142d2e068003820baf00000008fe00111a21bc004b80ce7800a5502ef800a647c36002279da7c00197190fd1f38232ed
  | 27, 0 => 0x137c7c3e00000434fc004e2172f800574475f000a5138f6ce15d2b26c0022e4517800000699f0006f8193e0000011ffc00293520d800000b93f000e05ae5e0028ece27c0042d0cf7a7d36c66f3
  | 27, 1 => 0xdaccdbe0026517074004ef369e80050019fb00110938de00000351fc000006b978009a4706f7249f47c36000e080fbc0021438378009c432df000c513ede0018999bdc002a5065d80000013ff
  | 27, 2 => 0xa4cea76001260f8be712ba0ced80000091df000000dffe00221130bc005023a8f8003a8651f00077465fa000e0960bd592791f0d800001343f000d7088dc000003e0fc0039c6efb80089e787d
  | 27, 3 => 0x9a12e5e001dc190dc004ae3a8f80085c751f00136227be002003597c0048152b780081032ef0008fce0d600254c797c001d2337e800758a33b000a54e0de000004b0fc0011d0d678009dea33b
  | 27, 4 => 0x257fe0000032f7c001da3827ca35329f677249f4cdb60000008ebc0051f564f8009be66df00078065fa00000365fc0027d0e598009def4df9b066c65ba001d728cbc00000863f80088c5c1f
  | 27, 5 => 0x13ece0de0028145b7c00377555d800000e33f0009c52cbe001081707c0000049b780085a852f8007048e9e0000010ffc004e228bf4e280c750f000fa9eebe002002187c00398039ba7147e751b
  | 27, 6 => 0x1064445e002030323c002b24a4f8008d713df00145952f6f01bb99be4000001cffcf99c4769d001300b83e00216960bc0025e3837800a3e6faf00132e42be002392b27d3023a38358000004cbf
  | 27, 7 => 0x4c0750e09f27a42c003c00000a13f80080036df000bbcb83a001718b47c000005c7f80077aac9f001000523e000001f8fc002c33a8f800664751f00000122fe0000009dfc004e26def8009b29f5f
  | 27, 8 => 0x13893d3e002000937dbb99b223d0009deafbb766e4945360000006b7c004d838278005646d3d9df216001f0010a11d380040069ef800800727d00138952b73895d2146cea1c1168780089e4b2f
  | 27, 9 => 0x10bfe001ae2b27c002b2519d800000763f00000068fe000002ac7c000001b9f80090b11af00000020fe0027149e7c00377575d80000014ff001070525e00214970bc003666c6f8009c52e1f
  | 27, 10 => 0x65c5a3e00000197fce099b32e78007a6ac9f000001823e002032baec0044623a78003820a8f001388823e0023c8677c000003ebf80089ecddf9bea648e9e00152aa26c003922b4f800000743f
  | 27, 11 => 0xa3f000191e002169d4bc004060397b921f032de00000028ff0008e8b41c002b2512f8007acac9f000ac893be0022111dbe214001f07800903001f0009712cbe00000116fc0025249ef8008b6706f
  | 27, 12 => 0x128d4cde00172ab27c004f947fd80045c751d00000110df109590f82c0000056ff80080cf75f000e48da3a002624857dbbb483379800624c3df0013be045e0000043ffc0048e8f2fce238232ed
  | 27, 13 => 0x870ea3e704df1703c00476533780000008ff98035c5a26001c928c6e65a142e0e000a4aac9f000ced593e001b5a997c00268168f8000009a3f00000086fe001a799bf40000005af8003d2706f
  | 27, 14 => 0xa4cea3e00252a8cec00293197d8000013bbf4fa9e47c360025c4647c0042d800f800382094f000f0949f6000004dcfe712ba3a8d8009905c1d0013e4ed3e0026daba6c002ba331d800722a977
  | 27, 15 => 0x137d4cbe0021c8f8bc004854d2f80062630f7001001963e00000529fc00479428f800980261f94713d591e00000412fc003373827800624751f90b001591e001590be7c0000048cf8009b8447e
  | 28, 0 => 0x1389593f32cb80b456001c11966800001046f00123a42bf109a18f8ac002d70ce78000011d7f000704bc5e000004467c002ba064d800978261f0006f862be0027114d7c00249197ec4f54a476b
  | 28, 1 => 0x90aac8e09e000002037d3ea79336d800000a83f0008e8e0de002429cbf4000009d1f800000841f0013882cbf190e08cbb4000006bdf8006c2706f000ac8493f38a030cb3c00000885f800564a9df
  | 28, 2 => 0x1021595e001592a27c001be0d6f80087266ef00075088be001b69c1bc0000097cf80080c6fef0010187c3e00134a5a7c00000980fce29469f570011f14abe000000267c0040008af800000093f
  | 28, 3 => 0x910e0de0028f9da7400000642f8003822e6f00000031fe000ea0593c002142f170003b2475f3a832c33ba0011fa3cec0041c16938008a50b6f0012ade9be000004bc7c004a3369e8003e2166d
  | 28, 4 => 0x13be0015d01cec000000fef8003ca071d000000b57a002714097c0000086bfc47800474f0012b5593e002222a1be711da2e0e800946a33b00085105bf2154c832ae0034323a7a693a832dd
  | 28, 5 => 0x12154abe00000126fc002b2518f8003ac2d1f000000eb7e001590ed7c0044f54bd8000010a6f001018cdbe0020031a7c00000546d8006eeae9f0014595d36001348c87c0027d369e80089e6f9f
  | 28, 6 => 0x96c985e0023e1d47c001da0ce6800000cfff00097033de000bc0b49c00406574f8006700c9f001105595e0014627dec00502970f800928ac9f9471f2001e00000064be002714b878008f2751f
  | 28, 7 => 0x17e7edddae2b23c00000915fb663a8704f000001497e002713057c004e4980f80085a32ef001186003e0028e2b27c004ef527d8009be765f000f4d3ebe000003f8fc004cb168f80000132ff
  | 28, 8 => 0x7502f3eac8cb8cb768fab21f0d800336661f800d0d941e001c736b7c004271c378005185c39000e507c6f38a6c1da76811c1197680000011bf38265065da0026b91d7c004a352a7a143a832dd
  | 28, 9 => 0x8b8d3f8001e9970760027123a780088af76f000ac857be000ea1617e77ce280c78003b40cbd00146160f6001a19def4003663295ca390b000f000001397ef01dd293ac0036f3837c006ee704f
  | 28, 10 => 0x8fcb877388e08323c0050c9befc00260474f00113e031e0000018f7c001d41c2f80054a706b9c4ae865b6002232a5ec002ba330f8003826f8f000001bcfe002239c9f4000005fff80088f001f
  | 28, 11 => 0x4f3fc0000025bf0009c51d9f001278e0df2160027d3c0025c429780072866f7000e14e0de0028b3387d592521f0d8004f20c9f0012e0e0de002003c37c002b22f07800000507f
  | _, _ => 0

private def cutCode (i : Nat) : Nat :=
  ((cutCodePages (i / 256) (i / 16 % 16)) >>>
    ((i % 16) * 39)) &&& 0x7fffffffff

set_option maxRecDepth 10000 in
private def cutWirePages : Nat → Nat → Nat
  | 0, 0 => 0x1fffffe0000000003fc03fc0000000007f80000000000000f000f000000000019801980000000002a802a80000000002a802a800000000033003300000000001e001e000000000003fffc000000000007878000000000000cccc0000000000015554000000000001555400000000000199980000000000000ff
  | 0, 1 => 0x11111111000000001dddddddc00000002affaaff800000005555ffff00000000aaaaaaaa000000015554000000000002828282800000000444444440000000067fe67fe00000000cccffffc000000019999999800000003333000000000000606060600000000088888888000000008888888800000000fff0fff
  | 0, 2 => 0x1ffff999800000003fffeaaa800000007fff800000000000fff0fff000000001f9f9f9f800000003ebebebe800000007878787800000000f0f0000000000001e001e00000000003bbbbbbb800000006666666600000000cccc0000000000018181818000000002aaaaaaa800000005555000000000000a0a0a0a0
  | 0, 3 => 0x444400004444000044440000444400007ff800007ff800000ffffffffff000001fe01fe01fe000003fc0003fffc000007f8000007f800000ff00000000000001e0000001e00000033000000330000005500000055000000550000005500000066000000660000003c0000003c00000007fffffff80000000fffff0f0
  | 0, 4 => 0xeeee0000eeee000157fc000157fc0002aaaffffffff80005555555555550000aaaa0001fffe00015554000155540002aaa80000000000050500000505000008888000088880000cffc0000cffc0001999ffffffff8000333333333333000066660001fffe0000cccc0000cccc0001999800000000000303000003030
  | 0, 5 => 0x1f5f40001f5f40003c3c3c3c3c3c00007878000078780000f0f0000000000001e0000001e0000003bbb80003bbb80006666666666660000cccc0000cccc000199980000000000030300000303000005555555555550000aaaa0000aaaa000155540000000000028280000282800004444000044440000800080008000
  | 0, 6 => 0x1e0000001e00000030003000300030005000500050005000500050005000500060006000600060003fffffffffffc0007fffaaaaffff8000ffff3333ffff0001fffe01fffffe0003fffc0003fffc0007fff800078780000ffff0000cccc0001fffe000155540003fffc000000000007ff800007ff80000fcfc0000fcfc
  | 0, 7 => 0x6601fe006601fe00cc00cffffffffc0198019999999998033003300ff00ff006600660066006600cc00cc00000000019800000198000003000300030003000440044004400440044004400440044007ffff8007ffff800f00ff000f00ff001e001ffffffffe003c003c03fc03fc007800780078007800f000f00000000
  | 0, 8 => 0xee00ee00ee00ee017c017c017c017c02affff802affff805555550055555500aa01fe00aa01fe01540157fffffffc02a802aaaaaaaaa8055005500ff00ff00aa00aa00aa00aa015401540000000002a8000002a80000050005000500050008800880088008800fc00fc00fc00fc019ffff8019ffff8033333300333333
  | 0, 9 => 0x199999801999998033003333333333006600660066006600cc00cc000000000198000001980000030003000300030005555550055555500aa00aaaaaaaaaa015401540154015402a802a80000000005500000055000000a000a000a000a0011001100110011002020202020202000404040000000000080000080800000
  | 0, 10 => 0x1fe01fe0154015403fc03fc0000000007f8078007f807800ff00cc00ff00cc01fe015401fe015403fc0003fffc000007f8000007f800000ff00000000000001f801f801f801f803e803e803e803e807878780078787800f000f0f0f0f0f001e001e001e001e003c003c00000000007800000078000000ee00ee00ee00ee
  | 0, 11 => 0x66606660666066603fffffffffffffc07fffff807fffff80ffffff0000000001feabfe01feabfe03fccffc03fccffc07f87ff807f87ff80ff00ffffffffff01fe01feabfeabfe03fc03fccffccffc07f807f87ff87ff80ff00ff00ffffff01fe01fe01fe01fe03fc03fc03fc000007f807f8078007800ff00ff00cc00cc
  | 0, 12 => 0x11119999111199982222aaaa2222aaa844444447fffffff88888888cccccccc111111115555555422222222222222204444444444400000888888880808080111111100000000022220202222202004440000444400000888000000000000110111011101110017fc17fc17fc17fc2aa82aa82aa82aa83ff03ff03ff03ff
  | 0, 13 => 0x222222220000000044440000444400008080808080808080fffffff0fffffff1ffe1ffffffffffe3ffc3ffc3ffc3ffc7ff87ff800000000fff00000fff00001e1e1e1ffffffffe3c3c3c3c3c3c3c3c6660666066606660aaa0aaa0aaa0aaa11ff11ff11ff11fe23322332233223304554455445544550888ffff8888ffff
  | 0, 14 => 0x414000000000000082028202820282010101010101010102000a000a000a000400140000000000080000002800000008ff88ff88ff88ff915511551155115522662266226622664447fffc4447fffc888aaaa8888aaaa911133331111333322222223fffffffe44444445555555548888888999999999111111111111111
  | 0, 15 => 0x41e141e141e141e082aa82aa82aa82a90507fffd0507fffa0a0f0f0a0a0f0f0414155554141555482828283fffffffd05050507878787820a0a0a0aaaaaaaa4141414141414140828282828280000105050505000500020a0a0a0808080804141414000000000828280028282800105040405050404020a00000a0a00000
  | 1, 0 => 0x5151515141414140a2a2a2a22222222145454540000000028a8a0a0a8a8a0a05151111151511110a2a00002a2a000014505450545054502888a888a888a88845544554455445548a8a8a8a8a8a8a8911155551111555522222222aaaaaaaa4444444444444444888888880000000111100001111000020ffa0ffa0ffa0ff
  | 1, 1 => 0x55540001fffffffeaaa80003fffc00015550000555555552aaa0000aaaa00005554000141400000aaa80002222000015550000000000002aa8aaa8aaa8aaa85541554155415540aa82aa82828282815505550000000002aa0a0a0aaa0a0a05540000155400000aa22aa22aa22aa2150055005500550028a8a8a8a8a8a8a8
  | 1, 2 => 0x5555555400000000aaaaaa82aaaaaa815555500555555002aaaa8a8aaaaa8a85555414155554140aaaa8282aaa800015555050505050502aaaa0a0000000005555400155554000aaaa2222aaaa22215554444555500002aaa8888888888885555111000000000aaaa0202aaaa02015551111555511112aaa00aaaaaa00aa
  | 1, 3 => 0x5555555555ff55feaaaaaaaaaaabfffd5555555555550502aaaaaaaaaaa88885555555555540000aaaaaaaaaa82aa815555555545454542aaaaaaaa0a0a0a05555555541400000aaaaaaaa800280015555555444444442aaaaaaa888800005555555501010100aaaaaaa8888888895555555005500552aaaaaaa0000aaaa
  | 1, 4 => 0x5577557755775576aabeaabeaabeaabd5557fffffffffffaaaaffffaaaaffff5555ffff55555554aaabfffc0003fffd5557fff800000002aaafafaaaaafafa5555dddd5555dddcaaaaeeeeaaaaeeed555557fd555557faaaaaaaaffffffff55555555ffff5554aaaaaaabebebebe95555555777777772aaaaaaabbbbbbbb
  | 1, 5 => 0x6060606060606060c0c0c0c00000000181800001818000030003000300030005fff5fff5fff5ffeabfffffeabfffffd57fd57fffffffffaaffaaffaaffaaff55ff55ff55555554abfeabfc03fc03fd57fd57f800000002affaaaaaaffaaaa55fe01ff55fe01feabfc0002abfc000157d557d557d557d2aeeaaeeaaeeaaee
  | 1, 6 => 0x6666666666666666cccccccccccc000199999999818181833333333222222226666666600000000ccccc0c0ccccc0c199991111999911133330000ffff00006666000066660000cccc000000000001998199819981998323232323232323261e061e061e061e0c2c2c2c2c2c2c2c181878781818787830303030f0f0f0f0
  | 1, 7 => 0x67fe67fffffffffecffccffccffccffd9ff99ff8000000033ff000033ff00006767676767676766cddccddccddccddd99f999f999f999fb333ffffffffffff6667fffe6667fffecccffffc00000001999bbbb9999bbbbb33333ff333333ff66666667fffffffecccccccddddddddd999999999ff99ffb33333333333ffff
  | 1, 8 => 0x800180018001800100030000000000020000000600000003fff3fff3fff3fff77ff77ff77ff77feeeeffffeeeeffffddddddddffffffffbbbbbbbbbbbbbbbb7777777755555554eeeeeeeccccccccdddddddd800000003bbbaaaabbbbaaaa7776666777766666eeec0002eeec0001d5d5d5d5d5d5d5d33ffffff33ffffff
  | 1, 9 => 0x8181e1e18181e1e1030333330303333206060607fffffffc0c0c0c0f0f0f0f08181818199999999030303030303030206060606060000040c0c0c0c000c0008181818101010101030303000000000206060006060600040c08080c0c08080818000018180000103000000000000020406040604060404040404040404040
  | 1, 10 => 0x9191818191918181232222232322222246400006464000048c0c8c0c8c0c8c0911191119111911113311331133113322626262626262624444cccc4444cccc88888889999999991111111111111112222222200000000444400004444000081ff81ff81ff81ff03c303c303c303c206660666066606640c0ffffc0c0ffff
  | 1, 11 => 0x999800018180000133300002222000026660000000000004cc8ccc8ccc8ccc8998199819981998133033303030303026606660000000004cc0c0c0ccc0c0c0998000019980000132233223322332226006600660066004c00cc00000000009191919191919191232323230303030246464644444444448c8c8c800000000
  | 1, 12 => 0x999981819999818133330303333000026666060606060604cccc0c000000000999980019999800133322223333222226664444666600004ccc888888888888999911100000000133320203333202026662222666622224ccc00cccccc00cc99980001ffffffff33300003fffc00026660000666666664ccc0000cccc0000
  | 1, 13 => 0x999999999998000133333333330333026666666646464644cccccccc0c0c0c0999999998180000133333333000300026666666444444444ccccccc88880000999999990101010133333331111111126666666006600664ccccccc0000cccc999999980000000133333303333333026666600666666004cccc8c8ccccc8c8
  | 1, 14 => 0x9999ffff999999993333fffc0003fffe6667fff800000004cccfcfcccccfcfc9999dddd9999dddd3333777733337776666667fe666667fccccccccffffffff99999999ffff999933333333f3f3f3f26666666777777774cccccccdddddddd9999999999ff99ff333333333333fffe6666666666660604ccccccccccc8888
  | 1, 15 => 0x9fff9fff9fff9fff33ffffff33fffffe67fe67fffffffffccffccffccffccff99ff99ff9999999933ff33fc03fc03fe67fe67f800000004cffccccccffcccc99fe01ff99fe01ff33fc000333fc000267e667e667e667e4ceecceecceeccee99bb99bb99bb99bb333f333f333f333e6667fffffffffffccccffffccccffff
  | 2, 0 => 0xaaaaaaaa000000015555414155554142aaaa2222aaaa22255550000ffff0000aaaa0000aaaa00015554000000000002aa82aa82aa82aa85454545454545454a1e0a1e0a1e0a1e1434343434343434282878782828787850505050f0f0f0f0a0a0a0a0a0a0a0a141414140000000028280000282800005000500050005000
  | 2, 1 => 0xabababababababab55dd55dd55dd55deaafaaafaaafaaafd555ffffffffffffaaabfffeaaabffff5557fffc00000002aaabbbbaaaabbbbd55555ff555555ffaaaaaaabffffffff55555555dddddddeaaaaaaaaaffaaffd55555555555ffffaaaaaaaaaaaaaaab5555555555540002aaaaaaaa82828285555555544444444
  | 2, 2 => 0xbbbbffffbbbbffff77777777fffffffeeeeeeeeeeeeeeeeddddddddccccccccbbbbbbbaaaaaaaab7777777400000002eeee6666eeee6665ddd5555dddd5555bbba0001bbba00017373737373737372babababababababd5ffffff55ffffffabfeabffffffffff57fd57fd57fd57feaffaaff8000000055ff000055ff0000
  | 2, 3 => 0xd401d401d401d401838383838383838307070706060606060e0e0e0a0a0a0a0c1c1c1c000000001838303038383030307050507070505060e00000e0e00000c181c181c181c18182838283828382830007000700070005fff5fff5fff5fffbebebebebebebebf7d7d7d7c00000002faf80002faf80005dffddffddffddff
  | 2, 4 => 0xd9d9d9d941414141b3b3b3b0000000036766666767666666ceca0a0ececa0a0d9d80001d9d80001b333b333b333b3336007600760076006aeaeaeaeaeaeaead5d5d5d581818181abababaaaaaaaaab5757575000000006aeac0c0eaeac0c0d5d55555d5d55555aba80003aba800035607560756075606aaaeaaaeaaaeaaa
  | 2, 5 => 0xdddd5555dddd5555bbbaaaab333000037775555555555556eeeaaaa00000000dddc0001dddc0001bbb80003333000037770000555500006eee000000000000ddd9ddd9ddd9ddd9bbabbbabbbabbbab7707770777077706ecceecceecceeccdd55dd55dd55dd55b803b803b803b8036767676767676766cecececcccccccc
  | 2, 6 => 0xdddddddddddd9999bbbbbbbbbbbaaaab7777777777700006eeeeeeeececececddddddddd5d5d5d5bbbbbbbb838383837777777666666666eeeeeeeaaaaaaaadddddddc00000001bbbbb3b3bbbbb3b37777575777775756eeee0e0eeeee0e0dddd9999dddd9999bbbb3333333333337776666555500006eeecccc00000000
  | 2, 7 => 0xe001e1e1e001e1e1c003c003ffffffff8007800787878787000f000f000f000e001e001e0000001c003c003000300038007800500050007000f00000000000e0018001e0018001c0028003c00280038000000780000007000000000000000ddffddffddffddffbbbbffffbbbbffff77777777fffffffeeeeeeeeeeeeeeee
  | 2, 8 => 0xe181e18000000001c303c003c303c00386060607860606070c00000f0c00000e141e141e141e141c283c283c003c00385078505050505070a0f0a000000000e141e001e141e001c2828283c28282838500000785000007080f080f080f080e0e0e0e0e0e0e0e1c143c143c143c1438187818781878187000fffff000ffff
  | 2, 9 => 0xe1e10101e1e10101c3c14143c3c1414387818187878181870f000f0f0f000f0e1e00001ffffffffc3c00003fffc000387800007878787870f00000f0f00000e1e00001e0000001c3c000030300000387800005050000070f0000000000000e1c1e1c1e1c1e1c1c303c303c303c30386078607800780070c0f0c0c0c0c0c0
  | 2, 10 => 0xe1e1e141e1e1e141c3c3c003c3c3c00387878007878000070f0f000f000f000e1e1e00000000001c3c38383c3c3838387860607878606070f0c0c0f0f00000e1e1818181818181c3c303000000000387860007878600070f0a0a0f0f0a0a0e1e14141e1e00001c3c282828282828387850500000000070f0a000f0f0a000
  | 2, 11 => 0xe1e1e1e1e001e001c3c3c3c3c000000387878787070707070f0f0f0c0c0c0c0e1e1e1e181800001c3c3c3c30003000387878785050505070f0f0f0a0a00000e1e1e1e140014001c3c3c3c20202020387878782828282870f0f0f030303030e1e1e1e001e001e1c3c3c3c00003c3c387878780000000070f0f0c0f0f0f0c0
  | 2, 12 => 0xe1e1e1ffe1e1e1ffc3c3c3c3ffffffff87878787ffff87870f0f0f0fff0fff0e1e1e1e1f9f9f9f9c3c3c3c3ebebebeb87878787afafafaf0f0f0f0f3f3f3f3e1e1e1e1e1ffe1ffc3c3c3c3c3c3ffff87878787878780070f0f0f0f0f0c0c0e1e1e1e1e1e14141c3c3c3c3c3c0000387878787860786070f0f0f0f0a0f0a0
  | 2, 13 => 0xe1fe01ffe1fe01ffc3fc0003c3fc000387e787e787e787e70faf0faf0faf0fae1ebe1ebe1ebe1ebc3cfc3cfc3cfc3cf8787ffffffffffff0f0fffff0f0ffffe1e1ffffe1e1e1e1c3c3fffc0003ffff8787fff8000000070f0fff0f0f0fff0e1e1f9f9e1e1f9f9c3c3ebebc3c3ebeb8787afaf8787afaf0f0f3f3f0f0f3f3
  | 2, 14 => 0xe7e7e7e666666667cfcfcfcc000000039f9f87879f9f87873f33333f3f33333e7e60001e7e60001cfc3cfc3cfc3cfc3999f999f999f999f2f2f2f2f2f2f2f2e3e3e3e3e3e3e3e3c3ffffffc3ffffff87ff87ffffffffff0fff0fff0fff0ffe1ffe1ffe1e1e1e1c3ffc3fc03fc03ff87ff87f8000000070fff0f0f0fff0f0
  | 2, 15 => 0xebebebebffffffffd7d7d7d7d7d7d7d7afafafaf878787875f5f5f555555555ebebebea00000001d7d7c3c3d7d7c3c3afaaaaafafaaaaaf5f50000f5f50000ebe1ebe1ebe1ebe1d557d557d557d557a7a7a7a7a7a7a7a73fff3fff3fff3ffe7e7ffffe7e7ffffcfcfcfcfffffffff9f9f9f9f9f9f9f9f3f3f3f3f0f0f0f0
  | 3, 0 => 0xf1f1f1f111111111e3e3e3e000000003c7c78787c7c787878f88888f8f88888f1f00001f1f00001e3c3e3c3e3c3e3c3c447c447c447c4477ff77ff77ff77ffefefefefefefefefdddffffddddfffffbbbbbbbfffffffff777777777777777eeeeeeee00000001dddc0001dddc0003afffafffafffafff5f5fffff5f5ffff
  | 3, 1 => 0xf5e1f5e000000001ebc3c3c3ebc3c3c3d7855007d7855007af00000faf00000f5d5f5d5f5d5f5d5eb23eb23eb23eb23d557d557d557d557aaafaaaf000f000f555f55555555555eaabeaa800000003d5578007d5578007aaaaaaafaaaaaaaf5540001f5540001e803e803e803e803c7c7c7c7c7c7c7c78f8f8f8f0f0f0f0
  | 3, 2 => 0xf5f5e1e155540001ebebc3c000000003d7d75757d7d75757afac8c8fafac8c8f5f55555f5f55555ebeaaaabc3c00003d7d5555555555557afaaaaa00000000f5f40001f5f40001ebe80003c3c00003d7d0000555500007afa000000000000f5f1f5f1f5f1f5f1ebc3ebc3ebc3ebc3d787d78787878787af0faf0aa00aa00
  | 3, 3 => 0xf5f5f5f5f5f40001ebebebebebc3ebc3d7d7d7d7d557d557afafafafa00fa00f5f5f5f5f1f1f1f1ebebebebc3c3c3c3d7d7d7d757575757afafafac8c8c8c8f5f5f5f555555555ebebebe800000003d7d7d787d7d7d787afafaaafafafaaaf5f5f401f5f5f401ebebe3e3ebebe3e3d7d78787d7d78787afaf0f0f0f0f0f0
  | 3, 4 => 0xf9d9f9d9f9d9f9d9f333f333f333f333e667e66780078007cccfcccccccccccf999f99800000001f333c003f333c003e6666667e6666667ccc0000fccc0000f801f801f801f801efefefefefefefefd7ffd7ffd7ffd7ffafafffffafafffff5f5f5f5ffffffffebebebebebebebebd7d7d7d7d7d78787afafafafafaaaaa
  | 3, 5 => 0xf9f99999e1e00001f3f3333333333333e7e6666000000007cfca8a8fcfca8a8f9f80001f9f80001f3f00003c3c00003e7e0000666600007cfc000000000000f9f1f9f1f9f1f9f1f3c3f3c3f3c3f3c3e787e78787878787cf0fcf0cc00cc00f9e1f9e000000001f3c3c3c3f3c3c3c3e7866007e7866007cf00000fcf00000
  | 3, 6 => 0xf9f9f9f9f1f1f1f1f3f3f3f3c3c3c3c3e7e7e7e767676767cfcfcfcccccccccf9f9f9f951515151f3f3f3f000000003e7e7e787e7e7e787cfcfcccfcfcfcccf9f9f801f9f9f801f3f3e3e3f3f3e3e3e7e78787e7e78787cfcf0f0f0f0f0f0f9f9e1e199980001f3f3c3c000000003e7e76767e7e76767cfcccccfcfccccc
  | 3, 7 => 0xfdfc0001fdfc0001fbf3fbf3fbf3fbf3f7d7f7d7f7d7f7d7ef0fef0fef0fef0fdddfdddfdddfdddf7f7f7f7f7f7f7f7e7ffe7ffe7ffe7ffcfcfffffcfcfffff9f9f9f9fffffffff3f3f3f3f3f3f3f3e7e7e7e7e7e78787cfcfcfcfcfcccccf9f9f9f9f9f80001f3f3f3f3f3c3f3c3e7e7e7e7e667e667cfcfcfcfc00fc00
  | 3, 8 => 0xfe000001fe000001fc00000000000003f7f7f7f7f7f7f7f7efefefefcfcfcfcfdfdfdfdf5f5f5f5fbfbfbfbc3c3c3c3f7f7f7f777777777efefefeccccccccfdfdfdfd55555555fbfbfbf800000003f7f7e7e7f7f7e7e7efefafafefefafafdfde1e1fdfde1e1fbfbbbbbfbfbbbbbf7f66667f7f66667efeaaaafefeaaaa
  | 3, 9 => 0xfe1ffe1ffe1ffe1ffc3ffc3ffc03fc03f87ff807f87ff807f05ff05ff05ff05fe07fe07fe07fe07fc03fffffc03fffff807faaff807faaff00ff00fffffffffe01fe01feabfeabfc03fc03fc000003f807f80780078007f00ff00cc00cc00fe01fe0154015401fc03fc0280028003f807f80000000007f00aa00ff00aa00
  | 3, 10 => 0xff55fe01fe01fe01feaaaaabfeaaaaabfd500007fd500007fa8ffa8ffa8ffa8ff41ff41ff41ff41fe83fe83fc03fc03fd07fd0505050507fa0ffa000000000ff11ff11ff11ff11fe23fe23fc03fc03fc47f807fc47f807f80ff80ff80ff80feabfeabfeabfeabfccffccffccffccff88ff88ff88ff88ff0fff0fffffffff
  | 3, 11 => 0xff99ff99ff99ff99ff33ff33fc03fc03fe67fe6666666667fccffcc00000000ff99fe01ff99fe01ff333333ff333333fe600007fe600007fc8ffc8ffc8ffc8ff81ff81ff81ff81ff03ff03fc03fc03fe07fe0000000007faaffaaffaaffaaff55ff55fe01fe01feabfeaaaaaaaaabfd57fd5000000007faaff00ffaaff00
  | 3, 12 => 0xffe1fe01fe01fe01ffc3fc0000000003ff87e787ff87e787ff0faf0fff0faf0ffe1e1e1ffe1e1e1ffc3c3c3fc000003ff87878787878787ff0f0f000000000ffe19981ffe19981ffc2aa83ffc2aa83ff800007ff800007ff00000ff000000ffe00001e1e00001ffc0000000000003ff77ff77ff77ff77fe0ffe0ffe0ffe0
  | 3, 13 => 0xffe7ffe7ffe7ffe7ffc3ffffffc3ffffff87ff87ffffffffff0fff0fff0fff0ffe1ffe1ffe1e1e1ffc3ffc3ffc00003ff87ff87fd07fd07ff0fff0ff00ff00ffe1ffe1f9e1f9e1ffc3ffc3ebc3ebc3ff87ff8787878787ff0fff0ccc0ccc0ffe1ffe155415541ffc3ffc000000003ff87fd07ff87fd07ff0ff00fff0ff00
  | 3, 14 => 0xfff5fff5fff5fff5ffebffebffc3ffc3ffd7ffd7fd57fd57ffafffaff00ff00fff5fff5f5f5f5f5ffebffebc3c3c3c3ffd7ffd555555557ffafffa00000000fff5ffe1fff5ffe1ffebfc03ffebfc03ffd7d7d7ffd7d7d7ffaf0f0fffaf0f0fff55555fff55555ffe80003ffe80003ffc7ffc7ffc7ffc7ff5fff5fff5fff5
  | 3, 15 => 0xfffe000000000001fffbfffbfffbfffbffe7ffe7ffe7ffe7ffcfffcfff0fff0fff9fff9ff99ff99fff3fff3fc03fc03ffe7ffe7e7e7e7e7ffcfffcf0f0f0f0fff9fff999999999fff3fff000000003ffe7ff87ffe7ff87ffcff00fffcff00fff9f9f9fff9f9f9fff3c3c3fff3c3c3ffe66667ffe66667ffc0000fffc0000
  | 4, 0 => 0xfffe0001fffe01fffffc0003ffc00003fff80007f8000007fff0000fcfc0000fffe0001f5f40001fffc0003c3c00003fff8000780000007fff0000eeee0000fffe000199980001fffc000303000003fff8000555500007fff0000a0a00000fffe000111100001fffc000155540003fff8000199980007fff000000ff0000
  | 4, 1 => 0xfffe01fffffe01fffffc03fffffc0003fff807f807f807fffff00ff00000000fffe01e1fffe01e1fffc0333fffc0333fff80557fff80557fff0055ffff0055fffe0067fffe0067fffc003ffffc003ffff80007fffffffffff0000fffff0f0fffe0001ffff9999fffc0003fffeaaabfff80007fffaaaaffff0000ffff3333
  | 4, 2 => 0xfffe8889fffe8889fffccffffffccffffff9999ffffffffffff3333ffff3333fffe6667fffe0001fffccccccccccccffff9999800000007fff3030ffff3030fffe4445fffe4445fffc4447fffc4447fff87ffffff87ffffff0f0ffffffffffffe1e1ffffe1e1ffffc1417fffc1417fff8181ffff8181ffff00ffffffffff
  | 4, 3 => 0xffff414141414141fffe828000000003fffd0007fffd0007fff8888ffff8888ffff1111fffe0001fffe222222222223fffc444000000007fff8080ffff8080fffeeeeffffeeeeffffd57fffffd57fffffaaaaffffffffffff5555ffff5555fffeaaabfffe0001fffd555555555557fffaaaa800000007fff5050ffff5050
  | 4, 4 => 0xffff5555fffffffffffeaaabfffeaaabfffd5557fffd0507fffaaaaffff8888ffff5555fffe0001fffeaaabebeaaaabfffd555787850507fffaaaaeeeeaaaaffff555599991111fffeaaaaaaaaaaabfffd555000000007fffaaa0ffffaaa0ffff5401ffff5401fffea2a3fffea2a3fffd0507fffd0507fffa0a0ffff0000
  | 4, 5 => 0xffff9999f9f99999ffff3333c3c30303fffe666777766667fffccccccccccccffff999955551111ffff333000000003fffe6607fffe6607fffcc00ffffcc00ffff9191ffff9191ffff0303ffff0303fffe0607fff80007fffc0c0c0c0c0c0ffff818000000001ffff0003ffff0003fffddddffffddddffffaaffffffaaff
  | 4, 6 => 0xffffddddffff5555ffffbbbbfffc0003ffff777777777777fffeeeeccccccccffffdddd55555555ffffbbb800000003ffff6767ffff6767fffeaeaffffeaeaffffc1c1ffffc1c1ffff7777ffff7777fffe67fffffe67fffffccccffffffffffff9999ffff9999ffff3333ffff0303fffe6667fffc4447fffccccffff0000
  | 4, 7 => 0xffffe1e1ffe1e1e1ffffc3c3fc03c003ffff8787e7e78787ffff0f0fafaf0f0ffffe1e1e1e1e1e1ffffc3c333330303ffff878555550507ffff0f000000000ffffe181ffffe181ffffc283ffffc283ffff8007ffff8007ffff000ffff0000ffffe001e001e001ffffc00000000003ffff7777ffff7777fffeeeeffffcccc
  | 4, 8 => 0xfffff5f5f5f5f5f5ffffebebc3c3c3c3ffffd7d555555557ffffafa00000000fffff5e1fffff5e1ffffeaabffffeaabffffc7c7ffffc7c7ffff5f5fffff5f5ffffe7e7ffffe7e7ffffc3ffffffc3ffffff8787ffffffffffff0f0fffff0f0ffffe1e1ffffe001ffffc3c3ffff0303ffff8787fffd0507ffff0f0ffff0000
  | 4, 9 => 0xfffffe0000000001fffffbfbfffffbfbffffe7e7ffffe7e7ffffcfcfffff0f0fffff9f9ffff9999fffff3f3fffc0003ffffe7e7e7e7e7e7ffffcfcf0f0f0f0fffff9f999999999fffff3f000000003ffffe787ffffe787ffffcccfffffcccfffff5f5fffff5f5ffffebebffffc3c3ffffd7d7fffd5557ffffafaffff0000
  | 4, 10 => 0xfffffff9fffffff9ffffffebffffffebffffff87ffffff87ffffff0ffffff00ffffffe1ffffe1e1ffffffc3fffc0003ffffff87ff87ff87ffffff0ff00ff00ffffffe1e1e1e1e1ffffffc000000003fffffe67fffffe67fffffaaffffffaaffffff41ffffff41fffffc03fffffc03fffff807fff80007fffff00ff00ff00
  | 4, 11 => 0xfffffffe01fe01fffffffffc03fc0003fffffff807800787fffffff00cc00ccfffffffe01540155fffffffc01540157fffffff80198019ffffffff000f000ffffffffe0001fffffffffffc0003c3c3fffffff800066667fffffff0000aaaafffffffe0000aaabfffffffc0000cccffffffff80000787ffffffff000000ff
  | 4, 12 => 0xfffffffea0a0a0a1fffffffd11111113fffffff9f9f9f9fffffffff33ff33fffffffffe6667fffffffffffccccccccffffffff999980007fffffff30303030fffffffe44444445fffffffc44444447fffffff87ff87ffffffffff0f0ffffffffffffe1e1e1e1ffffffffc14141417fffffff81818181ffffffff00ffffff
  | 4, 13 => 0xffffffff55551111fffffffeaaa80003fffffffd55055507fffffffaa00aa00ffffffff51515151fffffffe82828283fffffffd05000007fffffffa000a000ffffffff11111111fffffffe22200003fffffffc04040407fffffff77777777fffffffeabfeabfffffffffd5557fffffffffffaaaaaaaaffffffff55550000
  | 4, 14 => 0xffffffff9999ffffffffffff33333333fffffffe66660607fffffffcccc8888ffffffff99980001ffffffff33033303fffffffe60066007fffffffc8c8c8c8ffffffff81818181ffffffff03000003fffffffe00060007fffffffbbbbbbbbffffffff55ff55fffffffffeaaabfffffffffffd55555557fffffffaaaaa0a0
  | 4, 15 => 0xffffffffe1e18181ffffffffc3c28283ffffffff87800007ffffffff0c0f0c0ffffffffe141e141ffffffffc003c003ffffffff80000007fffffffeeeeeeeeffffffffdddd9999ffffffffbbbaaaabffffffff77700007fffffffececececffffffffd5d5d5d5ffffffff83838383fffffffeeeeeeeeffffffffccffccff
  | 5, 0 => 0xfffffffff9f80001fffffffff3c3f3c3ffffffffe667e667ffffffffafafafafffffffff5f5e1e1ffffffffebeaaaabffffffffd7d00007ffffffffaf0faf0fffffffff555f555ffffffffe3e3e3e3ffffffffafafafafffffffff3f3f3f3ffffffffe1ffe1ffffffffffc3c3ffffffffffff87878787ffffffff0f0f000
  | 5, 1 => 0xfffffffffffe01fffffffffffffc0003ffffffffffe7ffe7ffffffffffafffaffffffffffe1ffe1ffffffffffc3c3c3ffffffffff800007fffffffffccffccffffffffff55ff55fffffffffe83fe83fffffffff807f807fffffffff000000fffffffffdfdfdfdfffffffff3f3f3f3ffffffffe7e78787ffffffffcfccccc
  | 5, 2 => 0x3ffffffffffffff87fffffffffffff00fffffffffffff9f9ffffffffffffebebffffffffffff8787ffffffffffff000ffffffffffffddddffffffffffff3333fffffffffffe0607fffffffffffaaaaffffffffffff4141fffffffffffe2223fffffffffffaaaaffffffffffff3333
  | _, _ => 0

private def cutWire (i : Nat) : Nat :=
  ((cutWirePages (i / 256) (i / 16 % 16)) >>>
    ((i % 16) * 63)) &&& 0x7fffffffffffffff


private def frontierCount : Nat := 7359

private def mixWire (w : Nat) : Nat :=
  let x := ((((w &&& 4294967295) ^^^ 0) * 2654435761) +
    (((w >>> 32) ^^^ 0) * 2246822519)) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

private def stateHash (ws : List Nat) : Nat := ws.foldl (fun x w => x + mixWire w) 0 &&& 4294967295

private def hashSearch (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo + 1 < hi then
      let m := (lo + hi) / 2
      if cutHash m ≤ h then hashSearch h fuel m hi else hashSearch h fuel lo m
    else lo

private def frontierState (i : Nat) : List Nat :=
  let code := cutCode i
  (inputWires.zipIdx.filterMap fun (w, j) => if code.testBit j then some w else none) ++
    ((List.range 3).filterMap fun j =>
      let w := (code >>> (6 + 11 * j)) &&& 0x7ff
      if w == 0 then none else some (cutWire (w-1)))


private def lookup (ws : List Nat) : Bool :=
  let h := stateHash ws
  let i := hashSearch h 14 0 frontierCount
  (List.range 2).any fun offset =>
    let j := i - offset
    decide (j < frontierCount) && (cutHash j == h) && ws.isPerm (frontierState j)

private theorem lookup_sound (ws : List Nat) (h : lookup ws = true) :
    ∃ i < frontierCount, ws.Perm (frontierState i) := by
  obtain ⟨offset, _, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨_, h.1.1, List.isPerm_iff.mp h.2⟩

private noncomputable def prefixSearch (dm mp base : Nat)
    (leaf : List (Nat × Nat × Nat) → Bool) : Nat → List (Nat × Nat × Nat) → Bool :=
  Nat.rec leaf (fun k ih ws => decide (ws.length ≤ base + k + 2) && coversD mp (base + k + 1) ws &&
    nextD_decor dm mp (base + k + 2 - ws.length) ws ih)

private theorem prefixComplete {dm T base : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (leaf : List (Nat × Nat × Nat) → Bool)
    (hleaf : ∀ ws, RunD dm (T &&& dm) base ws → leaf (ws.map (decorated pairs)) = true) :
    ∀ k ws, RunD dm (T &&& dm) (base + k) ws →
      prefixSearch dm (maskP pairs.length) base leaf k (ws.map (decorated pairs)) = true := by
  have hleft : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    have hh := List.all_eq_true.mp hpairs p hp
    simp only [Bool.and_eq_true] at hh
    exact hh.1.1.1
  have hright : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    have hh := List.all_eq_true.mp hpairs p hp
    simp only [Bool.and_eq_true] at hh
    exact hh.1.1.2
  intro k
  induction k with
  | zero => exact hleaf
  | succ k ih =>
    intro ws hw
    simp only [prefixSearch, List.length_map, Bool.and_eq_true]
    refine ⟨⟨decide_eq_true (run_len hw), ?_⟩, ?_⟩
    · unfold decorated
      rw [coversD_eq]
      simpa only [← Nat.add_assoc] using coversP_ok hd pairs hpairs hw
    · unfold decorated
      rw [nextD_decor_eq hd pairs hleft hright]
      exact nextD_complete hw (base + k) rfl _ (List.Perm.refl _) _
        (fun zs hz => ih zs hz)


def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

def cdMoves : List (Nat × Nat) := [(0x00f000f000f000f0, 4)]

private theorem cdMovesOK : cdMoves.all moveOK256 = true := by decide +kernel
private theorem cdMovesDOM : applyMoves cdMoves dom_63 = dom_63 := by decide +kernel
private theorem cdMovesTARGET : applyMoves cdMoves (targetTable &&& dom_63) =
    (targetTable &&& dom_63) := by decide +kernel

def orbitInsert (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: rest => if a ≤ b then a :: b :: rest else b :: orbitInsert a rest

theorem orbitInsert_perm (a : Nat) (xs : List Nat) : (orbitInsert a xs).Perm (a :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons b rest ih =>
    simp only [orbitInsert]
    split
    · exact List.Perm.refl _
    · exact (ih.cons b).trans (List.Perm.swap a b rest)

def orbitSort : List Nat → List Nat
  | [] => []
  | a :: rest => orbitInsert a (orbitSort rest)

theorem orbitSort_perm (xs : List Nat) : (orbitSort xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.nil
  | cons a rest ih => exact (orbitInsert_perm a _).trans (ih.cons a)

def orbitRep (xs : List Nat) : List Nat :=
  let orig := orbitSort xs
  let swapped := orbitSort (xs.map (applyMoves cdMoves))
  if swapped.lex orig (fun a b => decide (a < b)) then swapped else orig

theorem orbitRep_runD {s : Nat} {xs : List Nat}
    (h : RunD dom_63 (targetTable &&& dom_63) s xs) :
    RunD dom_63 (targetTable &&& dom_63) s (orbitRep xs) := by
  unfold orbitRep
  dsimp only
  split
  · exact Run.perm (orbitSort_perm _).symm
      (applyMoves_runD cdMoves cdMovesOK cdMovesDOM cdMovesTARGET h)
  · exact Run.perm (orbitSort_perm _).symm h

private def cutLeaf (dws : List (Nat × Nat × Nat)) : Bool :=
  coversD (maskP testPairs.length) 6 dws && !(lookup (orbitRep (dws.map Prod.fst)))

private noncomputable def certify (i : Nat) : Bool :=
  fastLive dom_63 (targetTable &&& dom_63) (maskP testPairs.length) 6
    ((frontierState i).map (decorated testPairs))

private theorem cutLeafSound (hcert : ∀ i < frontierCount, certify i = false)
    (ws : List Nat) (run : RunD dom_63 (targetTable &&& dom_63) 6 ws) :
    cutLeaf (ws.map (decorated testPairs)) = true := by
  unfold cutLeaf
  rw [show (ws.map (decorated testPairs)).map Prod.fst = ws from by
    simp [List.map_map, Function.comp_def, decorated]]
  have hcov := coversP_ok (by decide +kernel) testPairs pairCorrect run
  have hd : coversD (maskP testPairs.length) 6 (ws.map (decorated testPairs)) = true := by
    unfold decorated
    rw [coversD_eq, hcov]
  rw [hd, Bool.true_and, Bool.not_eq_true']
  by_contra! h
  have ht : lookup (orbitRep ws) = true := Bool.eq_true_of_not_eq_false h
  obtain ⟨i, hi, perm⟩ := lookup_sound (orbitRep ws) ht
  have actual := liveSearch_complete (by decide +kernel) testPairs pairCorrect 6 (frontierState i) (Run.perm perm (orbitRep_runD run))
  have htrue : certify i = true := (fastLive_eq _ _ _ _ _).trans actual
  exact Bool.false_ne_true ((hcert i hi).symm.trans htrue)

private theorem prefixNoRun (hcert : ∀ i < frontierCount, certify i = false)
    (search : prefixSearch dom_63 (maskP testPairs.length) 6 cutLeaf 3
      (inputWires.map (decorated testPairs)) = false) :
    ¬ RunD dom_63 (targetTable &&& dom_63) 9 inputWires := by
  intro run
  have ht := prefixComplete (by decide +kernel) testPairs pairCorrect cutLeaf (cutLeafSound hcert)
    3 inputWires run
  exact Bool.false_ne_true (search.symm.trans ht)

private theorem checkRange {p : Nat → Bool} (a b : Nat)
    (h : ((List.range' a (b - a)).all (fun i => !(p i))) = true) :
    ∀ i, a ≤ i → i < b → p i = false := by
  intro i hlo hhi
  have hm : i ∈ List.range' a (b - a) := by
    rw [List.mem_range'_1]
    omega
  simpa only [Bool.not_eq_true'] using List.all_eq_true.mp h i hm

private theorem joinRange {p : Nat → Bool} {a b c : Nat}
    (h1 : ∀ i, a ≤ i → i < b → p i = false) (h2 : ∀ i, b ≤ i → i < c → p i = false) :
    ∀ i, a ≤ i → i < c → p i = false := by
  intro i ha hc
  by_cases hm : i < b
  · exact h1 i ha hm
  · exact h2 i (by omega) hc


set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem no5 :
    liveSearch dom_63 (targetTable &&& dom_63) (maskP testPairs.length) 5
      (inputWires.map (decorated testPairs)) = false := by
  rw [← fastLive_eq]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem no6 :
    liveSearch dom_63 (targetTable &&& dom_63) (maskP testPairs.length) 6
      (inputWires.map (decorated testPairs)) = false := by
  rw [← fastLive_eq]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem no7 :
    liveSearch dom_63 (targetTable &&& dom_63) (maskP testPairs.length) 7
      (inputWires.map (decorated testPairs)) = false := by
  rw [← fastLive_eq]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem no8 :
    liveSearch dom_63 (targetTable &&& dom_63) (maskP testPairs.length) 8
      (inputWires.map (decorated testPairs)) = false := by
  rw [← fastLive_eq]
  decide +kernel

private def witness : Circuit := ⟨[
  ⟨.or, [2, 3]⟩,
  ⟨.or, [6, 4]⟩,
  ⟨.and, [1, 7]⟩,
  ⟨.and, [2, 3]⟩,
  ⟨.or, [8, 9]⟩,
  ⟨.and, [0, 10]⟩,
  ⟨.and, [4, 5]⟩,
  ⟨.and, [1, 12]⟩,
  ⟨.and, [9, 13]⟩,
  ⟨.or, [11, 14]⟩
], 15⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
theorem upper : HasCircuitSize 6 targetFunction 10 :=
  ⟨witness, by simp [FanInTwo, witness], by decide, by decide +kernel⟩


private def ifOn {α : Type} (condition : Bool) (xs : List α) : List α :=
  if condition then xs else []

private theorem any_ifOn {α : Type} (condition : Bool) (xs : List α) (f : α → Bool) :
    (ifOn condition xs).any f = (condition && xs.any f) := by
  cases condition <;> simp [ifOn]

def nextList (dm mp slack : Nat) (dws : List (Nat × Nat × Nat)) :
    List (List (Nat × Nat × Nat)) :=
  dws.flatMap fun da =>
    let a := da.1
    let ra := dws.erase da
    (ifOn (slack ≥ 1)
      (let w := negD dm a
       ifOn (w != 0 && w != dm && !(dws.any (fun x => x.1 == w)))
         (let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
          [dw :: ra] ++ ifOn (slack ≥ 2) [dw :: da :: ra]))) ++
    ra.flatMap fun db =>
      let b := db.1
      ifOn (a ≤ b)
        (let r := ra.erase db
         [false, true].flatMap fun conj =>
           let w := if conj then andD dm a b else orD dm a b
           ifOn (w != 0 && w != dm && !(dws.any (fun x => x.1 == w)))
             (let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                       else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
              [dw :: r] ++ ifOn (slack ≥ 1) [dw :: da :: r, dw :: db :: r] ++
                ifOn (slack ≥ 2) [dw :: da :: db :: r]))

theorem nextList_any (dm mp slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) :
    (nextList dm mp slack dws).any f = nextD_decor dm mp slack dws f := by
  simp only [nextList, nextD_decor, List.any_flatMap, List.any_append, any_ifOn,
    List.any_cons, List.any_nil, Bool.or_false, Bool.and_assoc, Bool.or_assoc]

def searchRoots : List (Nat × Nat × Nat) := inputWires.map (decorated testPairs)

def rootSteps : List (List (Nat × Nat × Nat)) :=
  nextList dom_63 (maskP testPairs.length) (10 - searchRoots.length) searchRoots

private theorem rootSteps_len : rootSteps.length = 132 := by decide +kernel

private noncomputable def childPrefix (xs : List (Nat × Nat × Nat)) : Bool :=
  prefixSearch dom_63 (maskP testPairs.length) 6 cutLeaf 2 xs


private theorem prefix_of_children (allFalse : ∀ i < 132,
    childPrefix (rootSteps.getD i []) = false) :
    prefixSearch dom_63 (maskP testPairs.length) 6 cutLeaf 3 searchRoots = false := by
  have hstep : rootSteps.any childPrefix = false := by
    rw [List.any_eq_false]
    intro xs hxs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxs
    have hb : i < 132 := by simpa only [rootSteps_len] using hi
    simpa [List.getD_eq_getElem?_getD, hi] using allFalse i hb
  change (decide (searchRoots.length ≤ 10) &&
    coversD (maskP testPairs.length) 9 searchRoots &&
    nextD_decor dom_63 (maskP testPairs.length) (10 - searchRoots.length)
      searchRoots childPrefix) = false
  rw [← nextList_any]
  change (_ && rootSteps.any childPrefix) = false
  rw [hstep, Bool.and_false]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk0 : ∀ j, 0 ≤ j → j < 32 → certify j = false :=
  checkRange 0 32 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk1 : ∀ j, 32 ≤ j → j < 64 → certify j = false :=
  checkRange 32 64 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk2 : ∀ j, 64 ≤ j → j < 96 → certify j = false :=
  checkRange 64 96 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk3 : ∀ j, 96 ≤ j → j < 128 → certify j = false :=
  checkRange 96 128 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk4 : ∀ j, 128 ≤ j → j < 160 → certify j = false :=
  checkRange 128 160 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk5 : ∀ j, 160 ≤ j → j < 192 → certify j = false :=
  checkRange 160 192 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk6 : ∀ j, 192 ≤ j → j < 224 → certify j = false :=
  checkRange 192 224 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk7 : ∀ j, 224 ≤ j → j < 256 → certify j = false :=
  checkRange 224 256 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk8 : ∀ j, 256 ≤ j → j < 288 → certify j = false :=
  checkRange 256 288 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk9 : ∀ j, 288 ≤ j → j < 320 → certify j = false :=
  checkRange 288 320 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk10 : ∀ j, 320 ≤ j → j < 352 → certify j = false :=
  checkRange 320 352 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk11 : ∀ j, 352 ≤ j → j < 384 → certify j = false :=
  checkRange 352 384 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk12 : ∀ j, 384 ≤ j → j < 416 → certify j = false :=
  checkRange 384 416 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk13 : ∀ j, 416 ≤ j → j < 448 → certify j = false :=
  checkRange 416 448 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk14 : ∀ j, 448 ≤ j → j < 480 → certify j = false :=
  checkRange 448 480 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk15 : ∀ j, 480 ≤ j → j < 512 → certify j = false :=
  checkRange 480 512 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk16 : ∀ j, 512 ≤ j → j < 544 → certify j = false :=
  checkRange 512 544 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk17 : ∀ j, 544 ≤ j → j < 576 → certify j = false :=
  checkRange 544 576 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk18 : ∀ j, 576 ≤ j → j < 608 → certify j = false :=
  checkRange 576 608 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk19 : ∀ j, 608 ≤ j → j < 640 → certify j = false :=
  checkRange 608 640 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk20 : ∀ j, 640 ≤ j → j < 672 → certify j = false :=
  checkRange 640 672 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk21 : ∀ j, 672 ≤ j → j < 704 → certify j = false :=
  checkRange 672 704 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk22 : ∀ j, 704 ≤ j → j < 736 → certify j = false :=
  checkRange 704 736 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk23 : ∀ j, 736 ≤ j → j < 768 → certify j = false :=
  checkRange 736 768 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk24 : ∀ j, 768 ≤ j → j < 800 → certify j = false :=
  checkRange 768 800 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk25 : ∀ j, 800 ≤ j → j < 832 → certify j = false :=
  checkRange 800 832 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk26 : ∀ j, 832 ≤ j → j < 864 → certify j = false :=
  checkRange 832 864 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk27 : ∀ j, 864 ≤ j → j < 896 → certify j = false :=
  checkRange 864 896 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk28 : ∀ j, 896 ≤ j → j < 928 → certify j = false :=
  checkRange 896 928 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk29 : ∀ j, 928 ≤ j → j < 960 → certify j = false :=
  checkRange 928 960 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk30 : ∀ j, 960 ≤ j → j < 992 → certify j = false :=
  checkRange 960 992 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk31 : ∀ j, 992 ≤ j → j < 1024 → certify j = false :=
  checkRange 992 1024 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk32 : ∀ j, 1024 ≤ j → j < 1056 → certify j = false :=
  checkRange 1024 1056 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk33 : ∀ j, 1056 ≤ j → j < 1088 → certify j = false :=
  checkRange 1056 1088 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk34 : ∀ j, 1088 ≤ j → j < 1120 → certify j = false :=
  checkRange 1088 1120 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk35 : ∀ j, 1120 ≤ j → j < 1152 → certify j = false :=
  checkRange 1120 1152 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk36 : ∀ j, 1152 ≤ j → j < 1184 → certify j = false :=
  checkRange 1152 1184 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk37 : ∀ j, 1184 ≤ j → j < 1216 → certify j = false :=
  checkRange 1184 1216 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk38 : ∀ j, 1216 ≤ j → j < 1248 → certify j = false :=
  checkRange 1216 1248 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk39 : ∀ j, 1248 ≤ j → j < 1280 → certify j = false :=
  checkRange 1248 1280 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk40 : ∀ j, 1280 ≤ j → j < 1312 → certify j = false :=
  checkRange 1280 1312 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk41 : ∀ j, 1312 ≤ j → j < 1344 → certify j = false :=
  checkRange 1312 1344 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk42 : ∀ j, 1344 ≤ j → j < 1376 → certify j = false :=
  checkRange 1344 1376 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk43 : ∀ j, 1376 ≤ j → j < 1408 → certify j = false :=
  checkRange 1376 1408 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk44 : ∀ j, 1408 ≤ j → j < 1440 → certify j = false :=
  checkRange 1408 1440 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk45 : ∀ j, 1440 ≤ j → j < 1472 → certify j = false :=
  checkRange 1440 1472 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk46 : ∀ j, 1472 ≤ j → j < 1504 → certify j = false :=
  checkRange 1472 1504 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk47 : ∀ j, 1504 ≤ j → j < 1536 → certify j = false :=
  checkRange 1504 1536 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk48 : ∀ j, 1536 ≤ j → j < 1568 → certify j = false :=
  checkRange 1536 1568 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk49 : ∀ j, 1568 ≤ j → j < 1600 → certify j = false :=
  checkRange 1568 1600 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk50 : ∀ j, 1600 ≤ j → j < 1632 → certify j = false :=
  checkRange 1600 1632 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk51 : ∀ j, 1632 ≤ j → j < 1664 → certify j = false :=
  checkRange 1632 1664 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk52 : ∀ j, 1664 ≤ j → j < 1696 → certify j = false :=
  checkRange 1664 1696 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk53 : ∀ j, 1696 ≤ j → j < 1728 → certify j = false :=
  checkRange 1696 1728 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk54 : ∀ j, 1728 ≤ j → j < 1760 → certify j = false :=
  checkRange 1728 1760 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk55 : ∀ j, 1760 ≤ j → j < 1792 → certify j = false :=
  checkRange 1760 1792 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk56 : ∀ j, 1792 ≤ j → j < 1824 → certify j = false :=
  checkRange 1792 1824 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk57 : ∀ j, 1824 ≤ j → j < 1856 → certify j = false :=
  checkRange 1824 1856 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk58 : ∀ j, 1856 ≤ j → j < 1888 → certify j = false :=
  checkRange 1856 1888 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk59 : ∀ j, 1888 ≤ j → j < 1920 → certify j = false :=
  checkRange 1888 1920 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk60 : ∀ j, 1920 ≤ j → j < 1952 → certify j = false :=
  checkRange 1920 1952 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk61 : ∀ j, 1952 ≤ j → j < 1984 → certify j = false :=
  checkRange 1952 1984 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk62 : ∀ j, 1984 ≤ j → j < 2016 → certify j = false :=
  checkRange 1984 2016 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk63 : ∀ j, 2016 ≤ j → j < 2048 → certify j = false :=
  checkRange 2016 2048 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk64 : ∀ j, 2048 ≤ j → j < 2080 → certify j = false :=
  checkRange 2048 2080 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk65 : ∀ j, 2080 ≤ j → j < 2112 → certify j = false :=
  checkRange 2080 2112 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk66 : ∀ j, 2112 ≤ j → j < 2144 → certify j = false :=
  checkRange 2112 2144 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk67 : ∀ j, 2144 ≤ j → j < 2176 → certify j = false :=
  checkRange 2144 2176 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk68 : ∀ j, 2176 ≤ j → j < 2208 → certify j = false :=
  checkRange 2176 2208 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk69 : ∀ j, 2208 ≤ j → j < 2240 → certify j = false :=
  checkRange 2208 2240 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk70 : ∀ j, 2240 ≤ j → j < 2272 → certify j = false :=
  checkRange 2240 2272 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk71 : ∀ j, 2272 ≤ j → j < 2304 → certify j = false :=
  checkRange 2272 2304 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk72 : ∀ j, 2304 ≤ j → j < 2336 → certify j = false :=
  checkRange 2304 2336 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk73 : ∀ j, 2336 ≤ j → j < 2368 → certify j = false :=
  checkRange 2336 2368 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk74 : ∀ j, 2368 ≤ j → j < 2400 → certify j = false :=
  checkRange 2368 2400 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk75 : ∀ j, 2400 ≤ j → j < 2432 → certify j = false :=
  checkRange 2400 2432 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk76 : ∀ j, 2432 ≤ j → j < 2464 → certify j = false :=
  checkRange 2432 2464 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk77 : ∀ j, 2464 ≤ j → j < 2496 → certify j = false :=
  checkRange 2464 2496 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk78 : ∀ j, 2496 ≤ j → j < 2528 → certify j = false :=
  checkRange 2496 2528 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk79 : ∀ j, 2528 ≤ j → j < 2560 → certify j = false :=
  checkRange 2528 2560 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk80 : ∀ j, 2560 ≤ j → j < 2592 → certify j = false :=
  checkRange 2560 2592 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk81 : ∀ j, 2592 ≤ j → j < 2624 → certify j = false :=
  checkRange 2592 2624 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk82 : ∀ j, 2624 ≤ j → j < 2656 → certify j = false :=
  checkRange 2624 2656 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk83 : ∀ j, 2656 ≤ j → j < 2688 → certify j = false :=
  checkRange 2656 2688 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk84 : ∀ j, 2688 ≤ j → j < 2720 → certify j = false :=
  checkRange 2688 2720 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk85 : ∀ j, 2720 ≤ j → j < 2752 → certify j = false :=
  checkRange 2720 2752 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk86 : ∀ j, 2752 ≤ j → j < 2784 → certify j = false :=
  checkRange 2752 2784 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk87 : ∀ j, 2784 ≤ j → j < 2816 → certify j = false :=
  checkRange 2784 2816 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk88 : ∀ j, 2816 ≤ j → j < 2848 → certify j = false :=
  checkRange 2816 2848 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk89 : ∀ j, 2848 ≤ j → j < 2880 → certify j = false :=
  checkRange 2848 2880 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk90 : ∀ j, 2880 ≤ j → j < 2912 → certify j = false :=
  checkRange 2880 2912 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk91 : ∀ j, 2912 ≤ j → j < 2944 → certify j = false :=
  checkRange 2912 2944 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk92 : ∀ j, 2944 ≤ j → j < 2976 → certify j = false :=
  checkRange 2944 2976 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk93 : ∀ j, 2976 ≤ j → j < 3008 → certify j = false :=
  checkRange 2976 3008 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk94 : ∀ j, 3008 ≤ j → j < 3040 → certify j = false :=
  checkRange 3008 3040 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk95 : ∀ j, 3040 ≤ j → j < 3072 → certify j = false :=
  checkRange 3040 3072 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk96 : ∀ j, 3072 ≤ j → j < 3104 → certify j = false :=
  checkRange 3072 3104 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk97 : ∀ j, 3104 ≤ j → j < 3136 → certify j = false :=
  checkRange 3104 3136 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk98 : ∀ j, 3136 ≤ j → j < 3168 → certify j = false :=
  checkRange 3136 3168 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk99 : ∀ j, 3168 ≤ j → j < 3200 → certify j = false :=
  checkRange 3168 3200 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk100 : ∀ j, 3200 ≤ j → j < 3232 → certify j = false :=
  checkRange 3200 3232 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk101 : ∀ j, 3232 ≤ j → j < 3264 → certify j = false :=
  checkRange 3232 3264 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk102 : ∀ j, 3264 ≤ j → j < 3296 → certify j = false :=
  checkRange 3264 3296 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk103 : ∀ j, 3296 ≤ j → j < 3328 → certify j = false :=
  checkRange 3296 3328 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk104 : ∀ j, 3328 ≤ j → j < 3360 → certify j = false :=
  checkRange 3328 3360 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk105 : ∀ j, 3360 ≤ j → j < 3392 → certify j = false :=
  checkRange 3360 3392 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk106 : ∀ j, 3392 ≤ j → j < 3424 → certify j = false :=
  checkRange 3392 3424 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk107 : ∀ j, 3424 ≤ j → j < 3456 → certify j = false :=
  checkRange 3424 3456 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk108 : ∀ j, 3456 ≤ j → j < 3488 → certify j = false :=
  checkRange 3456 3488 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk109 : ∀ j, 3488 ≤ j → j < 3520 → certify j = false :=
  checkRange 3488 3520 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk110 : ∀ j, 3520 ≤ j → j < 3552 → certify j = false :=
  checkRange 3520 3552 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk111 : ∀ j, 3552 ≤ j → j < 3584 → certify j = false :=
  checkRange 3552 3584 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk112 : ∀ j, 3584 ≤ j → j < 3616 → certify j = false :=
  checkRange 3584 3616 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk113 : ∀ j, 3616 ≤ j → j < 3648 → certify j = false :=
  checkRange 3616 3648 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk114 : ∀ j, 3648 ≤ j → j < 3680 → certify j = false :=
  checkRange 3648 3680 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk115 : ∀ j, 3680 ≤ j → j < 3712 → certify j = false :=
  checkRange 3680 3712 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk116 : ∀ j, 3712 ≤ j → j < 3744 → certify j = false :=
  checkRange 3712 3744 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk117 : ∀ j, 3744 ≤ j → j < 3776 → certify j = false :=
  checkRange 3744 3776 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk118 : ∀ j, 3776 ≤ j → j < 3808 → certify j = false :=
  checkRange 3776 3808 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk119 : ∀ j, 3808 ≤ j → j < 3840 → certify j = false :=
  checkRange 3808 3840 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk120 : ∀ j, 3840 ≤ j → j < 3872 → certify j = false :=
  checkRange 3840 3872 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk121 : ∀ j, 3872 ≤ j → j < 3904 → certify j = false :=
  checkRange 3872 3904 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk122 : ∀ j, 3904 ≤ j → j < 3936 → certify j = false :=
  checkRange 3904 3936 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk123 : ∀ j, 3936 ≤ j → j < 3968 → certify j = false :=
  checkRange 3936 3968 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk124 : ∀ j, 3968 ≤ j → j < 4000 → certify j = false :=
  checkRange 3968 4000 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk125 : ∀ j, 4000 ≤ j → j < 4032 → certify j = false :=
  checkRange 4000 4032 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk126 : ∀ j, 4032 ≤ j → j < 4064 → certify j = false :=
  checkRange 4032 4064 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk127 : ∀ j, 4064 ≤ j → j < 4096 → certify j = false :=
  checkRange 4064 4096 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk128 : ∀ j, 4096 ≤ j → j < 4128 → certify j = false :=
  checkRange 4096 4128 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk129 : ∀ j, 4128 ≤ j → j < 4160 → certify j = false :=
  checkRange 4128 4160 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk130 : ∀ j, 4160 ≤ j → j < 4192 → certify j = false :=
  checkRange 4160 4192 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk131 : ∀ j, 4192 ≤ j → j < 4224 → certify j = false :=
  checkRange 4192 4224 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk132 : ∀ j, 4224 ≤ j → j < 4256 → certify j = false :=
  checkRange 4224 4256 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk133 : ∀ j, 4256 ≤ j → j < 4288 → certify j = false :=
  checkRange 4256 4288 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk134 : ∀ j, 4288 ≤ j → j < 4320 → certify j = false :=
  checkRange 4288 4320 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk135 : ∀ j, 4320 ≤ j → j < 4352 → certify j = false :=
  checkRange 4320 4352 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk136 : ∀ j, 4352 ≤ j → j < 4384 → certify j = false :=
  checkRange 4352 4384 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk137 : ∀ j, 4384 ≤ j → j < 4416 → certify j = false :=
  checkRange 4384 4416 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk138 : ∀ j, 4416 ≤ j → j < 4448 → certify j = false :=
  checkRange 4416 4448 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk139 : ∀ j, 4448 ≤ j → j < 4480 → certify j = false :=
  checkRange 4448 4480 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk140 : ∀ j, 4480 ≤ j → j < 4512 → certify j = false :=
  checkRange 4480 4512 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk141 : ∀ j, 4512 ≤ j → j < 4544 → certify j = false :=
  checkRange 4512 4544 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk142 : ∀ j, 4544 ≤ j → j < 4576 → certify j = false :=
  checkRange 4544 4576 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk143 : ∀ j, 4576 ≤ j → j < 4608 → certify j = false :=
  checkRange 4576 4608 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk144 : ∀ j, 4608 ≤ j → j < 4640 → certify j = false :=
  checkRange 4608 4640 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk145 : ∀ j, 4640 ≤ j → j < 4672 → certify j = false :=
  checkRange 4640 4672 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk146 : ∀ j, 4672 ≤ j → j < 4704 → certify j = false :=
  checkRange 4672 4704 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk147 : ∀ j, 4704 ≤ j → j < 4736 → certify j = false :=
  checkRange 4704 4736 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk148 : ∀ j, 4736 ≤ j → j < 4768 → certify j = false :=
  checkRange 4736 4768 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk149 : ∀ j, 4768 ≤ j → j < 4800 → certify j = false :=
  checkRange 4768 4800 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk150 : ∀ j, 4800 ≤ j → j < 4832 → certify j = false :=
  checkRange 4800 4832 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk151 : ∀ j, 4832 ≤ j → j < 4864 → certify j = false :=
  checkRange 4832 4864 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk152 : ∀ j, 4864 ≤ j → j < 4896 → certify j = false :=
  checkRange 4864 4896 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk153 : ∀ j, 4896 ≤ j → j < 4928 → certify j = false :=
  checkRange 4896 4928 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk154 : ∀ j, 4928 ≤ j → j < 4960 → certify j = false :=
  checkRange 4928 4960 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk155 : ∀ j, 4960 ≤ j → j < 4992 → certify j = false :=
  checkRange 4960 4992 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk156 : ∀ j, 4992 ≤ j → j < 5024 → certify j = false :=
  checkRange 4992 5024 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk157 : ∀ j, 5024 ≤ j → j < 5056 → certify j = false :=
  checkRange 5024 5056 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk158 : ∀ j, 5056 ≤ j → j < 5088 → certify j = false :=
  checkRange 5056 5088 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk159 : ∀ j, 5088 ≤ j → j < 5120 → certify j = false :=
  checkRange 5088 5120 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk160 : ∀ j, 5120 ≤ j → j < 5152 → certify j = false :=
  checkRange 5120 5152 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk161 : ∀ j, 5152 ≤ j → j < 5184 → certify j = false :=
  checkRange 5152 5184 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk162 : ∀ j, 5184 ≤ j → j < 5216 → certify j = false :=
  checkRange 5184 5216 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk163 : ∀ j, 5216 ≤ j → j < 5248 → certify j = false :=
  checkRange 5216 5248 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk164 : ∀ j, 5248 ≤ j → j < 5280 → certify j = false :=
  checkRange 5248 5280 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk165 : ∀ j, 5280 ≤ j → j < 5312 → certify j = false :=
  checkRange 5280 5312 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk166 : ∀ j, 5312 ≤ j → j < 5344 → certify j = false :=
  checkRange 5312 5344 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk167 : ∀ j, 5344 ≤ j → j < 5376 → certify j = false :=
  checkRange 5344 5376 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk168 : ∀ j, 5376 ≤ j → j < 5408 → certify j = false :=
  checkRange 5376 5408 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk169 : ∀ j, 5408 ≤ j → j < 5440 → certify j = false :=
  checkRange 5408 5440 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk170 : ∀ j, 5440 ≤ j → j < 5472 → certify j = false :=
  checkRange 5440 5472 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk171 : ∀ j, 5472 ≤ j → j < 5504 → certify j = false :=
  checkRange 5472 5504 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk172 : ∀ j, 5504 ≤ j → j < 5536 → certify j = false :=
  checkRange 5504 5536 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk173 : ∀ j, 5536 ≤ j → j < 5568 → certify j = false :=
  checkRange 5536 5568 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk174 : ∀ j, 5568 ≤ j → j < 5600 → certify j = false :=
  checkRange 5568 5600 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk175 : ∀ j, 5600 ≤ j → j < 5632 → certify j = false :=
  checkRange 5600 5632 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk176 : ∀ j, 5632 ≤ j → j < 5664 → certify j = false :=
  checkRange 5632 5664 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk177 : ∀ j, 5664 ≤ j → j < 5696 → certify j = false :=
  checkRange 5664 5696 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk178 : ∀ j, 5696 ≤ j → j < 5728 → certify j = false :=
  checkRange 5696 5728 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk179 : ∀ j, 5728 ≤ j → j < 5760 → certify j = false :=
  checkRange 5728 5760 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk180 : ∀ j, 5760 ≤ j → j < 5792 → certify j = false :=
  checkRange 5760 5792 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk181 : ∀ j, 5792 ≤ j → j < 5824 → certify j = false :=
  checkRange 5792 5824 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk182 : ∀ j, 5824 ≤ j → j < 5856 → certify j = false :=
  checkRange 5824 5856 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk183 : ∀ j, 5856 ≤ j → j < 5888 → certify j = false :=
  checkRange 5856 5888 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk184 : ∀ j, 5888 ≤ j → j < 5920 → certify j = false :=
  checkRange 5888 5920 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk185 : ∀ j, 5920 ≤ j → j < 5952 → certify j = false :=
  checkRange 5920 5952 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk186 : ∀ j, 5952 ≤ j → j < 5984 → certify j = false :=
  checkRange 5952 5984 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk187 : ∀ j, 5984 ≤ j → j < 6016 → certify j = false :=
  checkRange 5984 6016 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk188 : ∀ j, 6016 ≤ j → j < 6048 → certify j = false :=
  checkRange 6016 6048 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk189 : ∀ j, 6048 ≤ j → j < 6080 → certify j = false :=
  checkRange 6048 6080 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk190 : ∀ j, 6080 ≤ j → j < 6112 → certify j = false :=
  checkRange 6080 6112 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk191 : ∀ j, 6112 ≤ j → j < 6144 → certify j = false :=
  checkRange 6112 6144 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk192 : ∀ j, 6144 ≤ j → j < 6176 → certify j = false :=
  checkRange 6144 6176 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk193 : ∀ j, 6176 ≤ j → j < 6208 → certify j = false :=
  checkRange 6176 6208 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk194 : ∀ j, 6208 ≤ j → j < 6240 → certify j = false :=
  checkRange 6208 6240 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk195 : ∀ j, 6240 ≤ j → j < 6272 → certify j = false :=
  checkRange 6240 6272 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk196 : ∀ j, 6272 ≤ j → j < 6304 → certify j = false :=
  checkRange 6272 6304 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk197 : ∀ j, 6304 ≤ j → j < 6336 → certify j = false :=
  checkRange 6304 6336 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk198 : ∀ j, 6336 ≤ j → j < 6368 → certify j = false :=
  checkRange 6336 6368 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk199 : ∀ j, 6368 ≤ j → j < 6400 → certify j = false :=
  checkRange 6368 6400 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk200 : ∀ j, 6400 ≤ j → j < 6432 → certify j = false :=
  checkRange 6400 6432 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk201 : ∀ j, 6432 ≤ j → j < 6464 → certify j = false :=
  checkRange 6432 6464 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk202 : ∀ j, 6464 ≤ j → j < 6496 → certify j = false :=
  checkRange 6464 6496 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk203 : ∀ j, 6496 ≤ j → j < 6528 → certify j = false :=
  checkRange 6496 6528 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk204 : ∀ j, 6528 ≤ j → j < 6560 → certify j = false :=
  checkRange 6528 6560 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk205 : ∀ j, 6560 ≤ j → j < 6592 → certify j = false :=
  checkRange 6560 6592 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk206 : ∀ j, 6592 ≤ j → j < 6624 → certify j = false :=
  checkRange 6592 6624 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk207 : ∀ j, 6624 ≤ j → j < 6656 → certify j = false :=
  checkRange 6624 6656 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk208 : ∀ j, 6656 ≤ j → j < 6688 → certify j = false :=
  checkRange 6656 6688 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk209 : ∀ j, 6688 ≤ j → j < 6720 → certify j = false :=
  checkRange 6688 6720 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk210 : ∀ j, 6720 ≤ j → j < 6752 → certify j = false :=
  checkRange 6720 6752 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk211 : ∀ j, 6752 ≤ j → j < 6784 → certify j = false :=
  checkRange 6752 6784 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk212 : ∀ j, 6784 ≤ j → j < 6816 → certify j = false :=
  checkRange 6784 6816 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk213 : ∀ j, 6816 ≤ j → j < 6848 → certify j = false :=
  checkRange 6816 6848 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk214 : ∀ j, 6848 ≤ j → j < 6880 → certify j = false :=
  checkRange 6848 6880 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk215 : ∀ j, 6880 ≤ j → j < 6912 → certify j = false :=
  checkRange 6880 6912 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk216 : ∀ j, 6912 ≤ j → j < 6944 → certify j = false :=
  checkRange 6912 6944 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk217 : ∀ j, 6944 ≤ j → j < 6976 → certify j = false :=
  checkRange 6944 6976 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk218 : ∀ j, 6976 ≤ j → j < 7008 → certify j = false :=
  checkRange 6976 7008 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk219 : ∀ j, 7008 ≤ j → j < 7040 → certify j = false :=
  checkRange 7008 7040 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk220 : ∀ j, 7040 ≤ j → j < 7072 → certify j = false :=
  checkRange 7040 7072 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk221 : ∀ j, 7072 ≤ j → j < 7104 → certify j = false :=
  checkRange 7072 7104 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk222 : ∀ j, 7104 ≤ j → j < 7136 → certify j = false :=
  checkRange 7104 7136 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk223 : ∀ j, 7136 ≤ j → j < 7168 → certify j = false :=
  checkRange 7136 7168 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk224 : ∀ j, 7168 ≤ j → j < 7200 → certify j = false :=
  checkRange 7168 7200 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk225 : ∀ j, 7200 ≤ j → j < 7232 → certify j = false :=
  checkRange 7200 7232 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk226 : ∀ j, 7232 ≤ j → j < 7264 → certify j = false :=
  checkRange 7232 7264 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk227 : ∀ j, 7264 ≤ j → j < 7296 → certify j = false :=
  checkRange 7264 7296 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk228 : ∀ j, 7296 ≤ j → j < 7328 → certify j = false :=
  checkRange 7296 7328 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem certChunk229 : ∀ j, 7328 ≤ j → j < 7359 → certify j = false :=
  checkRange 7328 7359 (by decide +kernel)

private theorem frontierOK : ∀ i < frontierCount, certify i = false := by
  intro i hi
  exact (joinRange (joinRange (joinRange (joinRange (joinRange (joinRange (joinRange certChunk0 (joinRange certChunk1 certChunk2)) (joinRange (joinRange certChunk3 certChunk4) (joinRange certChunk5 certChunk6))) (joinRange (joinRange certChunk7 (joinRange certChunk8 certChunk9)) (joinRange (joinRange certChunk10 certChunk11) (joinRange certChunk12 certChunk13)))) (joinRange (joinRange (joinRange certChunk14 (joinRange certChunk15 certChunk16)) (joinRange (joinRange certChunk17 certChunk18) (joinRange certChunk19 certChunk20))) (joinRange (joinRange certChunk21 (joinRange certChunk22 certChunk23)) (joinRange (joinRange certChunk24 certChunk25) (joinRange certChunk26 certChunk27))))) (joinRange (joinRange (joinRange (joinRange certChunk28 (joinRange certChunk29 certChunk30)) (joinRange (joinRange certChunk31 certChunk32) (joinRange certChunk33 certChunk34))) (joinRange (joinRange certChunk35 (joinRange certChunk36 certChunk37)) (joinRange (joinRange certChunk38 certChunk39) (joinRange certChunk40 certChunk41)))) (joinRange (joinRange (joinRange certChunk42 (joinRange certChunk43 certChunk44)) (joinRange (joinRange certChunk45 certChunk46) (joinRange certChunk47 certChunk48))) (joinRange (joinRange (joinRange certChunk49 certChunk50) (joinRange certChunk51 certChunk52)) (joinRange (joinRange certChunk53 certChunk54) (joinRange certChunk55 certChunk56)))))) (joinRange (joinRange (joinRange (joinRange (joinRange certChunk57 (joinRange certChunk58 certChunk59)) (joinRange (joinRange certChunk60 certChunk61) (joinRange certChunk62 certChunk63))) (joinRange (joinRange certChunk64 (joinRange certChunk65 certChunk66)) (joinRange (joinRange certChunk67 certChunk68) (joinRange certChunk69 certChunk70)))) (joinRange (joinRange (joinRange certChunk71 (joinRange certChunk72 certChunk73)) (joinRange (joinRange certChunk74 certChunk75) (joinRange certChunk76 certChunk77))) (joinRange (joinRange (joinRange certChunk78 certChunk79) (joinRange certChunk80 certChunk81)) (joinRange (joinRange certChunk82 certChunk83) (joinRange certChunk84 certChunk85))))) (joinRange (joinRange (joinRange (joinRange certChunk86 (joinRange certChunk87 certChunk88)) (joinRange (joinRange certChunk89 certChunk90) (joinRange certChunk91 certChunk92))) (joinRange (joinRange certChunk93 (joinRange certChunk94 certChunk95)) (joinRange (joinRange certChunk96 certChunk97) (joinRange certChunk98 certChunk99)))) (joinRange (joinRange (joinRange certChunk100 (joinRange certChunk101 certChunk102)) (joinRange (joinRange certChunk103 certChunk104) (joinRange certChunk105 certChunk106))) (joinRange (joinRange (joinRange certChunk107 certChunk108) (joinRange certChunk109 certChunk110)) (joinRange (joinRange certChunk111 certChunk112) (joinRange certChunk113 certChunk114))))))) (joinRange (joinRange (joinRange (joinRange (joinRange (joinRange certChunk115 (joinRange certChunk116 certChunk117)) (joinRange (joinRange certChunk118 certChunk119) (joinRange certChunk120 certChunk121))) (joinRange (joinRange certChunk122 (joinRange certChunk123 certChunk124)) (joinRange (joinRange certChunk125 certChunk126) (joinRange certChunk127 certChunk128)))) (joinRange (joinRange (joinRange certChunk129 (joinRange certChunk130 certChunk131)) (joinRange (joinRange certChunk132 certChunk133) (joinRange certChunk134 certChunk135))) (joinRange (joinRange certChunk136 (joinRange certChunk137 certChunk138)) (joinRange (joinRange certChunk139 certChunk140) (joinRange certChunk141 certChunk142))))) (joinRange (joinRange (joinRange (joinRange certChunk143 (joinRange certChunk144 certChunk145)) (joinRange (joinRange certChunk146 certChunk147) (joinRange certChunk148 certChunk149))) (joinRange (joinRange certChunk150 (joinRange certChunk151 certChunk152)) (joinRange (joinRange certChunk153 certChunk154) (joinRange certChunk155 certChunk156)))) (joinRange (joinRange (joinRange certChunk157 (joinRange certChunk158 certChunk159)) (joinRange (joinRange certChunk160 certChunk161) (joinRange certChunk162 certChunk163))) (joinRange (joinRange (joinRange certChunk164 certChunk165) (joinRange certChunk166 certChunk167)) (joinRange (joinRange certChunk168 certChunk169) (joinRange certChunk170 certChunk171)))))) (joinRange (joinRange (joinRange (joinRange (joinRange certChunk172 (joinRange certChunk173 certChunk174)) (joinRange (joinRange certChunk175 certChunk176) (joinRange certChunk177 certChunk178))) (joinRange (joinRange certChunk179 (joinRange certChunk180 certChunk181)) (joinRange (joinRange certChunk182 certChunk183) (joinRange certChunk184 certChunk185)))) (joinRange (joinRange (joinRange certChunk186 (joinRange certChunk187 certChunk188)) (joinRange (joinRange certChunk189 certChunk190) (joinRange certChunk191 certChunk192))) (joinRange (joinRange (joinRange certChunk193 certChunk194) (joinRange certChunk195 certChunk196)) (joinRange (joinRange certChunk197 certChunk198) (joinRange certChunk199 certChunk200))))) (joinRange (joinRange (joinRange (joinRange certChunk201 (joinRange certChunk202 certChunk203)) (joinRange (joinRange certChunk204 certChunk205) (joinRange certChunk206 certChunk207))) (joinRange (joinRange certChunk208 (joinRange certChunk209 certChunk210)) (joinRange (joinRange certChunk211 certChunk212) (joinRange certChunk213 certChunk214)))) (joinRange (joinRange (joinRange certChunk215 (joinRange certChunk216 certChunk217)) (joinRange (joinRange certChunk218 certChunk219) (joinRange certChunk220 certChunk221))) (joinRange (joinRange (joinRange certChunk222 certChunk223) (joinRange certChunk224 certChunk225)) (joinRange (joinRange certChunk226 certChunk227) (joinRange certChunk228 certChunk229)))))))) i (Nat.zero_le _) hi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild0 : childPrefix (rootSteps.getD 0 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild1 : childPrefix (rootSteps.getD 1 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild2 : childPrefix (rootSteps.getD 2 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild3 : childPrefix (rootSteps.getD 3 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild4 : childPrefix (rootSteps.getD 4 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild5 : childPrefix (rootSteps.getD 5 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild6 : childPrefix (rootSteps.getD 6 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild7 : childPrefix (rootSteps.getD 7 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild8 : childPrefix (rootSteps.getD 8 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild9 : childPrefix (rootSteps.getD 9 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild10 : childPrefix (rootSteps.getD 10 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild11 : childPrefix (rootSteps.getD 11 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild12 : childPrefix (rootSteps.getD 12 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild13 : childPrefix (rootSteps.getD 13 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild14 : childPrefix (rootSteps.getD 14 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild15 : childPrefix (rootSteps.getD 15 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild16 : childPrefix (rootSteps.getD 16 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild17 : childPrefix (rootSteps.getD 17 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild18 : childPrefix (rootSteps.getD 18 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild19 : childPrefix (rootSteps.getD 19 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild20 : childPrefix (rootSteps.getD 20 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild21 : childPrefix (rootSteps.getD 21 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild22 : childPrefix (rootSteps.getD 22 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild23 : childPrefix (rootSteps.getD 23 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild24 : childPrefix (rootSteps.getD 24 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild25 : childPrefix (rootSteps.getD 25 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild26 : childPrefix (rootSteps.getD 26 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild27 : childPrefix (rootSteps.getD 27 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild28 : childPrefix (rootSteps.getD 28 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild29 : childPrefix (rootSteps.getD 29 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild30 : childPrefix (rootSteps.getD 30 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild31 : childPrefix (rootSteps.getD 31 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild32 : childPrefix (rootSteps.getD 32 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild33 : childPrefix (rootSteps.getD 33 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild34 : childPrefix (rootSteps.getD 34 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild35 : childPrefix (rootSteps.getD 35 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild36 : childPrefix (rootSteps.getD 36 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild37 : childPrefix (rootSteps.getD 37 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild38 : childPrefix (rootSteps.getD 38 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild39 : childPrefix (rootSteps.getD 39 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild40 : childPrefix (rootSteps.getD 40 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild41 : childPrefix (rootSteps.getD 41 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild42 : childPrefix (rootSteps.getD 42 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild43 : childPrefix (rootSteps.getD 43 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild44 : childPrefix (rootSteps.getD 44 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild45 : childPrefix (rootSteps.getD 45 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild46 : childPrefix (rootSteps.getD 46 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild47 : childPrefix (rootSteps.getD 47 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild48 : childPrefix (rootSteps.getD 48 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild49 : childPrefix (rootSteps.getD 49 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild50 : childPrefix (rootSteps.getD 50 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild51 : childPrefix (rootSteps.getD 51 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild52 : childPrefix (rootSteps.getD 52 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild53 : childPrefix (rootSteps.getD 53 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild54 : childPrefix (rootSteps.getD 54 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild55 : childPrefix (rootSteps.getD 55 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild56 : childPrefix (rootSteps.getD 56 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild57 : childPrefix (rootSteps.getD 57 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild58 : childPrefix (rootSteps.getD 58 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild59 : childPrefix (rootSteps.getD 59 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild60 : childPrefix (rootSteps.getD 60 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild61 : childPrefix (rootSteps.getD 61 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild62 : childPrefix (rootSteps.getD 62 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild63 : childPrefix (rootSteps.getD 63 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild64 : childPrefix (rootSteps.getD 64 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild65 : childPrefix (rootSteps.getD 65 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild66 : childPrefix (rootSteps.getD 66 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild67 : childPrefix (rootSteps.getD 67 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild68 : childPrefix (rootSteps.getD 68 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild69 : childPrefix (rootSteps.getD 69 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild70 : childPrefix (rootSteps.getD 70 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild71 : childPrefix (rootSteps.getD 71 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild72 : childPrefix (rootSteps.getD 72 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild73 : childPrefix (rootSteps.getD 73 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild74 : childPrefix (rootSteps.getD 74 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild75 : childPrefix (rootSteps.getD 75 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild76 : childPrefix (rootSteps.getD 76 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild77 : childPrefix (rootSteps.getD 77 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild78 : childPrefix (rootSteps.getD 78 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild79 : childPrefix (rootSteps.getD 79 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild80 : childPrefix (rootSteps.getD 80 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild81 : childPrefix (rootSteps.getD 81 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild82 : childPrefix (rootSteps.getD 82 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild83 : childPrefix (rootSteps.getD 83 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild84 : childPrefix (rootSteps.getD 84 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild85 : childPrefix (rootSteps.getD 85 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild86 : childPrefix (rootSteps.getD 86 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild87 : childPrefix (rootSteps.getD 87 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild88 : childPrefix (rootSteps.getD 88 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild89 : childPrefix (rootSteps.getD 89 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild90 : childPrefix (rootSteps.getD 90 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild91 : childPrefix (rootSteps.getD 91 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild92 : childPrefix (rootSteps.getD 92 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild93 : childPrefix (rootSteps.getD 93 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild94 : childPrefix (rootSteps.getD 94 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild95 : childPrefix (rootSteps.getD 95 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild96 : childPrefix (rootSteps.getD 96 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild97 : childPrefix (rootSteps.getD 97 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild98 : childPrefix (rootSteps.getD 98 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild99 : childPrefix (rootSteps.getD 99 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild100 : childPrefix (rootSteps.getD 100 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild101 : childPrefix (rootSteps.getD 101 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild102 : childPrefix (rootSteps.getD 102 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild103 : childPrefix (rootSteps.getD 103 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild104 : childPrefix (rootSteps.getD 104 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild105 : childPrefix (rootSteps.getD 105 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild106 : childPrefix (rootSteps.getD 106 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild107 : childPrefix (rootSteps.getD 107 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild108 : childPrefix (rootSteps.getD 108 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild109 : childPrefix (rootSteps.getD 109 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild110 : childPrefix (rootSteps.getD 110 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild111 : childPrefix (rootSteps.getD 111 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild112 : childPrefix (rootSteps.getD 112 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild113 : childPrefix (rootSteps.getD 113 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild114 : childPrefix (rootSteps.getD 114 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild115 : childPrefix (rootSteps.getD 115 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild116 : childPrefix (rootSteps.getD 116 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild117 : childPrefix (rootSteps.getD 117 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild118 : childPrefix (rootSteps.getD 118 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild119 : childPrefix (rootSteps.getD 119 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild120 : childPrefix (rootSteps.getD 120 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild121 : childPrefix (rootSteps.getD 121 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild122 : childPrefix (rootSteps.getD 122 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild123 : childPrefix (rootSteps.getD 123 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild124 : childPrefix (rootSteps.getD 124 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild125 : childPrefix (rootSteps.getD 125 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild126 : childPrefix (rootSteps.getD 126 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild127 : childPrefix (rootSteps.getD 127 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild128 : childPrefix (rootSteps.getD 128 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild129 : childPrefix (rootSteps.getD 129 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild130 : childPrefix (rootSteps.getD 130 []) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem prefixChild131 : childPrefix (rootSteps.getD 131 []) = false := by decide +kernel

set_option maxHeartbeats 5000000 in
private theorem prefixFalse : prefixSearch dom_63 (maskP testPairs.length) 6 cutLeaf 3 searchRoots = false :=
  prefix_of_children (by
  intro i hi
  interval_cases i
  · exact prefixChild0
  · exact prefixChild1
  · exact prefixChild2
  · exact prefixChild3
  · exact prefixChild4
  · exact prefixChild5
  · exact prefixChild6
  · exact prefixChild7
  · exact prefixChild8
  · exact prefixChild9
  · exact prefixChild10
  · exact prefixChild11
  · exact prefixChild12
  · exact prefixChild13
  · exact prefixChild14
  · exact prefixChild15
  · exact prefixChild16
  · exact prefixChild17
  · exact prefixChild18
  · exact prefixChild19
  · exact prefixChild20
  · exact prefixChild21
  · exact prefixChild22
  · exact prefixChild23
  · exact prefixChild24
  · exact prefixChild25
  · exact prefixChild26
  · exact prefixChild27
  · exact prefixChild28
  · exact prefixChild29
  · exact prefixChild30
  · exact prefixChild31
  · exact prefixChild32
  · exact prefixChild33
  · exact prefixChild34
  · exact prefixChild35
  · exact prefixChild36
  · exact prefixChild37
  · exact prefixChild38
  · exact prefixChild39
  · exact prefixChild40
  · exact prefixChild41
  · exact prefixChild42
  · exact prefixChild43
  · exact prefixChild44
  · exact prefixChild45
  · exact prefixChild46
  · exact prefixChild47
  · exact prefixChild48
  · exact prefixChild49
  · exact prefixChild50
  · exact prefixChild51
  · exact prefixChild52
  · exact prefixChild53
  · exact prefixChild54
  · exact prefixChild55
  · exact prefixChild56
  · exact prefixChild57
  · exact prefixChild58
  · exact prefixChild59
  · exact prefixChild60
  · exact prefixChild61
  · exact prefixChild62
  · exact prefixChild63
  · exact prefixChild64
  · exact prefixChild65
  · exact prefixChild66
  · exact prefixChild67
  · exact prefixChild68
  · exact prefixChild69
  · exact prefixChild70
  · exact prefixChild71
  · exact prefixChild72
  · exact prefixChild73
  · exact prefixChild74
  · exact prefixChild75
  · exact prefixChild76
  · exact prefixChild77
  · exact prefixChild78
  · exact prefixChild79
  · exact prefixChild80
  · exact prefixChild81
  · exact prefixChild82
  · exact prefixChild83
  · exact prefixChild84
  · exact prefixChild85
  · exact prefixChild86
  · exact prefixChild87
  · exact prefixChild88
  · exact prefixChild89
  · exact prefixChild90
  · exact prefixChild91
  · exact prefixChild92
  · exact prefixChild93
  · exact prefixChild94
  · exact prefixChild95
  · exact prefixChild96
  · exact prefixChild97
  · exact prefixChild98
  · exact prefixChild99
  · exact prefixChild100
  · exact prefixChild101
  · exact prefixChild102
  · exact prefixChild103
  · exact prefixChild104
  · exact prefixChild105
  · exact prefixChild106
  · exact prefixChild107
  · exact prefixChild108
  · exact prefixChild109
  · exact prefixChild110
  · exact prefixChild111
  · exact prefixChild112
  · exact prefixChild113
  · exact prefixChild114
  · exact prefixChild115
  · exact prefixChild116
  · exact prefixChild117
  · exact prefixChild118
  · exact prefixChild119
  · exact prefixChild120
  · exact prefixChild121
  · exact prefixChild122
  · exact prefixChild123
  · exact prefixChild124
  · exact prefixChild125
  · exact prefixChild126
  · exact prefixChild127
  · exact prefixChild128
  · exact prefixChild129
  · exact prefixChild130
  · exact prefixChild131
)

private theorem no9 : ¬ RunD dom_63 (targetTable &&& dom_63) 9 inputWires :=
  prefixNoRun frontierOK prefixFalse


private theorem lowerFromNoRuns6 (T bound : Nat) (pairs : List (Nat × Nat))
    (nonconstant : ¬ IsConst dom_63 T)
    (pairsCorrect : pairs.all (fun p => dom_63.testBit p.1 && dom_63.testBit p.2 &&
       !(T &&& dom_63).testBit p.1 && (T &&& dom_63).testBit p.2) = true)
    (requiresAll : ∀ zs ∈ inputWires.sublists, zs ≠ inputWires →
      unorientedCov pairs zs = false)
    (exhausted : ∀ k, 5 ≤ k → k ≤ bound →
      ¬ RunD dom_63 (T &&& dom_63) k inputWires) :
    Lower dom_63 roots_63 T (bound + 1) := by
  intro p bank reach value
  by_contra! small
  obtain ⟨k, ws, hk, unique, subset, run⟩ :=
    reach_to_run (by decide +kernel : dom_63 &&& mask256 = dom_63) nonconstant reach value
  have hperm : ∃ zs, zs.Sublist inputWires ∧ ws.Perm zs := by
    refine ⟨inputWires.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup unique
      (List.Nodup.filter _ (by decide +kernel : inputWires.Nodup))).2 ?_
    intro x
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨subset x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, sub, perm⟩ := hperm
  have run' := Run.perm perm run
  by_cases full : zs = inputWires
  · subst zs
    have allInputs := run_len run'
    change 6 ≤ k + 1 at allInputs
    exact exhausted k (by omega) (by omega) run'
  · have actual := unorientedCov_ok (by decide) pairs pairsCorrect run'
    rw [requiresAll zs (List.mem_sublists.mpr sub) full] at actual
    contradiction
theorem lower : ∀ t : Nat, HasCircuitSize 6 targetFunction t → 10 ≤ t := by
  have nonconstant : ¬ IsConst dom_63 targetTable := by unfold IsConst; decide
  apply lower_to_circuit6 targetFunction targetTable 10 tableCorrect nonconstant
  refine lowerFromNoRuns6 targetTable 9 testPairs nonconstant pairCorrect properExcluded ?_
  intro k hmin hmax
  have bypass (r : Nat) (h : liveSearch dom_63 (targetTable &&& dom_63) (maskP testPairs.length) r
      (inputWires.map (decorated testPairs)) = false) :
      ¬ RunD dom_63 (targetTable &&& dom_63) r inputWires := by
    intro run
    have htrue := liveSearch_complete (by decide +kernel) testPairs pairCorrect r inputWires run
    rw [h] at htrue
    contradiction
  interval_cases k
  · exact bypass _ no5
  · exact bypass _ no6
  · exact bypass _ no7
  · exact bypass _ no8
  · exact no9


end PEqualNP.Outside.V_meta_75807__k10

theorem PEqualNP.Outside.V_meta_75807__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16755827684168738944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16755827684168738944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_75807__k10.upper, PEqualNP.Outside.V_meta_75807__k10.lower⟩
