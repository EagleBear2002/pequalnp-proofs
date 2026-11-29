import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_82763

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

def dom_63 : Nat := 0x7fff0000ffff0000
def goal_63 : Nat := 16908985291306485888
def roots_63 : List Nat :=
  [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def decorated (pairs : List (Nat × Nat)) (w : Nat) : Nat × Nat × Nat :=
  (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)

def liveSearch (dm target mp : Nat) : Nat → List (Nat × Nat × Nat) → Bool
  | 0, ws => ws.any fun w => w.1 == target
  | s + 1, ws =>
      decide (ws.length ≤ s + 2) && coversD mp (s + 1) ws &&
        nextD_decor dm mp (s + 2 - ws.length) ws
          (fun next => liveSearch dm target mp s next)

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

def pairs : List (Nat × Nat) := [(20, 21), (25, 27), (26, 30), (49, 57), (19, 51), (58, 51), (49, 53), (60, 62),
  (26, 27), (54, 21), (25, 21), (22, 30), (60, 57), (25, 57), (54, 55), (58, 30),
  (19, 23), (60, 21), (49, 51), (54, 30), (56, 57), (25, 29), (28, 29), (28, 30),
  (54, 51), (58, 27), (58, 57), (19, 21), (19, 27), (49, 21), (50, 51), (54, 62),
  (58, 62), (60, 30)]
def inputWires : List Nat := roots_63.map (· &&& dom_63)
def target : Nat := goal_63 &&& dom_63
def inputDecor := inputWires.map (decorated pairs)

private theorem goodPairs :
    pairs.all (fun p => dom_63.testBit p.1 && dom_63.testBit p.2 &&
      !target.testBit p.1 && target.testBit p.2) = true := by decide +kernel

private theorem noProper :
    ∀ zs ∈ inputWires.sublists, zs ≠ inputWires → unorientedCov pairs zs = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem no4 :
    liveSearch dom_63 target (maskP pairs.length) 4 inputDecor = false := by rw [← fastLive_eq]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem no5 :
    liveSearch dom_63 target (maskP pairs.length) 5 inputDecor = false := by rw [← fastLive_eq]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem no6 :
    liveSearch dom_63 target (maskP pairs.length) 6 inputDecor = false := by rw [← fastLive_eq]; decide +kernel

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
private theorem groupFalse {α : Type} (xs : List α) (f : α → Bool) (start count : Nat)
    (head : ((xs.drop start).take count).any f = false)
    (tail : (xs.drop (start + count)).any f = false) : (xs.drop start).any f = false := by
  calc
    (xs.drop start).any f = (((xs.drop start).take count) ++ ((xs.drop start).drop count)).any f :=
      congrArg (fun l => l.any f) (List.take_append_drop count (xs.drop start)).symm
    _ = false := by simpa only [List.any_append, head, Bool.false_or, List.drop_drop] using tail

private theorem groupStart {α : Type} (xs : List α) (f : α → Bool)
    (closed : (xs.drop 0).any f = false) : xs.any f = false := by
  cases xs <;> exact closed

private def pinRootSteps : List (List (Nat × Nat × Nat)) :=
  nextList dom_63 (maskP pairs.length) (8 - inputDecor.length) inputDecor

private theorem pinRootSteps_len : pinRootSteps.length = 90 := by decide +kernel

private noncomputable def pinChildCheck (ws : List (Nat × Nat × Nat)) : Bool :=
  fastLive dom_63 target (maskP pairs.length) 6 ws

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem pin7_of_children (hstep : pinRootSteps.any pinChildCheck = false) :
    liveSearch dom_63 target (maskP pairs.length) 7 inputDecor = false := by
  change (decide (inputDecor.length ≤ 8) && coversD (maskP pairs.length) 7 inputDecor &&
      nextD_decor dom_63 (maskP pairs.length) (8 - inputDecor.length) inputDecor
        (liveSearch dom_63 target (maskP pairs.length) 6)) = false
  have childEq : liveSearch dom_63 target (maskP pairs.length) 6 = pinChildCheck := by
    funext ws
    exact (fastLive_eq dom_63 target (maskP pairs.length) 6 ws).symm
  rw [childEq, ← nextList_any]
  change (_ && pinRootSteps.any pinChildCheck) = false
  rw [hstep, Bool.and_false]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partPin0 : ((pinRootSteps.drop 0).take 5).any pinChildCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partPin1 : ((pinRootSteps.drop 5).take 5).any pinChildCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partPin2 : ((pinRootSteps.drop 10).take 5).any pinChildCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partPin3 : ((pinRootSteps.drop 15).take 5).any pinChildCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partPin4 : ((pinRootSteps.drop 20).take 5).any pinChildCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partPin5 : ((pinRootSteps.drop 25).take 5).any pinChildCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partPin6 : ((pinRootSteps.drop 30).take 5).any pinChildCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partPin7 : ((pinRootSteps.drop 35).take 5).any pinChildCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partPin8 : ((pinRootSteps.drop 40).take 5).any pinChildCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partPin9 : ((pinRootSteps.drop 45).take 5).any pinChildCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partPin10 : ((pinRootSteps.drop 50).take 5).any pinChildCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partPin11 : ((pinRootSteps.drop 55).take 5).any pinChildCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partPin12 : ((pinRootSteps.drop 60).take 5).any pinChildCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partPin13 : ((pinRootSteps.drop 65).take 5).any pinChildCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partPin14 : ((pinRootSteps.drop 70).take 5).any pinChildCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partPin15 : ((pinRootSteps.drop 75).take 5).any pinChildCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partPin16 : ((pinRootSteps.drop 80).take 5).any pinChildCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partPin17 : ((pinRootSteps.drop 85).take 5).any pinChildCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem tailPin18 : (pinRootSteps.drop 90).any pinChildCheck = false := by
  decide +kernel

private theorem tailPin17 : (pinRootSteps.drop 85).any pinChildCheck = false :=
  groupFalse pinRootSteps pinChildCheck 85 5 partPin17 tailPin18

private theorem tailPin16 : (pinRootSteps.drop 80).any pinChildCheck = false :=
  groupFalse pinRootSteps pinChildCheck 80 5 partPin16 tailPin17

private theorem tailPin15 : (pinRootSteps.drop 75).any pinChildCheck = false :=
  groupFalse pinRootSteps pinChildCheck 75 5 partPin15 tailPin16

private theorem tailPin14 : (pinRootSteps.drop 70).any pinChildCheck = false :=
  groupFalse pinRootSteps pinChildCheck 70 5 partPin14 tailPin15

private theorem tailPin13 : (pinRootSteps.drop 65).any pinChildCheck = false :=
  groupFalse pinRootSteps pinChildCheck 65 5 partPin13 tailPin14

private theorem tailPin12 : (pinRootSteps.drop 60).any pinChildCheck = false :=
  groupFalse pinRootSteps pinChildCheck 60 5 partPin12 tailPin13

private theorem tailPin11 : (pinRootSteps.drop 55).any pinChildCheck = false :=
  groupFalse pinRootSteps pinChildCheck 55 5 partPin11 tailPin12

private theorem tailPin10 : (pinRootSteps.drop 50).any pinChildCheck = false :=
  groupFalse pinRootSteps pinChildCheck 50 5 partPin10 tailPin11

private theorem tailPin9 : (pinRootSteps.drop 45).any pinChildCheck = false :=
  groupFalse pinRootSteps pinChildCheck 45 5 partPin9 tailPin10

private theorem tailPin8 : (pinRootSteps.drop 40).any pinChildCheck = false :=
  groupFalse pinRootSteps pinChildCheck 40 5 partPin8 tailPin9

private theorem tailPin7 : (pinRootSteps.drop 35).any pinChildCheck = false :=
  groupFalse pinRootSteps pinChildCheck 35 5 partPin7 tailPin8

private theorem tailPin6 : (pinRootSteps.drop 30).any pinChildCheck = false :=
  groupFalse pinRootSteps pinChildCheck 30 5 partPin6 tailPin7

private theorem tailPin5 : (pinRootSteps.drop 25).any pinChildCheck = false :=
  groupFalse pinRootSteps pinChildCheck 25 5 partPin5 tailPin6

private theorem tailPin4 : (pinRootSteps.drop 20).any pinChildCheck = false :=
  groupFalse pinRootSteps pinChildCheck 20 5 partPin4 tailPin5

private theorem tailPin3 : (pinRootSteps.drop 15).any pinChildCheck = false :=
  groupFalse pinRootSteps pinChildCheck 15 5 partPin3 tailPin4

private theorem tailPin2 : (pinRootSteps.drop 10).any pinChildCheck = false :=
  groupFalse pinRootSteps pinChildCheck 10 5 partPin2 tailPin3

private theorem tailPin1 : (pinRootSteps.drop 5).any pinChildCheck = false :=
  groupFalse pinRootSteps pinChildCheck 5 5 partPin1 tailPin2

private theorem tailPin0 : (pinRootSteps.drop 0).any pinChildCheck = false :=
  groupFalse pinRootSteps pinChildCheck 0 5 partPin0 tailPin1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem allPin : pinRootSteps.any pinChildCheck = false :=
  groupStart pinRootSteps pinChildCheck tailPin0

private theorem no7 :
    liveSearch dom_63 target (maskP pairs.length) 7 inputDecor = false :=
  pin7_of_children allPin

private theorem noFull (s : Nat) (hs : s ≤ 7)
    (h : RunD dom_63 target s inputWires) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h
    change 5 ≤ s + 1 at hl
    omega
  have hsearch := liveSearch_complete (dm := dom_63) (T := goal_63)
    (by decide) pairs goodPairs s inputWires h
  change liveSearch dom_63 target (maskP pairs.length) s inputDecor = true at hsearch
  interval_cases s <;> simp [no4, no5, no6, no7] at hsearch

theorem noCircuit : Lower dom_63 roots_63 goal_63 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h
    rw [(isConstB_iff _ _).2 h] at h0
    contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ :=
    reach_to_run (by decide +kernel : dom_63 &&& mask256 = dom_63) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist inputWires ∧ ws.Perm zs := by
    refine ⟨inputWires.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd
      (List.Nodup.filter _ (by decide +kernel : inputWires.Nodup))).2 ?_
    intro x
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = inputWires
  · subst zs
    exact noFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (d := dom_63) (T := goal_63)
      (by decide) pairs goodPairs hrun'
    have hbad := noProper zs (List.mem_sublists.mpr hsub) heq
    rw [hcov] at hbad
    contradiction
def skipCost (low : Nat) (bank : List Nat) (wire : Nat) : Nat :=
  if availB low bank wire then 1 else 0

inductive ProjectionRun (low wide target : Nat) : Nat → Nat → List Nat → Prop where
  | done : ProjectionRun low wide target 0 0 [target]
  | perm {s skips xs ys} (eq : xs.Perm ys) :
      ProjectionRun low wide target s skips xs →
      ProjectionRun low wide target s skips ys
  | one {s skips a r} (save : Bool)
      (h0 : negD wide a ≠ 0) (hd : negD wide a ≠ wide)
      (hm : negD wide a ∉ (a :: r)) :
      ProjectionRun low wide target s skips (negD wide a :: kept save a r) →
      ProjectionRun low wide target (s + 1) (skips + skipCost low (a :: r) (negD wide a))
        (a :: r)
  | two {s skips a b r} (conj ka kb : Bool)
      (h0 : (if conj then andD wide a b else orD wide a b) ≠ 0)
      (hd : (if conj then andD wide a b else orD wide a b) ≠ wide)
      (hm : (if conj then andD wide a b else orD wide a b) ∉ (a :: b :: r)) :
      ProjectionRun low wide target s skips
        ((if conj then andD wide a b else orD wide a b) :: kept ka a (kept kb b r)) →
      ProjectionRun low wide target (s + 1)
        (skips + skipCost low (a :: b :: r) (if conj then andD wide a b else orD wide a b))
        (a :: b :: r)

theorem Run.countProjection {wide target s ws} (h : RunD wide target s ws) (low : Nat) :
    ∃ skips, ProjectionRun low wide target s skips ws := by
  induction h using Run.fold with
  | done => exact ⟨0, .done⟩
  | perm eq _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k, hk.perm eq⟩
  | one save h0 hd hm _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨_, hk.one save h0 hd hm⟩
  | two conj ka kb h0 hd hm _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨_, hk.two conj ka kb h0 hd hm⟩

theorem ProjectionRun.toRun {low wide target s skips ws}
    (h : ProjectionRun low wide target s skips ws) : RunD wide target s ws := by
  induction h with
  | done => exact Run.done
  | perm eq _ ih => exact Run.perm eq ih
  | one save h0 hd hm _ ih => exact Run.one save h0 hd hm ih
  | two conj ka kb h0 hd hm _ ih => exact Run.two conj ka kb h0 hd hm ih

private theorem avail_from_live {d w : Nat} {old bank : List Nat}
    (hs : ∀ x ∈ old, Avail d bank x) (hw : Avail d old w) : Avail d bank w := by
  rcases hw with hc | ⟨x, hx, heq⟩
  · exact Or.inl hc
  · exact avail_of_eq heq (hs x hx)

private theorem kept_subset {x : Nat} {tail old : List Nat} (save : Bool)
    (hx : x ∈ old) (ht : tail ⊆ old) : kept save x tail ⊆ old := by
  intro w hw
  rcases (mem_kept save x w tail).mp hw with ⟨_, rfl⟩ | hw
  · exact hx
  · exact ht hw

private theorem projectedStep {d p w z : Nat} {roots bank old tail : List Nat}
    (hp : NatReach d roots p bank) (hs : ∀ x ∈ old, Avail d bank x)
    (keeps : tail ⊆ old) (heq : w &&& d = z &&& d)
    (step : NatReach d roots (p + 1) (z :: bank)) :
    ∃ q next, NatReach d roots q next ∧ (∀ x ∈ w :: tail, Avail d next x) ∧
      q + skipCost d old w = p + 1 := by
  cases skip : availB d old w with
  | false =>
      refine ⟨p + 1, z :: bank, step, ?_, by simp [skipCost, skip]⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr ⟨z, List.mem_cons_self, heq.symm⟩
      · exact avail_cons _ _ (hs x (keeps hx))
  | true =>
      refine ⟨p, bank, hp, ?_, by simp [skipCost, skip]⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact avail_from_live hs ((availB_iff _ _ _).mp skip)
      · exact hs x (keeps hx)

theorem ProjectionRun.contract {low wide target s skips ws}
    (h : ProjectionRun low wide target s skips ws)
    (hmask : low &&& mask256 = low) (hsub : low &&& wide = low)
    {roots p bank} (hp : NatReach low roots p bank) (hs : ∀ w ∈ ws, Avail low bank w) :
    ∃ q next, NatReach low roots q next ∧ Avail low next target ∧ q + skips = p + s := by
  induction h generalizing p bank with
  | done => exact ⟨p, bank, hp, hs target (by simp), rfl⟩
  | perm eq _ ih => exact ih hp (fun w hw => hs w (eq.mem_iff.mp hw))
  | @one s skips a r save _ _ _ _ ih =>
      have ha := hs a List.mem_cons_self
      have heq : negD wide a &&& low = negD low a &&& low := by
        rw [negD_and_sub hmask hsub]
        simp [negD]
      have step : NatReach low roots (p + 1) (negD low a :: bank) :=
        Or.inl ⟨bank, a, rfl, hp, ha⟩
      have keeps : kept save a r ⊆ a :: r :=
        kept_subset save List.mem_cons_self (fun _ hw => List.mem_cons_of_mem _ hw)
      obtain ⟨p', bank', hr, hav, cost⟩ := projectedStep hp hs keeps heq step
      obtain ⟨q, next, hq, ht, eq⟩ := ih hr hav
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s skips a b r conj ka kb _ _ _ _ ih =>
      have ha := hs a List.mem_cons_self
      have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
      have heq : (if conj then andD wide a b else orD wide a b) &&& low =
          binD low (!conj) a b &&& low := by
        cases conj
        · simpa [binD, orD, Nat.and_assoc, Nat.and_self] using orD_and_sub hsub a b
        · simpa [binD, andD, Nat.and_assoc, Nat.and_self] using andD_and_sub hsub a b
      have step : NatReach low roots (p + 1) (binD low (!conj) a b :: bank) :=
        Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have keeps : kept ka a (kept kb b r) ⊆ a :: b :: r :=
        kept_subset ka List.mem_cons_self
          (kept_subset kb (List.mem_cons_of_mem _ List.mem_cons_self)
            (fun _ hw => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨p', bank', hr, hav, cost⟩ := projectedStep hp hs keeps heq step
      obtain ⟨q, next, hq, ht, eq⟩ := ih hr hav
      exact ⟨q, next, hq, ht, by omega⟩

theorem ProjectionRun.skipBound {low wide target s skips ws roots floor}
    (h : ProjectionRun low wide target s skips ws)
    (hmask : low &&& mask256 = low) (hsub : low &&& wide = low)
    (lower : Lower low roots target floor) (hs : ∀ w ∈ ws, Avail low roots w) :
    floor + skips ≤ s := by
  obtain ⟨q, next, hq, ht, eq⟩ := h.contract hmask hsub (p := 0) rfl hs
  have := lower q next hq ht
  omega

theorem ProjectionRun.atMostOneSkip {low wide target s skips ws roots}
    (h : ProjectionRun low wide target s skips ws) (size : s ≤ 9)
    (hmask : low &&& mask256 = low) (hsub : low &&& wide = low)
    (lower : Lower low roots target 8) (hs : ∀ w ∈ ws, Avail low roots w) :
    skips ≤ 1 := by
  have := h.skipBound hmask hsub lower hs
  omega

private theorem skipCost_perm {low : Nat} {old ws : List Nat} (p : old.Perm ws) (z : Nat) :
    skipCost low old z = skipCost low ws z := by
  have h : availB low old z = availB low ws z := by
    apply Bool.eq_iff_iff.mpr
    simp only [availB_iff, Avail, p.mem_iff]
  simp [skipCost, h]

private theorem unaryMove {dm y a rest s ws} {save : Bool} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm)
    (hm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest)) :
    ∃ next, (negD dm a :: kept save a rest).Perm next ∧ next.headD 0 = negD dm a ∧
      ∀ f : List Nat → Bool, f next = true →
        nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.mp List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  refine ⟨negD dm a :: kept save a (ws.erase a), (keep_perm pr save a).cons _, rfl, ?_⟩
  intro f hf
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have slack : 1 ≤ s + 2 - ws.length := by
    cases save <;> simp [kept] at hh <;> omega
  have hmem : negD dm a ∉ ws := fun hw => hm (p.mem_iff.mpr hw)
  apply List.any_eq_true.mpr ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]
  left
  rw [Bool.and_eq_true]
  refine ⟨decide_eq_true slack, ?_⟩
  simp only [bne_iff_ne.mpr h0, bne_iff_ne.mpr hd,
    show ws.contains (negD dm a) = false by simp [hmem], Bool.not_false, Bool.true_and]
  cases save with
  | false => simp [kept] at hf; simp [hf]
  | true => simp [kept] at hf hh; simp [hf, show 2 ≤ s + 2 - ws.length by omega]

private theorem binaryMoveSorted {dm y a b rest s ws} {conj ka kb : Bool} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest))) :
    let z := if conj then andD dm a b else orD dm a b
    ∃ next, (z :: kept ka a (kept kb b rest)).Perm next ∧ next.headD 0 = z ∧
      ∀ f : List Nat → Bool, f next = true →
        nextD dm (s + 2 - ws.length) ws f = true := by
  intro z
  have ha := p.mem_iff.mp List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.mp List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  refine ⟨z :: kept ka a (kept kb b ((ws.erase a).erase b)),
    (keep_perm (keep_perm pr kb b) ka a).cons _, rfl, ?_⟩
  intro f hf
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hmem : z ∉ ws := fun hw => hm (p.mem_iff.mpr hw)
  apply List.any_eq_true.mpr ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]
  right
  apply List.any_eq_true.mpr ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]
  refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.mpr ⟨conj, by cases conj <;> simp, ?_⟩
  change (z != 0 && z != dm && !(ws.contains z) && _) = true
  simp only [bne_iff_ne.mpr (show z ≠ 0 from h0), bne_iff_ne.mpr (show z ≠ dm from hd),
    show ws.contains z = false by simp [hmem], Bool.not_false, Bool.true_and]
  dsimp only [z] at hf
  cases ka <;> cases kb <;> simp [kept] at hf hh
  · simp [hf]
  · simp [hf, show 1 ≤ s + 2 - ws.length by omega]
  · simp [hf, show 1 ≤ s + 2 - ws.length by omega]
  · simp [hf, show 2 ≤ s + 2 - ws.length by omega]

private theorem binaryMove {dm y a b rest s ws} {conj ka kb : Bool}
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest))) :
    let z := if conj then andD dm a b else orD dm a b
    ∃ next, (z :: kept ka a (kept kb b rest)).Perm next ∧ next.headD 0 = z ∧
      ∀ f : List Nat → Bool, f next = true →
        nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact binaryMoveSorted hab p h0 hd hm h
  · intro z
    have eq : (if conj then andD dm a b else orD dm a b) =
        (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← eq]
      exact fun hw => hm ((List.Perm.swap _ _ _).mem_iff.mp hw)
    have hswap : (kept ka a (kept kb b rest)).Perm (kept kb b (kept ka a rest)) := by
      cases ka <;> cases kb <;> simp [kept]
      exact List.Perm.swap _ _ _
    have hp : (z :: kept ka a (kept kb b rest)).Perm
        ((if conj then andD dm b a else orD dm b a) :: kept kb b (kept ka a rest)) := by
      rw [← eq]
      exact hswap.cons z
    obtain ⟨next, hnext, hhead, hstep⟩ := binaryMoveSorted (ka := kb) (kb := ka) hba
      ((List.Perm.swap _ _ _).trans p) (eq ▸ h0) (eq ▸ hd) hm' (Run.perm hp h)
    exact ⟨next, hp.trans hnext, hhead.trans eq.symm, hstep⟩

def weightedSearch (low dm target mp : Nat) : Nat → Nat → List (Nat × Nat × Nat) → Bool
  | 0, _, ws => ws.any fun w => w.1 == target
  | s + 1, budget, ws =>
      decide (ws.length ≤ s + 2) && coversD mp (s + 1) ws &&
        nextD_decor dm mp (s + 2 - ws.length) ws fun next =>
          let skips := skipCost low (ws.map (·.1)) (next.headD (0, 0, 0)).1
          decide (skips ≤ budget) && weightedSearch low dm target mp s (budget - skips) next

private theorem weightedStep {low dm target s budget : Nat} {wires : List Nat}
    (hd : dm &&& mask256 = dm) (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(target &&& dm).testBit p.1 && (target &&& dm).testBit p.2) = true)
    (run : RunD dm (target &&& dm) (s + 1) wires)
    (nextTrue : nextD dm (s + 2 - wires.length) wires (fun next =>
      let cost := skipCost low wires (next.headD 0)
      decide (cost ≤ budget) &&
        weightedSearch low dm (target &&& dm) (maskP pairs.length) s (budget - cost)
          (next.map (decorated pairs))) = true) :
    weightedSearch low dm (target &&& dm) (maskP pairs.length) (s + 1) budget
      (wires.map (decorated pairs)) = true := by
  have hleft : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    have h := List.all_eq_true.mp hpairs p hp
    simp only [Bool.and_eq_true] at h
    exact h.1.1.1
  have hright : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    have h := List.all_eq_true.mp hpairs p hp
    simp only [Bool.and_eq_true] at h
    exact h.1.1.2
  have bank (xs : List Nat) : (xs.map (decorated pairs)).map (·.1) = xs := by
    simp [List.map_map, Function.comp_def, decorated]
  have head (xs : List Nat) : ((xs.map (decorated pairs)).headD (0, 0, 0)).1 = xs.headD 0 := by
    cases xs <;> rfl
  simp only [weightedSearch, List.length_map, Bool.and_eq_true]
  refine ⟨⟨decide_eq_true (run_len run), ?_⟩, ?_⟩
  · unfold decorated
    rw [coversD_eq, coversP_ok hd pairs hpairs run]
  · have eq (g : List (Nat × Nat × Nat) → Bool) :
        nextD_decor dm (maskP pairs.length) (s + 2 - wires.length)
          (wires.map (decorated pairs)) g =
        nextD dm (s + 2 - wires.length) wires (fun xs => g (xs.map (decorated pairs))) :=
      nextD_decor_eq hd pairs hleft hright _ _ g
    rw [eq]
    simpa only [bank, head] using nextTrue

theorem weightedSearch_complete {low wide target : Nat}
    (hd : wide &&& mask256 = wide) (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => wide.testBit p.1 && wide.testBit p.2 &&
      !(target &&& wide).testBit p.1 && (target &&& wide).testBit p.2) = true)
    {s skips ws} (h : ProjectionRun low wide (target &&& wide) s skips ws) :
    ∀ {ys budget}, ws.Perm ys → skips ≤ budget →
      weightedSearch low wide (target &&& wide) (maskP pairs.length) s budget
        (ys.map (decorated pairs)) = true := by
  induction h with
  | done =>
      intro ys budget p _
      rw [List.perm_singleton.mp p.symm]
      simp [weightedSearch, decorated]
  | perm p _ ih => exact fun q hb => ih (p.trans q) hb
  | @one s skips a r save h0 hdm hm tail ih =>
      intro ys budget p hb
      obtain ⟨next, hperm, hhead, hnext⟩ := unaryMove p h0 hdm hm tail.toRun
      have hcost := skipCost_perm (low := low) p (negD wide a)
      have within : skipCost low ys (negD wide a) ≤ budget := by omega
      have recur := ih hperm (budget := budget - skipCost low ys (negD wide a)) (by omega)
      apply weightedStep hd pairs hpairs (Run.perm p (Run.one save h0 hdm hm tail.toRun))
      apply hnext
      change (decide (skipCost low ys (next.headD 0) ≤ budget) && _) = true
      rw [hhead]
      simp [within, recur]
  | @two s skips a b r conj ka kb h0 hdm hm tail ih =>
      intro ys budget p hb
      obtain ⟨next, hperm, hhead, hnext⟩ := binaryMove p h0 hdm hm tail.toRun
      let z := if conj then andD wide a b else orD wide a b
      have hcost := skipCost_perm (low := low) p z
      have hb' : skips + skipCost low (a :: b :: r) z ≤ budget := hb
      have within : skipCost low ys z ≤ budget := by omega
      have recur := ih hperm (budget := budget - skipCost low ys z) (by omega)
      apply weightedStep hd pairs hpairs (Run.perm p (Run.two conj ka kb h0 hdm hm tail.toRun))
      apply hnext
      change (decide (skipCost low ys (next.headD 0) ≤ budget) && _) = true
      rw [show next.headD 0 = z from hhead]
      simp [within, recur]

def fastWeightedTail (low dm target mp : Nat) : Nat → Nat → List (Nat × Nat × Nat) → Bool
  | 0, budget, ws =>
      nextD_decor dm mp (2 - ws.length) ws fun next =>
        let skips := skipCost low (ws.map Prod.fst) (next.headD (0, 0, 0)).1
        decide (skips ≤ budget) && next.any (fun w => w.1 == target)
  | s + 1, budget, ws =>
      nextD_cov dm mp (s + 1) (s + 3 - ws.length) ws fun next =>
        let skips := skipCost low (ws.map Prod.fst) (next.headD (0, 0, 0)).1
        decide (skips ≤ budget) && decide (next.length ≤ s + 2) &&
          fastWeightedTail low dm target mp s (budget - skips) next

def fastWeightedSearch (low dm target mp : Nat) : Nat → Nat → List (Nat × Nat × Nat) → Bool
  | 0, _, ws => ws.any fun w => w.1 == target
  | s + 1, budget, ws =>
      decide (ws.length ≤ s + 2) && coversD mp (s + 1) ws &&
        fastWeightedTail low dm target mp s budget ws

theorem fastWeightedSearch_eq (low dm target mp s budget : Nat) (ws : List (Nat × Nat × Nat)) :
    fastWeightedSearch low dm target mp s budget ws = weightedSearch low dm target mp s budget ws := by
  induction s generalizing budget ws with
  | zero => rfl
  | succ s ih =>
      cases s with
      | zero => rfl
      | succ s =>
          change (decide (ws.length ≤ s + 3) && coversD mp (s + 2) ws &&
            nextD_cov dm mp (s + 1) (s + 3 - ws.length) ws (fun zs =>
              let skips := skipCost low (ws.map Prod.fst) (zs.headD (0, 0, 0)).1
              decide (skips ≤ budget) && decide (zs.length ≤ s + 2) &&
                fastWeightedTail low dm target mp s (budget - skips) zs)) =
            (decide (ws.length ≤ s + 3) && coversD mp (s + 2) ws &&
              nextD_decor dm mp (s + 3 - ws.length) ws (fun zs =>
                let skips := skipCost low (ws.map Prod.fst) (zs.headD (0, 0, 0)).1
                decide (skips ≤ budget) && weightedSearch low dm target mp (s + 1) (budget - skips) zs))
          rw [nextD_cov_eq]
          congr 2
          funext zs
          dsimp only
          rw [← ih]
          simp only [fastWeightedSearch, Bool.and_assoc, Bool.and_left_comm]

private theorem projectedNegConst {d dm a : Nat}
    (hm : d &&& mask256 = d) (hd : d &&& dm = d) (ha : IsConst d a) :
    IsConst d (negD dm a) := by
  have h := negD_const hm ha
  have eq : negD dm a &&& d = negD d a &&& d := by
    rw [negD_and_sub hm hd]
    simp [negD]
  simpa only [IsConst, eq] using h

private theorem projectedBinAvailable {d dm a b : Nat} {r : List Nat} (conj : Bool)
    (hd : d &&& dm = d) (h : IsConst d a ∨ IsConst d b) :
    Avail d (a :: b :: r) (if conj then andD dm a b else orD dm a b) := by
  have eq : (if conj then andD dm a b else orD dm a b) &&& d =
      binD d (!conj) a b &&& d := by
    cases conj
    · simpa [binD, orD, Nat.and_assoc, Nat.and_self] using orD_and_sub hd a b
    · simpa [binD, andD, Nat.and_assoc, Nat.and_self] using andD_and_sub hd a b
  apply avail_of_eq eq.symm
  rcases h with ha | hb
  · rcases binD_const_left (!conj) ha with h0 | h1 | he
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr h1)
    · exact Or.inr ⟨b, by simp, he.symm⟩
  · rw [binD_comm]
    rcases binD_const_left (!conj) hb with h0 | h1 | he
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr h1)
    · exact Or.inr ⟨a, by simp, he.symm⟩

private theorem countSkipCost {d z : Nat} {ws : List Nat} (h : Avail d ws z) :
    skipCost d ws z = 1 := by
  simp only [skipCost, (availB_iff _ _ _).mpr h, ite_true]

theorem ProjectionRun.constant_count_le {d dm target k skips ws}
    (run : ProjectionRun d dm target k skips ws)
    (hm : d &&& mask256 = d) (hd : d &&& dm = d) (ht : ¬ IsConst d target) :
    ws.countP (isConstB d) ≤ skips := by
  induction run with
  | done =>
      have h : isConstB d target = false := by
        cases hb : isConstB d target with
        | false => rfl
        | true => exact (ht ((isConstB_iff _ _).mp hb)).elim
      simp [h]
  | perm p _ ih => rwa [← p.countP_eq]
  | @one k skips a r save _ _ _ _ ih =>
      have keep := countP_kept_ge (isConstB d) save a r
      cases ca : isConstB d a with
      | false =>
          simp only [List.countP_cons, ca, Bool.false_eq_true, ite_false] at ih ⊢
          omega
      | true =>
          have cz : isConstB d (negD dm a) = true :=
            (isConstB_iff _ _).mpr (projectedNegConst hm hd ((isConstB_iff _ _).mp ca))
          simp only [List.countP_cons, ca, cz, ite_true] at ih ⊢
          omega
  | @two k skips a b r conj ka kb _ _ _ _ ih =>
      let z := if conj then andD dm a b else orD dm a b
      change (z :: kept ka a (kept kb b r)).countP (isConstB d) ≤ skips at ih
      change (a :: b :: r).countP (isConstB d) ≤ skips + skipCost d (a :: b :: r) z
      have keep := (countP_kept_ge (isConstB d) kb b r).trans
        (countP_kept_ge (isConstB d) ka a (kept kb b r))
      cases ca : isConstB d a <;> cases cb : isConstB d b
      · simp only [List.countP_cons, ca, cb, Bool.false_eq_true, ite_false] at ih ⊢
        omega
      · have cost : skipCost d (a :: b :: r) z = 1 :=
          countSkipCost (projectedBinAvailable conj hd (.inr ((isConstB_iff _ _).mp cb)))
        simp only [List.countP_cons, ca, cb, Bool.false_eq_true, ite_false, ite_true, cost] at ih ⊢
        omega
      · have cost : skipCost d (a :: b :: r) z = 1 :=
          countSkipCost (projectedBinAvailable conj hd (.inl ((isConstB_iff _ _).mp ca)))
        simp only [List.countP_cons, ca, cb, Bool.false_eq_true, ite_false, ite_true, cost] at ih ⊢
        omega
      · have ha := (isConstB_iff _ _).mp ca
        have hb := (isConstB_iff _ _).mp cb
        have hz : IsConst d z := by
          have h : Avail d [a, b] z := projectedBinAvailable conj hd (.inl ha)
          rcases h with hz | ⟨v, hv, hvz⟩
          · exact hz
          · have hvConst : IsConst d v := by
              have hmemb : v = a ∨ v = b := by simpa using hv
              rcases hmemb with rfl | rfl <;> assumption
            rcases hvConst with h0 | h1
            · exact Or.inl (hvz.symm.trans h0)
            · exact Or.inr (hvz.symm.trans h1)
        have cost : skipCost d (a :: b :: r) z = 1 := countSkipCost (Or.inl hz)
        have cz := (isConstB_iff _ _).mpr hz
        simp only [List.countP_cons, ca, cb, cz, ite_true, cost] at ih ⊢
        omega

def guardedSearch (guard : Nat → Nat → List Nat → Bool) (low dm target mp : Nat) : Nat → Nat → List (Nat × Nat × Nat) → Bool
  | 0, _, ws => ws.any fun w => w.1 == target
  | s + 1, budget, ws =>
      guard (s + 1) budget (ws.map (·.1)) && decide (ws.length ≤ s + 2) && coversD mp (s + 1) ws &&
        nextD_decor dm mp (s + 2 - ws.length) ws fun next =>
          let skips := skipCost low (ws.map (·.1)) (next.headD (0, 0, 0)).1
          decide (skips ≤ budget) && guardedSearch guard low dm target mp s (budget - skips) next

private theorem guardedStep {low dm target s budget : Nat} {wires : List Nat}
    (hd : dm &&& mask256 = dm) (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(target &&& dm).testBit p.1 && (target &&& dm).testBit p.2) = true)
    (run : RunD dm (target &&& dm) (s + 1) wires)
    (guard : Nat → Nat → List Nat → Bool)
    (valid : guard (s + 1) budget wires = true)
    (nextTrue : nextD dm (s + 2 - wires.length) wires (fun next =>
      let cost := skipCost low wires (next.headD 0)
      decide (cost ≤ budget) &&
        guardedSearch guard low dm (target &&& dm) (maskP pairs.length) s (budget - cost)
          (next.map (decorated pairs))) = true) :
    guardedSearch guard low dm (target &&& dm) (maskP pairs.length) (s + 1) budget
      (wires.map (decorated pairs)) = true := by
  have hleft : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    have h := List.all_eq_true.mp hpairs p hp
    simp only [Bool.and_eq_true] at h
    exact h.1.1.1
  have hright : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    have h := List.all_eq_true.mp hpairs p hp
    simp only [Bool.and_eq_true] at h
    exact h.1.1.2
  have bank (xs : List Nat) : (xs.map (decorated pairs)).map (·.1) = xs := by
    simp [List.map_map, Function.comp_def, decorated]
  have head (xs : List Nat) : ((xs.map (decorated pairs)).headD (0, 0, 0)).1 = xs.headD 0 := by
    cases xs <;> rfl
  simp only [guardedSearch, List.length_map, bank, Bool.and_eq_true]
  refine ⟨⟨⟨valid, decide_eq_true (run_len run)⟩, ?_⟩, ?_⟩
  · unfold decorated
    rw [coversD_eq, coversP_ok hd pairs hpairs run]
  · have eq (g : List (Nat × Nat × Nat) → Bool) :
        nextD_decor dm (maskP pairs.length) (s + 2 - wires.length)
          (wires.map (decorated pairs)) g =
        nextD dm (s + 2 - wires.length) wires (fun xs => g (xs.map (decorated pairs))) :=
      nextD_decor_eq hd pairs hleft hright _ _ g
    rw [eq]
    simpa only [bank, head] using nextTrue

theorem guardedSearch_complete {low wide target : Nat}
    (hd : wide &&& mask256 = wide) (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => wide.testBit p.1 && wide.testBit p.2 &&
      !(target &&& wide).testBit p.1 && (target &&& wide).testBit p.2) = true)
    (guard : Nat → Nat → List Nat → Bool)
    (guardGood : ∀ {s skips budget ws},
      ProjectionRun low wide (target &&& wide) s skips ws → skips ≤ budget →
      guard s budget ws = true)
    {s skips ws} (h : ProjectionRun low wide (target &&& wide) s skips ws) :
    ∀ {ys budget}, ws.Perm ys → skips ≤ budget →
      guardedSearch guard low wide (target &&& wide) (maskP pairs.length) s budget
        (ys.map (decorated pairs)) = true := by
  induction h with
  | done =>
      intro ys budget p _
      rw [List.perm_singleton.mp p.symm]
      simp [guardedSearch, decorated]
  | perm p _ ih => exact fun q hb => ih (p.trans q) hb
  | @one s skips a r save h0 hdm hm tail ih =>
      intro ys budget p hb
      obtain ⟨next, hperm, hhead, hnext⟩ := unaryMove p h0 hdm hm tail.toRun
      have hcost := skipCost_perm (low := low) p (negD wide a)
      have within : skipCost low ys (negD wide a) ≤ budget := by omega
      have recur := ih hperm (budget := budget - skipCost low ys (negD wide a)) (by omega)
      apply guardedStep hd pairs hpairs (Run.perm p (Run.one save h0 hdm hm tail.toRun))
        guard (guardGood (ProjectionRun.perm p (ProjectionRun.one save h0 hdm hm tail)) hb)
      apply hnext
      change (decide (skipCost low ys (next.headD 0) ≤ budget) && _) = true
      rw [hhead]
      simp [within, recur]
  | @two s skips a b r conj ka kb h0 hdm hm tail ih =>
      intro ys budget p hb
      obtain ⟨next, hperm, hhead, hnext⟩ := binaryMove p h0 hdm hm tail.toRun
      let z := if conj then andD wide a b else orD wide a b
      have hcost := skipCost_perm (low := low) p z
      have hb' : skips + skipCost low (a :: b :: r) z ≤ budget := hb
      have within : skipCost low ys z ≤ budget := by omega
      have recur := ih hperm (budget := budget - skipCost low ys z) (by omega)
      apply guardedStep hd pairs hpairs (Run.perm p (Run.two conj ka kb h0 hdm hm tail.toRun))
        guard (guardGood (ProjectionRun.perm p (ProjectionRun.two conj ka kb h0 hdm hm tail)) hb)
      apply hnext
      change (decide (skipCost low ys (next.headD 0) ≤ budget) && _) = true
      rw [show next.headD 0 = z from hhead]
      simp [within, recur]

def fastGuardedTail (guard : Nat → Nat → List Nat → Bool) (low dm target mp : Nat) : Nat → Nat → List (Nat × Nat × Nat) → Bool
  | 0, budget, ws =>
      nextD_decor dm mp (2 - ws.length) ws fun next =>
        let skips := skipCost low (ws.map Prod.fst) (next.headD (0, 0, 0)).1
        decide (skips ≤ budget) && next.any (fun w => w.1 == target)
  | s + 1, budget, ws =>
      nextD_cov dm mp (s + 1) (s + 3 - ws.length) ws fun next =>
        let skips := skipCost low (ws.map Prod.fst) (next.headD (0, 0, 0)).1
        decide (skips ≤ budget) && decide (next.length ≤ s + 2) &&
                guard (s + 1) (budget - skips) (next.map Prod.fst) &&
          fastGuardedTail guard low dm target mp s (budget - skips) next

def fastGuardedSearch (guard : Nat → Nat → List Nat → Bool) (low dm target mp : Nat) : Nat → Nat → List (Nat × Nat × Nat) → Bool
  | 0, _, ws => ws.any fun w => w.1 == target
  | s + 1, budget, ws =>
      guard (s + 1) budget (ws.map Prod.fst) && decide (ws.length ≤ s + 2) && coversD mp (s + 1) ws &&
        fastGuardedTail guard low dm target mp s budget ws

theorem fastGuardedSearch_eq (guard : Nat → Nat → List Nat → Bool) (low dm target mp s budget : Nat) (ws : List (Nat × Nat × Nat)) :
    fastGuardedSearch guard low dm target mp s budget ws = guardedSearch guard low dm target mp s budget ws := by
  induction s generalizing budget ws with
  | zero => rfl
  | succ s ih =>
      cases s with
      | zero => rfl
      | succ s =>
          change (guard (s + 2) budget (ws.map Prod.fst) && decide (ws.length ≤ s + 3) && coversD mp (s + 2) ws &&
            nextD_cov dm mp (s + 1) (s + 3 - ws.length) ws (fun zs =>
              let skips := skipCost low (ws.map Prod.fst) (zs.headD (0, 0, 0)).1
              decide (skips ≤ budget) && decide (zs.length ≤ s + 2) &&
                guard (s + 1) (budget - skips) (zs.map Prod.fst) &&
                fastGuardedTail guard low dm target mp s (budget - skips) zs)) =
            (guard (s + 2) budget (ws.map Prod.fst) && decide (ws.length ≤ s + 3) && coversD mp (s + 2) ws &&
              nextD_decor dm mp (s + 3 - ws.length) ws (fun zs =>
                let skips := skipCost low (ws.map Prod.fst) (zs.headD (0, 0, 0)).1
                decide (skips ≤ budget) && guardedSearch guard low dm target mp (s + 1) (budget - skips) zs))
          rw [nextD_cov_eq]
          congr 2
          funext zs
          dsimp only
          rw [← ih]
          simp only [fastGuardedSearch, Bool.and_assoc, Bool.and_left_comm]

def clipMask : Nat := 0x7fffffffffffffff
def rawRoots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def clipRoots : List Nat := rawRoots.map (· &&& clipMask)

theorem clippedCofactor : Lower dom_63 roots_63 (goal_63 &&& clipMask) 8 := by
  intro p bank reach available
  exact noCircuit p bank reach (avail_of_eq (by decide) available)

theorem clipRootsAvailable : ∀ w ∈ clipRoots, Avail dom_63 roots_63 w := by
  have checks : clipRoots.all (fun w => availB dom_63 roots_63 w) = true := by decide +kernel
  intro w hw
  exact (availB_iff _ _ _).mp (List.all_eq_true.mp checks w hw)

def targetFunction (x : Fin 6 → Bool) : Bool := goal_63.testBit (tableIndex x)

def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem rawRoots_bits : ∀ r : Fin 64, rawRoots.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem clipMask_lt : ∀ r : Fin 63, clipMask.testBit r.val = true := by decide +kernel
theorem lower_to_circuit6 (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (hncT : ¬ IsConst clipMask T)
    (hlow : Lower clipMask rawRoots T lb) :
    ∀ t : ℕ, HasCircuitSize 6 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ rawRoots, Avail mask256 rawRoots v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates rawRoots hfan 0 rawRoots rawRoots rfl hsup0
  set out := (execN C.gates rawRoots).getD C.output 0
  have hout : out &&& clipMask = T &&& clipMask := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 63
    · rw [clipMask_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates rawRoots r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [rawRoots_bits ⟨r, by omega⟩] at h2
      have hgd : ((execN C.gates rawRoots).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates rawRoots)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt6 r)).trans (hT ⟨r, by omega⟩).symm)
    · have hd : clipMask.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h63 : clipMask < 2 ^ 63 := by decide
        exact lt_of_lt_of_le h63 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates rawRoots).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : clipMask &&& mask256 = clipMask := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& clipMask = T &&& clipMask := by
    rw [Nat.and_assoc, Nat.and_comm mask256 clipMask, hd63, hout]
  have hnc_m : ¬ IsConst clipMask (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail clipMask rawRoots w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 clipMask, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach clipMask rawRoots 0 rawRoots from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def testPairs : List (Nat × Nat) := [(6, 7), (44, 46), (58, 62), (19, 27), (37, 53), (25, 57), (49, 51), (60, 21),
  (3, 7), (42, 43), (38, 46), (45, 11), (58, 57), (13, 29), (5, 7), (25, 29),
  (26, 27), (3, 35), (54, 35), (28, 30), (42, 14), (52, 53), (49, 57), (41, 57),
  (49, 21), (54, 14), (41, 35), (22, 21), (60, 14), (42, 11), (28, 29), (9, 11),
  (42, 35), (19, 21), (3, 11), (45, 14), (50, 51), (10, 14), (45, 21), (22, 30),
  (37, 7), (19, 7), (38, 35), (45, 47), (49, 53), (54, 23), (5, 21), (19, 35),
  (25, 11), (45, 7), (25, 21), (26, 30), (37, 35), (38, 39), (56, 57), (19, 11),
  (20, 21), (41, 11), (42, 46), (45, 57)]

def searchRoots : List (Nat × Nat × Nat) := clipRoots.map (decorated testPairs)

private theorem clipTableCorrect : ∀ r : Fin 64,
    goal_63.testBit r.val = targetFunction (pt6 r.val) := by decide +kernel

private theorem clipPairCorrect :
    testPairs.all (fun p => clipMask.testBit p.1 && clipMask.testBit p.2 &&
      !(goal_63 &&& clipMask).testBit p.1 && (goal_63 &&& clipMask).testBit p.2) = true :=
  by decide +kernel

private theorem clipProperExcluded :
    ∀ zs ∈ clipRoots.sublists, zs ≠ clipRoots → unorientedCov testPairs zs = false := by
  decide +kernel

private def constantGuard (_ budget : Nat) (ws : List Nat) : Bool :=
  decide (ws.countP (isConstB dom_63) ≤ budget)

private theorem lowMaskAligned : dom_63 &&& mask256 = dom_63 := by decide +kernel
private theorem lowMaskSubset : dom_63 &&& clipMask = dom_63 := by decide +kernel
private theorem lowTargetNonconstant : ¬ IsConst dom_63 (goal_63 &&& clipMask) := by unfold IsConst; decide +kernel

private theorem constantGuardGood {s skips budget ws}
    (h : ProjectionRun dom_63 clipMask (goal_63 &&& clipMask) s skips ws) (hs : skips ≤ budget) :
    constantGuard s budget ws = true :=
  decide_eq_true ((h.constant_count_le lowMaskAligned lowMaskSubset lowTargetNonconstant).trans hs)

theorem weightedLowerBound
    (exhausted :
      guardedSearch constantGuard dom_63 clipMask (goal_63 &&& clipMask) (maskP testPairs.length)
        9 1 searchRoots = false) :
    Lower clipMask rawRoots goal_63 10 := by
  intro p bank reach value
  by_contra! small
  have nonconstant : ¬ IsConst clipMask goal_63 := by unfold IsConst; decide
  obtain ⟨k, ws, hk, unique, subset, run⟩ :=
    reach_to_run (by decide +kernel : clipMask &&& mask256 = clipMask) nonconstant reach value
  have hperm : ∃ zs, zs.Sublist clipRoots ∧ ws.Perm zs := by
    refine ⟨clipRoots.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup unique
      (List.Nodup.filter _ (by decide +kernel : clipRoots.Nodup))).2 ?_
    intro x
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨subset x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, sub, perm⟩ := hperm
  have run' := Run.perm perm run
  by_cases full : zs = clipRoots
  · subst zs
    obtain ⟨skips, hrun⟩ := Run.countProjection run' dom_63
    have budgetBound := hrun.skipBound lowMaskAligned lowMaskSubset clippedCofactor clipRootsAvailable
    have skipBound := hrun.constant_count_le lowMaskAligned lowMaskSubset lowTargetNonconstant
    rw [show clipRoots.countP (isConstB dom_63) = 1 by decide +kernel] at skipBound
    have actualLength : k = 9 := by omega
    have hbudget : skips ≤ 1 := by omega
    subst k
    have actual := guardedSearch_complete (by decide) testPairs clipPairCorrect
      constantGuard (@constantGuardGood) hrun
      (List.Perm.refl _) hbudget
    change guardedSearch constantGuard dom_63 clipMask (goal_63 &&& clipMask)
      (maskP testPairs.length) 9 1 searchRoots = true at actual
    rw [exhausted] at actual
    exact nomatch actual
  · have actual := unorientedCov_ok (by decide) testPairs clipPairCorrect run'
    rw [clipProperExcluded zs (List.mem_sublists.mpr sub) full] at actual
    exact nomatch actual
private def witness : Circuit := ⟨[
  ⟨.and, [0, 1]⟩,
  ⟨.or, [6, 2]⟩,
  ⟨.and, [1, 7]⟩,
  ⟨.or, [2, 5]⟩,
  ⟨.and, [0, 9]⟩,
  ⟨.and, [10, 7]⟩,
  ⟨.or, [11, 3]⟩,
  ⟨.and, [10, 4]⟩,
  ⟨.or, [13, 8]⟩,
  ⟨.and, [14, 12]⟩
], 15⟩

private theorem witnessMono : Monotone2 witness := by
  simp [Monotone2, witness]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
private theorem witnessCorrect : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = targetFunction x := by
  decide +kernel

theorem lowerFromReplay
    (exhausted :
      guardedSearch constantGuard dom_63 clipMask (goal_63 &&& clipMask) (maskP testPairs.length)
        9 1 searchRoots = false) :
    ∀ t, HasCircuitSize 6 targetFunction t → 10 ≤ t :=
  lower_to_circuit6 targetFunction goal_63 10 clipTableCorrect
    (by unfold IsConst; decide) (weightedLowerBound exhausted)

def rootSteps : List (List (Nat × Nat × Nat)) :=
  nextList clipMask (maskP testPairs.length) (10 - searchRoots.length) searchRoots

private theorem rootSteps_len : rootSteps.length = 132 := by decide +kernel

private noncomputable def childCheck (ws : List (Nat × Nat × Nat)) : Bool :=
  let spend := skipCost dom_63 (searchRoots.map Prod.fst) (ws.headD (0, 0, 0)).1
  decide (spend ≤ 1) &&
    fastGuardedSearch constantGuard dom_63 clipMask (goal_63 &&& clipMask) (maskP testPairs.length) 8 (1 - spend) ws

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem no9_of_children (hstep : rootSteps.any childCheck = false) :
    guardedSearch constantGuard dom_63 clipMask (goal_63 &&& clipMask) (maskP testPairs.length) 9 1 searchRoots = false := by
  change (constantGuard 9 1 (searchRoots.map Prod.fst) && decide (searchRoots.length ≤ 10) &&
      coversD (maskP testPairs.length) 9 searchRoots &&
      nextD_decor clipMask (maskP testPairs.length) (10 - searchRoots.length) searchRoots
        (fun ws => let spend := skipCost dom_63 (searchRoots.map Prod.fst) (ws.headD (0, 0, 0)).1
          decide (spend ≤ 1) && guardedSearch constantGuard dom_63 clipMask (goal_63 &&& clipMask)
            (maskP testPairs.length) 8 (1 - spend) ws)) = false
  have childEq : (fun ws : List (Nat × Nat × Nat) =>
      let spend := skipCost dom_63 (searchRoots.map Prod.fst) (ws.headD (0, 0, 0)).1
      decide (spend ≤ 1) && guardedSearch constantGuard dom_63 clipMask (goal_63 &&& clipMask)
        (maskP testPairs.length) 8 (1 - spend) ws) = childCheck := by
    funext ws
    let spend := skipCost dom_63 (searchRoots.map Prod.fst) (ws.headD (0, 0, 0)).1
    exact congrArg (fun out => decide (spend ≤ 1) && out)
      (fastGuardedSearch_eq constantGuard dom_63 clipMask (goal_63 &&& clipMask)
        (maskP testPairs.length) 8 (1 - spend) ws).symm
  rw [childEq, ← nextList_any]
  change (_ && rootSteps.any childCheck) = false
  rw [hstep, Bool.and_false]

private def rootSpent (ws : List (Nat × Nat × Nat)) : Nat :=
  skipCost dom_63 (searchRoots.map Prod.fst) (ws.headD (0, 0, 0)).1

private def grandSteps (ws : List (Nat × Nat × Nat)) : List (List (Nat × Nat × Nat)) :=
  nextList clipMask (maskP testPairs.length) (9 - ws.length) ws

private noncomputable def grandCheck (ws : List (Nat × Nat × Nat)) (zs : List (Nat × Nat × Nat)) : Bool :=
  let spend := skipCost dom_63 (ws.map Prod.fst) (zs.headD (0, 0, 0)).1
  decide (spend ≤ 1 - rootSpent ws) &&
    fastGuardedSearch constantGuard dom_63 clipMask (goal_63 &&& clipMask)
      (maskP testPairs.length) 7 (1 - rootSpent ws - spend) zs

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem childOfGrand (ws : List (Nat × Nat × Nat))
    (closed : (grandSteps ws).any (grandCheck ws) = false) : childCheck ws = false := by
  have stepEq : childCheck ws = (decide (rootSpent ws ≤ 1) &&
      guardedSearch constantGuard dom_63 clipMask (goal_63 &&& clipMask)
        (maskP testPairs.length) 8 (1 - rootSpent ws) ws) :=
    congrArg (fun out => decide (rootSpent ws ≤ 1) && out)
      (fastGuardedSearch_eq constantGuard dom_63 clipMask (goal_63 &&& clipMask)
        (maskP testPairs.length) 8 (1 - rootSpent ws) ws)
  rw [stepEq]
  change (decide (rootSpent ws ≤ 1) &&
    (constantGuard 8 (1 - rootSpent ws) (ws.map Prod.fst) && decide (ws.length ≤ 9) &&
      coversD (maskP testPairs.length) 8 ws &&
      nextD_decor clipMask (maskP testPairs.length) (9 - ws.length) ws
        (fun zs => let spend := skipCost dom_63 (ws.map Prod.fst) (zs.headD (0, 0, 0)).1
          decide (spend ≤ 1 - rootSpent ws) && guardedSearch constantGuard dom_63 clipMask (goal_63 &&& clipMask)
            (maskP testPairs.length) 7 (1 - rootSpent ws - spend) zs))) = false
  have agree : (fun zs : List (Nat × Nat × Nat) =>
      let spend := skipCost dom_63 (ws.map Prod.fst) (zs.headD (0, 0, 0)).1
      decide (spend ≤ 1 - rootSpent ws) && guardedSearch constantGuard dom_63 clipMask (goal_63 &&& clipMask)
        (maskP testPairs.length) 7 (1 - rootSpent ws - spend) zs) = grandCheck ws := by
    funext zs
    let spend := skipCost dom_63 (ws.map Prod.fst) (zs.headD (0, 0, 0)).1
    exact congrArg (fun out => decide (spend ≤ 1 - rootSpent ws) && out)
      (fastGuardedSearch_eq constantGuard dom_63 clipMask (goal_63 &&& clipMask)
        (maskP testPairs.length) 7 (1 - rootSpent ws - spend) zs).symm
  rw [agree, ← nextList_any]
  change (_ && (_ && (grandSteps ws).any (grandCheck ws))) = false
  simp only [closed, Bool.and_false]

private def steps1 := grandSteps (rootSteps.getD 1 [])
private noncomputable def check1 := grandCheck (rootSteps.getD 1 [])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG1B0 : ((steps1.drop 0).take 40).any check1 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG1B1 : ((steps1.drop 40).take 40).any check1 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG1B2 : ((steps1.drop 80).take 40).any check1 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG1B3 : ((steps1.drop 120).take 40).any check1 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG1B4 : ((steps1.drop 160).take 10).any check1 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem tailG1B5 : (steps1.drop 170).any check1 = false := by
  decide +kernel

private theorem tailG1B4 : (steps1.drop 160).any check1 = false :=
  groupFalse steps1 check1 160 10 partG1B4 tailG1B5

private theorem tailG1B3 : (steps1.drop 120).any check1 = false :=
  groupFalse steps1 check1 120 40 partG1B3 tailG1B4

private theorem tailG1B2 : (steps1.drop 80).any check1 = false :=
  groupFalse steps1 check1 80 40 partG1B2 tailG1B3

private theorem tailG1B1 : (steps1.drop 40).any check1 = false :=
  groupFalse steps1 check1 40 40 partG1B1 tailG1B2

private theorem tailG1B0 : (steps1.drop 0).any check1 = false :=
  groupFalse steps1 check1 0 40 partG1B0 tailG1B1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem allG1B : steps1.any check1 = false :=
  groupStart steps1 check1 tailG1B0

private theorem childFalse1 : childCheck (rootSteps.getD 1 []) = false :=
  childOfGrand _ allG1B

private def steps5 := grandSteps (rootSteps.getD 5 [])
private noncomputable def check5 := grandCheck (rootSteps.getD 5 [])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG5B0 : ((steps5.drop 0).take 13).any check5 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG5B1 : ((steps5.drop 13).take 17).any check5 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG5B2 : ((steps5.drop 30).take 39).any check5 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG5B3 : ((steps5.drop 69).take 40).any check5 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG5B4 : ((steps5.drop 109).take 40).any check5 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG5B5 : ((steps5.drop 149).take 13).any check5 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem tailG5B6 : (steps5.drop 162).any check5 = false := by
  decide +kernel

private theorem tailG5B5 : (steps5.drop 149).any check5 = false :=
  groupFalse steps5 check5 149 13 partG5B5 tailG5B6

private theorem tailG5B4 : (steps5.drop 109).any check5 = false :=
  groupFalse steps5 check5 109 40 partG5B4 tailG5B5

private theorem tailG5B3 : (steps5.drop 69).any check5 = false :=
  groupFalse steps5 check5 69 40 partG5B3 tailG5B4

private theorem tailG5B2 : (steps5.drop 30).any check5 = false :=
  groupFalse steps5 check5 30 39 partG5B2 tailG5B3

private theorem tailG5B1 : (steps5.drop 13).any check5 = false :=
  groupFalse steps5 check5 13 17 partG5B1 tailG5B2

private theorem tailG5B0 : (steps5.drop 0).any check5 = false :=
  groupFalse steps5 check5 0 13 partG5B0 tailG5B1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem allG5B : steps5.any check5 = false :=
  groupStart steps5 check5 tailG5B0

private theorem childFalse5 : childCheck (rootSteps.getD 5 []) = false :=
  childOfGrand _ allG5B

private def steps9 := grandSteps (rootSteps.getD 9 [])
private noncomputable def check9 := grandCheck (rootSteps.getD 9 [])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG9B0 : ((steps9.drop 0).take 33).any check9 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG9B1 : ((steps9.drop 33).take 28).any check9 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG9B2 : ((steps9.drop 61).take 40).any check9 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG9B3 : ((steps9.drop 101).take 40).any check9 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG9B4 : ((steps9.drop 141).take 21).any check9 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem tailG9B5 : (steps9.drop 162).any check9 = false := by
  decide +kernel

private theorem tailG9B4 : (steps9.drop 141).any check9 = false :=
  groupFalse steps9 check9 141 21 partG9B4 tailG9B5

private theorem tailG9B3 : (steps9.drop 101).any check9 = false :=
  groupFalse steps9 check9 101 40 partG9B3 tailG9B4

private theorem tailG9B2 : (steps9.drop 61).any check9 = false :=
  groupFalse steps9 check9 61 40 partG9B2 tailG9B3

private theorem tailG9B1 : (steps9.drop 33).any check9 = false :=
  groupFalse steps9 check9 33 28 partG9B1 tailG9B2

private theorem tailG9B0 : (steps9.drop 0).any check9 = false :=
  groupFalse steps9 check9 0 33 partG9B0 tailG9B1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem allG9B : steps9.any check9 = false :=
  groupStart steps9 check9 tailG9B0

private theorem childFalse9 : childCheck (rootSteps.getD 9 []) = false :=
  childOfGrand _ allG9B

private def steps13 := grandSteps (rootSteps.getD 13 [])
private noncomputable def check13 := grandCheck (rootSteps.getD 13 [])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG13B0 : ((steps13.drop 0).take 8).any check13 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG13B1 : ((steps13.drop 8).take 15).any check13 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG13B2 : ((steps13.drop 23).take 8).any check13 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG13B3 : ((steps13.drop 31).take 30).any check13 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG13B4 : ((steps13.drop 61).take 22).any check13 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG13B5 : ((steps13.drop 83).take 10).any check13 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG13B6 : ((steps13.drop 93).take 10).any check13 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG13B7 : ((steps13.drop 103).take 40).any check13 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG13B8 : ((steps13.drop 143).take 19).any check13 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem tailG13B9 : (steps13.drop 162).any check13 = false := by
  decide +kernel

private theorem tailG13B8 : (steps13.drop 143).any check13 = false :=
  groupFalse steps13 check13 143 19 partG13B8 tailG13B9

private theorem tailG13B7 : (steps13.drop 103).any check13 = false :=
  groupFalse steps13 check13 103 40 partG13B7 tailG13B8

private theorem tailG13B6 : (steps13.drop 93).any check13 = false :=
  groupFalse steps13 check13 93 10 partG13B6 tailG13B7

private theorem tailG13B5 : (steps13.drop 83).any check13 = false :=
  groupFalse steps13 check13 83 10 partG13B5 tailG13B6

private theorem tailG13B4 : (steps13.drop 61).any check13 = false :=
  groupFalse steps13 check13 61 22 partG13B4 tailG13B5

private theorem tailG13B3 : (steps13.drop 31).any check13 = false :=
  groupFalse steps13 check13 31 30 partG13B3 tailG13B4

private theorem tailG13B2 : (steps13.drop 23).any check13 = false :=
  groupFalse steps13 check13 23 8 partG13B2 tailG13B3

private theorem tailG13B1 : (steps13.drop 8).any check13 = false :=
  groupFalse steps13 check13 8 15 partG13B1 tailG13B2

private theorem tailG13B0 : (steps13.drop 0).any check13 = false :=
  groupFalse steps13 check13 0 8 partG13B0 tailG13B1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem allG13B : steps13.any check13 = false :=
  groupStart steps13 check13 tailG13B0

private theorem childFalse13 : childCheck (rootSteps.getD 13 []) = false :=
  childOfGrand _ allG13B

private def steps17 := grandSteps (rootSteps.getD 17 [])
private noncomputable def check17 := grandCheck (rootSteps.getD 17 [])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG17B0 : ((steps17.drop 0).take 12).any check17 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG17B1 : ((steps17.drop 12).take 22).any check17 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG17B2 : ((steps17.drop 34).take 21).any check17 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG17B3 : ((steps17.drop 55).take 25).any check17 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG17B4 : ((steps17.drop 80).take 40).any check17 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG17B5 : ((steps17.drop 120).take 40).any check17 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG17B6 : ((steps17.drop 160).take 2).any check17 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem tailG17B7 : (steps17.drop 162).any check17 = false := by
  decide +kernel

private theorem tailG17B6 : (steps17.drop 160).any check17 = false :=
  groupFalse steps17 check17 160 2 partG17B6 tailG17B7

private theorem tailG17B5 : (steps17.drop 120).any check17 = false :=
  groupFalse steps17 check17 120 40 partG17B5 tailG17B6

private theorem tailG17B4 : (steps17.drop 80).any check17 = false :=
  groupFalse steps17 check17 80 40 partG17B4 tailG17B5

private theorem tailG17B3 : (steps17.drop 55).any check17 = false :=
  groupFalse steps17 check17 55 25 partG17B3 tailG17B4

private theorem tailG17B2 : (steps17.drop 34).any check17 = false :=
  groupFalse steps17 check17 34 21 partG17B2 tailG17B3

private theorem tailG17B1 : (steps17.drop 12).any check17 = false :=
  groupFalse steps17 check17 12 22 partG17B1 tailG17B2

private theorem tailG17B0 : (steps17.drop 0).any check17 = false :=
  groupFalse steps17 check17 0 12 partG17B0 tailG17B1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem allG17B : steps17.any check17 = false :=
  groupStart steps17 check17 tailG17B0

private theorem childFalse17 : childCheck (rootSteps.getD 17 []) = false :=
  childOfGrand _ allG17B

private def steps21 := grandSteps (rootSteps.getD 21 [])
private noncomputable def check21 := grandCheck (rootSteps.getD 21 [])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG21B0 : ((steps21.drop 0).take 15).any check21 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG21B1 : ((steps21.drop 15).take 30).any check21 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG21B2 : ((steps21.drop 45).take 35).any check21 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG21B3 : ((steps21.drop 80).take 39).any check21 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG21B4 : ((steps21.drop 119).take 8).any check21 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG21B5 : ((steps21.drop 127).take 35).any check21 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem tailG21B6 : (steps21.drop 162).any check21 = false := by
  decide +kernel

private theorem tailG21B5 : (steps21.drop 127).any check21 = false :=
  groupFalse steps21 check21 127 35 partG21B5 tailG21B6

private theorem tailG21B4 : (steps21.drop 119).any check21 = false :=
  groupFalse steps21 check21 119 8 partG21B4 tailG21B5

private theorem tailG21B3 : (steps21.drop 80).any check21 = false :=
  groupFalse steps21 check21 80 39 partG21B3 tailG21B4

private theorem tailG21B2 : (steps21.drop 45).any check21 = false :=
  groupFalse steps21 check21 45 35 partG21B2 tailG21B3

private theorem tailG21B1 : (steps21.drop 15).any check21 = false :=
  groupFalse steps21 check21 15 30 partG21B1 tailG21B2

private theorem tailG21B0 : (steps21.drop 0).any check21 = false :=
  groupFalse steps21 check21 0 15 partG21B0 tailG21B1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem allG21B : steps21.any check21 = false :=
  groupStart steps21 check21 tailG21B0

private theorem childFalse21 : childCheck (rootSteps.getD 21 []) = false :=
  childOfGrand _ allG21B

private def steps25 := grandSteps (rootSteps.getD 25 [])
private noncomputable def check25 := grandCheck (rootSteps.getD 25 [])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG25B0 : ((steps25.drop 0).take 37).any check25 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG25B1 : ((steps25.drop 37).take 40).any check25 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG25B2 : ((steps25.drop 77).take 40).any check25 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG25B3 : ((steps25.drop 117).take 40).any check25 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG25B4 : ((steps25.drop 157).take 5).any check25 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem tailG25B5 : (steps25.drop 162).any check25 = false := by
  decide +kernel

private theorem tailG25B4 : (steps25.drop 157).any check25 = false :=
  groupFalse steps25 check25 157 5 partG25B4 tailG25B5

private theorem tailG25B3 : (steps25.drop 117).any check25 = false :=
  groupFalse steps25 check25 117 40 partG25B3 tailG25B4

private theorem tailG25B2 : (steps25.drop 77).any check25 = false :=
  groupFalse steps25 check25 77 40 partG25B2 tailG25B3

private theorem tailG25B1 : (steps25.drop 37).any check25 = false :=
  groupFalse steps25 check25 37 40 partG25B1 tailG25B2

private theorem tailG25B0 : (steps25.drop 0).any check25 = false :=
  groupFalse steps25 check25 0 37 partG25B0 tailG25B1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem allG25B : steps25.any check25 = false :=
  groupStart steps25 check25 tailG25B0

private theorem childFalse25 : childCheck (rootSteps.getD 25 []) = false :=
  childOfGrand _ allG25B

private def steps31 := grandSteps (rootSteps.getD 31 [])
private noncomputable def check31 := grandCheck (rootSteps.getD 31 [])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG31B0 : ((steps31.drop 0).take 5).any check31 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG31B1 : ((steps31.drop 5).take 28).any check31 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG31B2 : ((steps31.drop 33).take 10).any check31 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG31B3 : ((steps31.drop 43).take 16).any check31 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG31B4 : ((steps31.drop 59).take 14).any check31 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG31B5 : ((steps31.drop 73).take 16).any check31 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG31B6 : ((steps31.drop 89).take 16).any check31 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG31B7 : ((steps31.drop 105).take 16).any check31 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG31B8 : ((steps31.drop 121).take 3).any check31 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem tailG31B9 : (steps31.drop 124).any check31 = false := by
  decide +kernel

private theorem tailG31B8 : (steps31.drop 121).any check31 = false :=
  groupFalse steps31 check31 121 3 partG31B8 tailG31B9

private theorem tailG31B7 : (steps31.drop 105).any check31 = false :=
  groupFalse steps31 check31 105 16 partG31B7 tailG31B8

private theorem tailG31B6 : (steps31.drop 89).any check31 = false :=
  groupFalse steps31 check31 89 16 partG31B6 tailG31B7

private theorem tailG31B5 : (steps31.drop 73).any check31 = false :=
  groupFalse steps31 check31 73 16 partG31B5 tailG31B6

private theorem tailG31B4 : (steps31.drop 59).any check31 = false :=
  groupFalse steps31 check31 59 14 partG31B4 tailG31B5

private theorem tailG31B3 : (steps31.drop 43).any check31 = false :=
  groupFalse steps31 check31 43 16 partG31B3 tailG31B4

private theorem tailG31B2 : (steps31.drop 33).any check31 = false :=
  groupFalse steps31 check31 33 10 partG31B2 tailG31B3

private theorem tailG31B1 : (steps31.drop 5).any check31 = false :=
  groupFalse steps31 check31 5 28 partG31B1 tailG31B2

private theorem tailG31B0 : (steps31.drop 0).any check31 = false :=
  groupFalse steps31 check31 0 5 partG31B0 tailG31B1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem allG31B : steps31.any check31 = false :=
  groupStart steps31 check31 tailG31B0

private theorem childFalse31 : childCheck (rootSteps.getD 31 []) = false :=
  childOfGrand _ allG31B

private def steps37 := grandSteps (rootSteps.getD 37 [])
private noncomputable def check37 := grandCheck (rootSteps.getD 37 [])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG37B0 : ((steps37.drop 0).take 40).any check37 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG37B1 : ((steps37.drop 40).take 40).any check37 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG37B2 : ((steps37.drop 80).take 40).any check37 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG37B3 : ((steps37.drop 120).take 40).any check37 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG37B4 : ((steps37.drop 160).take 2).any check37 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem tailG37B5 : (steps37.drop 162).any check37 = false := by
  decide +kernel

private theorem tailG37B4 : (steps37.drop 160).any check37 = false :=
  groupFalse steps37 check37 160 2 partG37B4 tailG37B5

private theorem tailG37B3 : (steps37.drop 120).any check37 = false :=
  groupFalse steps37 check37 120 40 partG37B3 tailG37B4

private theorem tailG37B2 : (steps37.drop 80).any check37 = false :=
  groupFalse steps37 check37 80 40 partG37B2 tailG37B3

private theorem tailG37B1 : (steps37.drop 40).any check37 = false :=
  groupFalse steps37 check37 40 40 partG37B1 tailG37B2

private theorem tailG37B0 : (steps37.drop 0).any check37 = false :=
  groupFalse steps37 check37 0 40 partG37B0 tailG37B1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem allG37B : steps37.any check37 = false :=
  groupStart steps37 check37 tailG37B0

private theorem childFalse37 : childCheck (rootSteps.getD 37 []) = false :=
  childOfGrand _ allG37B

private def steps39 := grandSteps (rootSteps.getD 39 [])
private noncomputable def check39 := grandCheck (rootSteps.getD 39 [])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG39B0 : ((steps39.drop 0).take 13).any check39 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG39B1 : ((steps39.drop 13).take 34).any check39 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG39B2 : ((steps39.drop 47).take 8).any check39 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG39B3 : ((steps39.drop 55).take 18).any check39 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG39B4 : ((steps39.drop 73).take 26).any check39 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG39B5 : ((steps39.drop 99).take 25).any check39 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem tailG39B6 : (steps39.drop 124).any check39 = false := by
  decide +kernel

private theorem tailG39B5 : (steps39.drop 99).any check39 = false :=
  groupFalse steps39 check39 99 25 partG39B5 tailG39B6

private theorem tailG39B4 : (steps39.drop 73).any check39 = false :=
  groupFalse steps39 check39 73 26 partG39B4 tailG39B5

private theorem tailG39B3 : (steps39.drop 55).any check39 = false :=
  groupFalse steps39 check39 55 18 partG39B3 tailG39B4

private theorem tailG39B2 : (steps39.drop 47).any check39 = false :=
  groupFalse steps39 check39 47 8 partG39B2 tailG39B3

private theorem tailG39B1 : (steps39.drop 13).any check39 = false :=
  groupFalse steps39 check39 13 34 partG39B1 tailG39B2

private theorem tailG39B0 : (steps39.drop 0).any check39 = false :=
  groupFalse steps39 check39 0 13 partG39B0 tailG39B1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem allG39B : steps39.any check39 = false :=
  groupStart steps39 check39 tailG39B0

private theorem childFalse39 : childCheck (rootSteps.getD 39 []) = false :=
  childOfGrand _ allG39B

private def steps41 := grandSteps (rootSteps.getD 41 [])
private noncomputable def check41 := grandCheck (rootSteps.getD 41 [])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG41B0 : ((steps41.drop 0).take 40).any check41 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG41B1 : ((steps41.drop 40).take 40).any check41 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG41B2 : ((steps41.drop 80).take 40).any check41 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG41B3 : ((steps41.drop 120).take 40).any check41 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG41B4 : ((steps41.drop 160).take 2).any check41 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem tailG41B5 : (steps41.drop 162).any check41 = false := by
  decide +kernel

private theorem tailG41B4 : (steps41.drop 160).any check41 = false :=
  groupFalse steps41 check41 160 2 partG41B4 tailG41B5

private theorem tailG41B3 : (steps41.drop 120).any check41 = false :=
  groupFalse steps41 check41 120 40 partG41B3 tailG41B4

private theorem tailG41B2 : (steps41.drop 80).any check41 = false :=
  groupFalse steps41 check41 80 40 partG41B2 tailG41B3

private theorem tailG41B1 : (steps41.drop 40).any check41 = false :=
  groupFalse steps41 check41 40 40 partG41B1 tailG41B2

private theorem tailG41B0 : (steps41.drop 0).any check41 = false :=
  groupFalse steps41 check41 0 40 partG41B0 tailG41B1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem allG41B : steps41.any check41 = false :=
  groupStart steps41 check41 tailG41B0

private theorem childFalse41 : childCheck (rootSteps.getD 41 []) = false :=
  childOfGrand _ allG41B

private def steps43 := grandSteps (rootSteps.getD 43 [])
private noncomputable def check43 := grandCheck (rootSteps.getD 43 [])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG43B0 : ((steps43.drop 0).take 40).any check43 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG43B1 : ((steps43.drop 40).take 40).any check43 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG43B2 : ((steps43.drop 80).take 40).any check43 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG43B3 : ((steps43.drop 120).take 40).any check43 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG43B4 : ((steps43.drop 160).take 10).any check43 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem tailG43B5 : (steps43.drop 170).any check43 = false := by
  decide +kernel

private theorem tailG43B4 : (steps43.drop 160).any check43 = false :=
  groupFalse steps43 check43 160 10 partG43B4 tailG43B5

private theorem tailG43B3 : (steps43.drop 120).any check43 = false :=
  groupFalse steps43 check43 120 40 partG43B3 tailG43B4

private theorem tailG43B2 : (steps43.drop 80).any check43 = false :=
  groupFalse steps43 check43 80 40 partG43B2 tailG43B3

private theorem tailG43B1 : (steps43.drop 40).any check43 = false :=
  groupFalse steps43 check43 40 40 partG43B1 tailG43B2

private theorem tailG43B0 : (steps43.drop 0).any check43 = false :=
  groupFalse steps43 check43 0 40 partG43B0 tailG43B1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem allG43B : steps43.any check43 = false :=
  groupStart steps43 check43 tailG43B0

private theorem childFalse43 : childCheck (rootSteps.getD 43 []) = false :=
  childOfGrand _ allG43B

private def steps47 := grandSteps (rootSteps.getD 47 [])
private noncomputable def check47 := grandCheck (rootSteps.getD 47 [])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG47B0 : ((steps47.drop 0).take 40).any check47 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG47B1 : ((steps47.drop 40).take 40).any check47 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG47B2 : ((steps47.drop 80).take 40).any check47 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG47B3 : ((steps47.drop 120).take 40).any check47 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG47B4 : ((steps47.drop 160).take 2).any check47 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem tailG47B5 : (steps47.drop 162).any check47 = false := by
  decide +kernel

private theorem tailG47B4 : (steps47.drop 160).any check47 = false :=
  groupFalse steps47 check47 160 2 partG47B4 tailG47B5

private theorem tailG47B3 : (steps47.drop 120).any check47 = false :=
  groupFalse steps47 check47 120 40 partG47B3 tailG47B4

private theorem tailG47B2 : (steps47.drop 80).any check47 = false :=
  groupFalse steps47 check47 80 40 partG47B2 tailG47B3

private theorem tailG47B1 : (steps47.drop 40).any check47 = false :=
  groupFalse steps47 check47 40 40 partG47B1 tailG47B2

private theorem tailG47B0 : (steps47.drop 0).any check47 = false :=
  groupFalse steps47 check47 0 40 partG47B0 tailG47B1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem allG47B : steps47.any check47 = false :=
  groupStart steps47 check47 tailG47B0

private theorem childFalse47 : childCheck (rootSteps.getD 47 []) = false :=
  childOfGrand _ allG47B

private def steps51 := grandSteps (rootSteps.getD 51 [])
private noncomputable def check51 := grandCheck (rootSteps.getD 51 [])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG51B0 : ((steps51.drop 0).take 40).any check51 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG51B1 : ((steps51.drop 40).take 40).any check51 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG51B2 : ((steps51.drop 80).take 40).any check51 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG51B3 : ((steps51.drop 120).take 40).any check51 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG51B4 : ((steps51.drop 160).take 2).any check51 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem tailG51B5 : (steps51.drop 162).any check51 = false := by
  decide +kernel

private theorem tailG51B4 : (steps51.drop 160).any check51 = false :=
  groupFalse steps51 check51 160 2 partG51B4 tailG51B5

private theorem tailG51B3 : (steps51.drop 120).any check51 = false :=
  groupFalse steps51 check51 120 40 partG51B3 tailG51B4

private theorem tailG51B2 : (steps51.drop 80).any check51 = false :=
  groupFalse steps51 check51 80 40 partG51B2 tailG51B3

private theorem tailG51B1 : (steps51.drop 40).any check51 = false :=
  groupFalse steps51 check51 40 40 partG51B1 tailG51B2

private theorem tailG51B0 : (steps51.drop 0).any check51 = false :=
  groupFalse steps51 check51 0 40 partG51B0 tailG51B1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem allG51B : steps51.any check51 = false :=
  groupStart steps51 check51 tailG51B0

private theorem childFalse51 : childCheck (rootSteps.getD 51 []) = false :=
  childOfGrand _ allG51B

private def steps55 := grandSteps (rootSteps.getD 55 [])
private noncomputable def check55 := grandCheck (rootSteps.getD 55 [])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG55B0 : ((steps55.drop 0).take 40).any check55 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG55B1 : ((steps55.drop 40).take 40).any check55 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG55B2 : ((steps55.drop 80).take 40).any check55 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG55B3 : ((steps55.drop 120).take 40).any check55 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG55B4 : ((steps55.drop 160).take 2).any check55 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem tailG55B5 : (steps55.drop 162).any check55 = false := by
  decide +kernel

private theorem tailG55B4 : (steps55.drop 160).any check55 = false :=
  groupFalse steps55 check55 160 2 partG55B4 tailG55B5

private theorem tailG55B3 : (steps55.drop 120).any check55 = false :=
  groupFalse steps55 check55 120 40 partG55B3 tailG55B4

private theorem tailG55B2 : (steps55.drop 80).any check55 = false :=
  groupFalse steps55 check55 80 40 partG55B2 tailG55B3

private theorem tailG55B1 : (steps55.drop 40).any check55 = false :=
  groupFalse steps55 check55 40 40 partG55B1 tailG55B2

private theorem tailG55B0 : (steps55.drop 0).any check55 = false :=
  groupFalse steps55 check55 0 40 partG55B0 tailG55B1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem allG55B : steps55.any check55 = false :=
  groupStart steps55 check55 tailG55B0

private theorem childFalse55 : childCheck (rootSteps.getD 55 []) = false :=
  childOfGrand _ allG55B

private def steps59 := grandSteps (rootSteps.getD 59 [])
private noncomputable def check59 := grandCheck (rootSteps.getD 59 [])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG59B0 : ((steps59.drop 0).take 24).any check59 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG59B1 : ((steps59.drop 24).take 40).any check59 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG59B2 : ((steps59.drop 64).take 39).any check59 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG59B3 : ((steps59.drop 103).take 24).any check59 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG59B4 : ((steps59.drop 127).take 35).any check59 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem tailG59B5 : (steps59.drop 162).any check59 = false := by
  decide +kernel

private theorem tailG59B4 : (steps59.drop 127).any check59 = false :=
  groupFalse steps59 check59 127 35 partG59B4 tailG59B5

private theorem tailG59B3 : (steps59.drop 103).any check59 = false :=
  groupFalse steps59 check59 103 24 partG59B3 tailG59B4

private theorem tailG59B2 : (steps59.drop 64).any check59 = false :=
  groupFalse steps59 check59 64 39 partG59B2 tailG59B3

private theorem tailG59B1 : (steps59.drop 24).any check59 = false :=
  groupFalse steps59 check59 24 40 partG59B1 tailG59B2

private theorem tailG59B0 : (steps59.drop 0).any check59 = false :=
  groupFalse steps59 check59 0 24 partG59B0 tailG59B1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem allG59B : steps59.any check59 = false :=
  groupStart steps59 check59 tailG59B0

private theorem childFalse59 : childCheck (rootSteps.getD 59 []) = false :=
  childOfGrand _ allG59B

private def steps71 := grandSteps (rootSteps.getD 71 [])
private noncomputable def check71 := grandCheck (rootSteps.getD 71 [])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG71B0 : ((steps71.drop 0).take 40).any check71 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG71B1 : ((steps71.drop 40).take 40).any check71 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG71B2 : ((steps71.drop 80).take 40).any check71 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG71B3 : ((steps71.drop 120).take 40).any check71 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG71B4 : ((steps71.drop 160).take 2).any check71 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem tailG71B5 : (steps71.drop 162).any check71 = false := by
  decide +kernel

private theorem tailG71B4 : (steps71.drop 160).any check71 = false :=
  groupFalse steps71 check71 160 2 partG71B4 tailG71B5

private theorem tailG71B3 : (steps71.drop 120).any check71 = false :=
  groupFalse steps71 check71 120 40 partG71B3 tailG71B4

private theorem tailG71B2 : (steps71.drop 80).any check71 = false :=
  groupFalse steps71 check71 80 40 partG71B2 tailG71B3

private theorem tailG71B1 : (steps71.drop 40).any check71 = false :=
  groupFalse steps71 check71 40 40 partG71B1 tailG71B2

private theorem tailG71B0 : (steps71.drop 0).any check71 = false :=
  groupFalse steps71 check71 0 40 partG71B0 tailG71B1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem allG71B : steps71.any check71 = false :=
  groupStart steps71 check71 tailG71B0

private theorem childFalse71 : childCheck (rootSteps.getD 71 []) = false :=
  childOfGrand _ allG71B

private def steps75 := grandSteps (rootSteps.getD 75 [])
private noncomputable def check75 := grandCheck (rootSteps.getD 75 [])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG75B0 : ((steps75.drop 0).take 40).any check75 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG75B1 : ((steps75.drop 40).take 40).any check75 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG75B2 : ((steps75.drop 80).take 40).any check75 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG75B3 : ((steps75.drop 120).take 40).any check75 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG75B4 : ((steps75.drop 160).take 2).any check75 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem tailG75B5 : (steps75.drop 162).any check75 = false := by
  decide +kernel

private theorem tailG75B4 : (steps75.drop 160).any check75 = false :=
  groupFalse steps75 check75 160 2 partG75B4 tailG75B5

private theorem tailG75B3 : (steps75.drop 120).any check75 = false :=
  groupFalse steps75 check75 120 40 partG75B3 tailG75B4

private theorem tailG75B2 : (steps75.drop 80).any check75 = false :=
  groupFalse steps75 check75 80 40 partG75B2 tailG75B3

private theorem tailG75B1 : (steps75.drop 40).any check75 = false :=
  groupFalse steps75 check75 40 40 partG75B1 tailG75B2

private theorem tailG75B0 : (steps75.drop 0).any check75 = false :=
  groupFalse steps75 check75 0 40 partG75B0 tailG75B1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem allG75B : steps75.any check75 = false :=
  groupStart steps75 check75 tailG75B0

private theorem childFalse75 : childCheck (rootSteps.getD 75 []) = false :=
  childOfGrand _ allG75B

private def steps77 := grandSteps (rootSteps.getD 77 [])
private noncomputable def check77 := grandCheck (rootSteps.getD 77 [])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG77B0 : ((steps77.drop 0).take 40).any check77 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG77B1 : ((steps77.drop 40).take 40).any check77 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG77B2 : ((steps77.drop 80).take 40).any check77 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG77B3 : ((steps77.drop 120).take 40).any check77 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG77B4 : ((steps77.drop 160).take 10).any check77 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem tailG77B5 : (steps77.drop 170).any check77 = false := by
  decide +kernel

private theorem tailG77B4 : (steps77.drop 160).any check77 = false :=
  groupFalse steps77 check77 160 10 partG77B4 tailG77B5

private theorem tailG77B3 : (steps77.drop 120).any check77 = false :=
  groupFalse steps77 check77 120 40 partG77B3 tailG77B4

private theorem tailG77B2 : (steps77.drop 80).any check77 = false :=
  groupFalse steps77 check77 80 40 partG77B2 tailG77B3

private theorem tailG77B1 : (steps77.drop 40).any check77 = false :=
  groupFalse steps77 check77 40 40 partG77B1 tailG77B2

private theorem tailG77B0 : (steps77.drop 0).any check77 = false :=
  groupFalse steps77 check77 0 40 partG77B0 tailG77B1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem allG77B : steps77.any check77 = false :=
  groupStart steps77 check77 tailG77B0

private theorem childFalse77 : childCheck (rootSteps.getD 77 []) = false :=
  childOfGrand _ allG77B

private def steps81 := grandSteps (rootSteps.getD 81 [])
private noncomputable def check81 := grandCheck (rootSteps.getD 81 [])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG81B0 : ((steps81.drop 0).take 7).any check81 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG81B1 : ((steps81.drop 7).take 26).any check81 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG81B2 : ((steps81.drop 33).take 32).any check81 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG81B3 : ((steps81.drop 65).take 22).any check81 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG81B4 : ((steps81.drop 87).take 18).any check81 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG81B5 : ((steps81.drop 105).take 12).any check81 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG81B6 : ((steps81.drop 117).take 40).any check81 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG81B7 : ((steps81.drop 157).take 5).any check81 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem tailG81B8 : (steps81.drop 162).any check81 = false := by
  decide +kernel

private theorem tailG81B7 : (steps81.drop 157).any check81 = false :=
  groupFalse steps81 check81 157 5 partG81B7 tailG81B8

private theorem tailG81B6 : (steps81.drop 117).any check81 = false :=
  groupFalse steps81 check81 117 40 partG81B6 tailG81B7

private theorem tailG81B5 : (steps81.drop 105).any check81 = false :=
  groupFalse steps81 check81 105 12 partG81B5 tailG81B6

private theorem tailG81B4 : (steps81.drop 87).any check81 = false :=
  groupFalse steps81 check81 87 18 partG81B4 tailG81B5

private theorem tailG81B3 : (steps81.drop 65).any check81 = false :=
  groupFalse steps81 check81 65 22 partG81B3 tailG81B4

private theorem tailG81B2 : (steps81.drop 33).any check81 = false :=
  groupFalse steps81 check81 33 32 partG81B2 tailG81B3

private theorem tailG81B1 : (steps81.drop 7).any check81 = false :=
  groupFalse steps81 check81 7 26 partG81B1 tailG81B2

private theorem tailG81B0 : (steps81.drop 0).any check81 = false :=
  groupFalse steps81 check81 0 7 partG81B0 tailG81B1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem allG81B : steps81.any check81 = false :=
  groupStart steps81 check81 tailG81B0

private theorem childFalse81 : childCheck (rootSteps.getD 81 []) = false :=
  childOfGrand _ allG81B

private def steps85 := grandSteps (rootSteps.getD 85 [])
private noncomputable def check85 := grandCheck (rootSteps.getD 85 [])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG85B0 : ((steps85.drop 0).take 33).any check85 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG85B1 : ((steps85.drop 33).take 28).any check85 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG85B2 : ((steps85.drop 61).take 12).any check85 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG85B3 : ((steps85.drop 73).take 34).any check85 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG85B4 : ((steps85.drop 107).take 40).any check85 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG85B5 : ((steps85.drop 147).take 15).any check85 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem tailG85B6 : (steps85.drop 162).any check85 = false := by
  decide +kernel

private theorem tailG85B5 : (steps85.drop 147).any check85 = false :=
  groupFalse steps85 check85 147 15 partG85B5 tailG85B6

private theorem tailG85B4 : (steps85.drop 107).any check85 = false :=
  groupFalse steps85 check85 107 40 partG85B4 tailG85B5

private theorem tailG85B3 : (steps85.drop 73).any check85 = false :=
  groupFalse steps85 check85 73 34 partG85B3 tailG85B4

private theorem tailG85B2 : (steps85.drop 61).any check85 = false :=
  groupFalse steps85 check85 61 12 partG85B2 tailG85B3

private theorem tailG85B1 : (steps85.drop 33).any check85 = false :=
  groupFalse steps85 check85 33 28 partG85B1 tailG85B2

private theorem tailG85B0 : (steps85.drop 0).any check85 = false :=
  groupFalse steps85 check85 0 33 partG85B0 tailG85B1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem allG85B : steps85.any check85 = false :=
  groupStart steps85 check85 tailG85B0

private theorem childFalse85 : childCheck (rootSteps.getD 85 []) = false :=
  childOfGrand _ allG85B

private def steps95 := grandSteps (rootSteps.getD 95 [])
private noncomputable def check95 := grandCheck (rootSteps.getD 95 [])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG95B0 : ((steps95.drop 0).take 11).any check95 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG95B1 : ((steps95.drop 11).take 16).any check95 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG95B2 : ((steps95.drop 27).take 2).any check95 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG95B3 : ((steps95.drop 29).take 4).any check95 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG95B4 : ((steps95.drop 33).take 8).any check95 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG95B5 : ((steps95.drop 41).take 12).any check95 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG95B6 : ((steps95.drop 53).take 6).any check95 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG95B7 : ((steps95.drop 59).take 12).any check95 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG95B8 : ((steps95.drop 71).take 30).any check95 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG95B9 : ((steps95.drop 101).take 21).any check95 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG95B10 : ((steps95.drop 122).take 2).any check95 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem tailG95B11 : (steps95.drop 124).any check95 = false := by
  decide +kernel

private theorem tailG95B10 : (steps95.drop 122).any check95 = false :=
  groupFalse steps95 check95 122 2 partG95B10 tailG95B11

private theorem tailG95B9 : (steps95.drop 101).any check95 = false :=
  groupFalse steps95 check95 101 21 partG95B9 tailG95B10

private theorem tailG95B8 : (steps95.drop 71).any check95 = false :=
  groupFalse steps95 check95 71 30 partG95B8 tailG95B9

private theorem tailG95B7 : (steps95.drop 59).any check95 = false :=
  groupFalse steps95 check95 59 12 partG95B7 tailG95B8

private theorem tailG95B6 : (steps95.drop 53).any check95 = false :=
  groupFalse steps95 check95 53 6 partG95B6 tailG95B7

private theorem tailG95B5 : (steps95.drop 41).any check95 = false :=
  groupFalse steps95 check95 41 12 partG95B5 tailG95B6

private theorem tailG95B4 : (steps95.drop 33).any check95 = false :=
  groupFalse steps95 check95 33 8 partG95B4 tailG95B5

private theorem tailG95B3 : (steps95.drop 29).any check95 = false :=
  groupFalse steps95 check95 29 4 partG95B3 tailG95B4

private theorem tailG95B2 : (steps95.drop 27).any check95 = false :=
  groupFalse steps95 check95 27 2 partG95B2 tailG95B3

private theorem tailG95B1 : (steps95.drop 11).any check95 = false :=
  groupFalse steps95 check95 11 16 partG95B1 tailG95B2

private theorem tailG95B0 : (steps95.drop 0).any check95 = false :=
  groupFalse steps95 check95 0 11 partG95B0 tailG95B1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem allG95B : steps95.any check95 = false :=
  groupStart steps95 check95 tailG95B0

private theorem childFalse95 : childCheck (rootSteps.getD 95 []) = false :=
  childOfGrand _ allG95B

private def steps97 := grandSteps (rootSteps.getD 97 [])
private noncomputable def check97 := grandCheck (rootSteps.getD 97 [])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG97B0 : ((steps97.drop 0).take 40).any check97 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG97B1 : ((steps97.drop 40).take 40).any check97 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG97B2 : ((steps97.drop 80).take 40).any check97 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG97B3 : ((steps97.drop 120).take 30).any check97 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG97B4 : ((steps97.drop 150).take 12).any check97 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem tailG97B5 : (steps97.drop 162).any check97 = false := by
  decide +kernel

private theorem tailG97B4 : (steps97.drop 150).any check97 = false :=
  groupFalse steps97 check97 150 12 partG97B4 tailG97B5

private theorem tailG97B3 : (steps97.drop 120).any check97 = false :=
  groupFalse steps97 check97 120 30 partG97B3 tailG97B4

private theorem tailG97B2 : (steps97.drop 80).any check97 = false :=
  groupFalse steps97 check97 80 40 partG97B2 tailG97B3

private theorem tailG97B1 : (steps97.drop 40).any check97 = false :=
  groupFalse steps97 check97 40 40 partG97B1 tailG97B2

private theorem tailG97B0 : (steps97.drop 0).any check97 = false :=
  groupFalse steps97 check97 0 40 partG97B0 tailG97B1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem allG97B : steps97.any check97 = false :=
  groupStart steps97 check97 tailG97B0

private theorem childFalse97 : childCheck (rootSteps.getD 97 []) = false :=
  childOfGrand _ allG97B

private def steps115 := grandSteps (rootSteps.getD 115 [])
private noncomputable def check115 := grandCheck (rootSteps.getD 115 [])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG115B0 : ((steps115.drop 0).take 40).any check115 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG115B1 : ((steps115.drop 40).take 40).any check115 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG115B2 : ((steps115.drop 80).take 40).any check115 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG115B3 : ((steps115.drop 120).take 40).any check115 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG115B4 : ((steps115.drop 160).take 2).any check115 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem tailG115B5 : (steps115.drop 162).any check115 = false := by
  decide +kernel

private theorem tailG115B4 : (steps115.drop 160).any check115 = false :=
  groupFalse steps115 check115 160 2 partG115B4 tailG115B5

private theorem tailG115B3 : (steps115.drop 120).any check115 = false :=
  groupFalse steps115 check115 120 40 partG115B3 tailG115B4

private theorem tailG115B2 : (steps115.drop 80).any check115 = false :=
  groupFalse steps115 check115 80 40 partG115B2 tailG115B3

private theorem tailG115B1 : (steps115.drop 40).any check115 = false :=
  groupFalse steps115 check115 40 40 partG115B1 tailG115B2

private theorem tailG115B0 : (steps115.drop 0).any check115 = false :=
  groupFalse steps115 check115 0 40 partG115B0 tailG115B1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem allG115B : steps115.any check115 = false :=
  groupStart steps115 check115 tailG115B0

private theorem childFalse115 : childCheck (rootSteps.getD 115 []) = false :=
  childOfGrand _ allG115B

private def steps119 := grandSteps (rootSteps.getD 119 [])
private noncomputable def check119 := grandCheck (rootSteps.getD 119 [])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG119B0 : ((steps119.drop 0).take 40).any check119 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG119B1 : ((steps119.drop 40).take 40).any check119 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG119B2 : ((steps119.drop 80).take 40).any check119 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG119B3 : ((steps119.drop 120).take 40).any check119 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG119B4 : ((steps119.drop 160).take 2).any check119 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem tailG119B5 : (steps119.drop 162).any check119 = false := by
  decide +kernel

private theorem tailG119B4 : (steps119.drop 160).any check119 = false :=
  groupFalse steps119 check119 160 2 partG119B4 tailG119B5

private theorem tailG119B3 : (steps119.drop 120).any check119 = false :=
  groupFalse steps119 check119 120 40 partG119B3 tailG119B4

private theorem tailG119B2 : (steps119.drop 80).any check119 = false :=
  groupFalse steps119 check119 80 40 partG119B2 tailG119B3

private theorem tailG119B1 : (steps119.drop 40).any check119 = false :=
  groupFalse steps119 check119 40 40 partG119B1 tailG119B2

private theorem tailG119B0 : (steps119.drop 0).any check119 = false :=
  groupFalse steps119 check119 0 40 partG119B0 tailG119B1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem allG119B : steps119.any check119 = false :=
  groupStart steps119 check119 tailG119B0

private theorem childFalse119 : childCheck (rootSteps.getD 119 []) = false :=
  childOfGrand _ allG119B

private def steps131 := grandSteps (rootSteps.getD 131 [])
private noncomputable def check131 := grandCheck (rootSteps.getD 131 [])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG131B0 : ((steps131.drop 0).take 40).any check131 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG131B1 : ((steps131.drop 40).take 40).any check131 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG131B2 : ((steps131.drop 80).take 40).any check131 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG131B3 : ((steps131.drop 120).take 40).any check131 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partG131B4 : ((steps131.drop 160).take 10).any check131 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem tailG131B5 : (steps131.drop 170).any check131 = false := by
  decide +kernel

private theorem tailG131B4 : (steps131.drop 160).any check131 = false :=
  groupFalse steps131 check131 160 10 partG131B4 tailG131B5

private theorem tailG131B3 : (steps131.drop 120).any check131 = false :=
  groupFalse steps131 check131 120 40 partG131B3 tailG131B4

private theorem tailG131B2 : (steps131.drop 80).any check131 = false :=
  groupFalse steps131 check131 80 40 partG131B2 tailG131B3

private theorem tailG131B1 : (steps131.drop 40).any check131 = false :=
  groupFalse steps131 check131 40 40 partG131B1 tailG131B2

private theorem tailG131B0 : (steps131.drop 0).any check131 = false :=
  groupFalse steps131 check131 0 40 partG131B0 tailG131B1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem allG131B : steps131.any check131 = false :=
  groupStart steps131 check131 tailG131B0

private theorem childFalse131 : childCheck (rootSteps.getD 131 []) = false :=
  childOfGrand _ allG131B

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot0 : ((rootSteps.drop 0).take 1).any childCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot1 : ((rootSteps.drop 1).take 1).any childCheck = false := by
  have only : (rootSteps.drop 1).take 1 = [rootSteps.getD 1 []] := by decide +kernel
  rw [only]
  simpa only [List.any_cons, List.any_nil, Bool.or_false] using childFalse1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot2 : ((rootSteps.drop 2).take 3).any childCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot3 : ((rootSteps.drop 5).take 1).any childCheck = false := by
  have only : (rootSteps.drop 5).take 1 = [rootSteps.getD 5 []] := by decide +kernel
  rw [only]
  simpa only [List.any_cons, List.any_nil, Bool.or_false] using childFalse5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot4 : ((rootSteps.drop 6).take 3).any childCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot5 : ((rootSteps.drop 9).take 1).any childCheck = false := by
  have only : (rootSteps.drop 9).take 1 = [rootSteps.getD 9 []] := by decide +kernel
  rw [only]
  simpa only [List.any_cons, List.any_nil, Bool.or_false] using childFalse9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot6 : ((rootSteps.drop 10).take 3).any childCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot7 : ((rootSteps.drop 13).take 1).any childCheck = false := by
  have only : (rootSteps.drop 13).take 1 = [rootSteps.getD 13 []] := by decide +kernel
  rw [only]
  simpa only [List.any_cons, List.any_nil, Bool.or_false] using childFalse13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot8 : ((rootSteps.drop 14).take 3).any childCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot9 : ((rootSteps.drop 17).take 1).any childCheck = false := by
  have only : (rootSteps.drop 17).take 1 = [rootSteps.getD 17 []] := by decide +kernel
  rw [only]
  simpa only [List.any_cons, List.any_nil, Bool.or_false] using childFalse17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot10 : ((rootSteps.drop 18).take 3).any childCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot11 : ((rootSteps.drop 21).take 1).any childCheck = false := by
  have only : (rootSteps.drop 21).take 1 = [rootSteps.getD 21 []] := by decide +kernel
  rw [only]
  simpa only [List.any_cons, List.any_nil, Bool.or_false] using childFalse21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot12 : ((rootSteps.drop 22).take 3).any childCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot13 : ((rootSteps.drop 25).take 1).any childCheck = false := by
  have only : (rootSteps.drop 25).take 1 = [rootSteps.getD 25 []] := by decide +kernel
  rw [only]
  simpa only [List.any_cons, List.any_nil, Bool.or_false] using childFalse25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot14 : ((rootSteps.drop 26).take 5).any childCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot15 : ((rootSteps.drop 31).take 1).any childCheck = false := by
  have only : (rootSteps.drop 31).take 1 = [rootSteps.getD 31 []] := by decide +kernel
  rw [only]
  simpa only [List.any_cons, List.any_nil, Bool.or_false] using childFalse31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot16 : ((rootSteps.drop 32).take 5).any childCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot17 : ((rootSteps.drop 37).take 1).any childCheck = false := by
  have only : (rootSteps.drop 37).take 1 = [rootSteps.getD 37 []] := by decide +kernel
  rw [only]
  simpa only [List.any_cons, List.any_nil, Bool.or_false] using childFalse37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot18 : ((rootSteps.drop 38).take 1).any childCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot19 : ((rootSteps.drop 39).take 1).any childCheck = false := by
  have only : (rootSteps.drop 39).take 1 = [rootSteps.getD 39 []] := by decide +kernel
  rw [only]
  simpa only [List.any_cons, List.any_nil, Bool.or_false] using childFalse39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot20 : ((rootSteps.drop 40).take 1).any childCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot21 : ((rootSteps.drop 41).take 1).any childCheck = false := by
  have only : (rootSteps.drop 41).take 1 = [rootSteps.getD 41 []] := by decide +kernel
  rw [only]
  simpa only [List.any_cons, List.any_nil, Bool.or_false] using childFalse41

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot22 : ((rootSteps.drop 42).take 1).any childCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot23 : ((rootSteps.drop 43).take 1).any childCheck = false := by
  have only : (rootSteps.drop 43).take 1 = [rootSteps.getD 43 []] := by decide +kernel
  rw [only]
  simpa only [List.any_cons, List.any_nil, Bool.or_false] using childFalse43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot24 : ((rootSteps.drop 44).take 3).any childCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot25 : ((rootSteps.drop 47).take 1).any childCheck = false := by
  have only : (rootSteps.drop 47).take 1 = [rootSteps.getD 47 []] := by decide +kernel
  rw [only]
  simpa only [List.any_cons, List.any_nil, Bool.or_false] using childFalse47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot26 : ((rootSteps.drop 48).take 3).any childCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot27 : ((rootSteps.drop 51).take 1).any childCheck = false := by
  have only : (rootSteps.drop 51).take 1 = [rootSteps.getD 51 []] := by decide +kernel
  rw [only]
  simpa only [List.any_cons, List.any_nil, Bool.or_false] using childFalse51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot28 : ((rootSteps.drop 52).take 3).any childCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot29 : ((rootSteps.drop 55).take 1).any childCheck = false := by
  have only : (rootSteps.drop 55).take 1 = [rootSteps.getD 55 []] := by decide +kernel
  rw [only]
  simpa only [List.any_cons, List.any_nil, Bool.or_false] using childFalse55

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot30 : ((rootSteps.drop 56).take 3).any childCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot31 : ((rootSteps.drop 59).take 1).any childCheck = false := by
  have only : (rootSteps.drop 59).take 1 = [rootSteps.getD 59 []] := by decide +kernel
  rw [only]
  simpa only [List.any_cons, List.any_nil, Bool.or_false] using childFalse59

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot32 : ((rootSteps.drop 60).take 11).any childCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot33 : ((rootSteps.drop 71).take 1).any childCheck = false := by
  have only : (rootSteps.drop 71).take 1 = [rootSteps.getD 71 []] := by decide +kernel
  rw [only]
  simpa only [List.any_cons, List.any_nil, Bool.or_false] using childFalse71

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot34 : ((rootSteps.drop 72).take 3).any childCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot35 : ((rootSteps.drop 75).take 1).any childCheck = false := by
  have only : (rootSteps.drop 75).take 1 = [rootSteps.getD 75 []] := by decide +kernel
  rw [only]
  simpa only [List.any_cons, List.any_nil, Bool.or_false] using childFalse75

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot36 : ((rootSteps.drop 76).take 1).any childCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot37 : ((rootSteps.drop 77).take 1).any childCheck = false := by
  have only : (rootSteps.drop 77).take 1 = [rootSteps.getD 77 []] := by decide +kernel
  rw [only]
  simpa only [List.any_cons, List.any_nil, Bool.or_false] using childFalse77

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot38 : ((rootSteps.drop 78).take 3).any childCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot39 : ((rootSteps.drop 81).take 1).any childCheck = false := by
  have only : (rootSteps.drop 81).take 1 = [rootSteps.getD 81 []] := by decide +kernel
  rw [only]
  simpa only [List.any_cons, List.any_nil, Bool.or_false] using childFalse81

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot40 : ((rootSteps.drop 82).take 3).any childCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot41 : ((rootSteps.drop 85).take 1).any childCheck = false := by
  have only : (rootSteps.drop 85).take 1 = [rootSteps.getD 85 []] := by decide +kernel
  rw [only]
  simpa only [List.any_cons, List.any_nil, Bool.or_false] using childFalse85

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot42 : ((rootSteps.drop 86).take 9).any childCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot43 : ((rootSteps.drop 95).take 1).any childCheck = false := by
  have only : (rootSteps.drop 95).take 1 = [rootSteps.getD 95 []] := by decide +kernel
  rw [only]
  simpa only [List.any_cons, List.any_nil, Bool.or_false] using childFalse95

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot44 : ((rootSteps.drop 96).take 1).any childCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot45 : ((rootSteps.drop 97).take 1).any childCheck = false := by
  have only : (rootSteps.drop 97).take 1 = [rootSteps.getD 97 []] := by decide +kernel
  rw [only]
  simpa only [List.any_cons, List.any_nil, Bool.or_false] using childFalse97

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot46 : ((rootSteps.drop 98).take 4).any childCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot47 : ((rootSteps.drop 102).take 1).any childCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot48 : ((rootSteps.drop 103).take 1).any childCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot49 : ((rootSteps.drop 104).take 11).any childCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot50 : ((rootSteps.drop 115).take 1).any childCheck = false := by
  have only : (rootSteps.drop 115).take 1 = [rootSteps.getD 115 []] := by decide +kernel
  rw [only]
  simpa only [List.any_cons, List.any_nil, Bool.or_false] using childFalse115

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot51 : ((rootSteps.drop 116).take 3).any childCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot52 : ((rootSteps.drop 119).take 1).any childCheck = false := by
  have only : (rootSteps.drop 119).take 1 = [rootSteps.getD 119 []] := by decide +kernel
  rw [only]
  simpa only [List.any_cons, List.any_nil, Bool.or_false] using childFalse119

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot53 : ((rootSteps.drop 120).take 11).any childCheck = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem partRoot54 : ((rootSteps.drop 131).take 1).any childCheck = false := by
  have only : (rootSteps.drop 131).take 1 = [rootSteps.getD 131 []] := by decide +kernel
  rw [only]
  simpa only [List.any_cons, List.any_nil, Bool.or_false] using childFalse131

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem tailRoot55 : (rootSteps.drop 132).any childCheck = false := by
  decide +kernel

private theorem tailRoot54 : (rootSteps.drop 131).any childCheck = false :=
  groupFalse rootSteps childCheck 131 1 partRoot54 tailRoot55

private theorem tailRoot53 : (rootSteps.drop 120).any childCheck = false :=
  groupFalse rootSteps childCheck 120 11 partRoot53 tailRoot54

private theorem tailRoot52 : (rootSteps.drop 119).any childCheck = false :=
  groupFalse rootSteps childCheck 119 1 partRoot52 tailRoot53

private theorem tailRoot51 : (rootSteps.drop 116).any childCheck = false :=
  groupFalse rootSteps childCheck 116 3 partRoot51 tailRoot52

private theorem tailRoot50 : (rootSteps.drop 115).any childCheck = false :=
  groupFalse rootSteps childCheck 115 1 partRoot50 tailRoot51

private theorem tailRoot49 : (rootSteps.drop 104).any childCheck = false :=
  groupFalse rootSteps childCheck 104 11 partRoot49 tailRoot50

private theorem tailRoot48 : (rootSteps.drop 103).any childCheck = false :=
  groupFalse rootSteps childCheck 103 1 partRoot48 tailRoot49

private theorem tailRoot47 : (rootSteps.drop 102).any childCheck = false :=
  groupFalse rootSteps childCheck 102 1 partRoot47 tailRoot48

private theorem tailRoot46 : (rootSteps.drop 98).any childCheck = false :=
  groupFalse rootSteps childCheck 98 4 partRoot46 tailRoot47

private theorem tailRoot45 : (rootSteps.drop 97).any childCheck = false :=
  groupFalse rootSteps childCheck 97 1 partRoot45 tailRoot46

private theorem tailRoot44 : (rootSteps.drop 96).any childCheck = false :=
  groupFalse rootSteps childCheck 96 1 partRoot44 tailRoot45

private theorem tailRoot43 : (rootSteps.drop 95).any childCheck = false :=
  groupFalse rootSteps childCheck 95 1 partRoot43 tailRoot44

private theorem tailRoot42 : (rootSteps.drop 86).any childCheck = false :=
  groupFalse rootSteps childCheck 86 9 partRoot42 tailRoot43

private theorem tailRoot41 : (rootSteps.drop 85).any childCheck = false :=
  groupFalse rootSteps childCheck 85 1 partRoot41 tailRoot42

private theorem tailRoot40 : (rootSteps.drop 82).any childCheck = false :=
  groupFalse rootSteps childCheck 82 3 partRoot40 tailRoot41

private theorem tailRoot39 : (rootSteps.drop 81).any childCheck = false :=
  groupFalse rootSteps childCheck 81 1 partRoot39 tailRoot40

private theorem tailRoot38 : (rootSteps.drop 78).any childCheck = false :=
  groupFalse rootSteps childCheck 78 3 partRoot38 tailRoot39

private theorem tailRoot37 : (rootSteps.drop 77).any childCheck = false :=
  groupFalse rootSteps childCheck 77 1 partRoot37 tailRoot38

private theorem tailRoot36 : (rootSteps.drop 76).any childCheck = false :=
  groupFalse rootSteps childCheck 76 1 partRoot36 tailRoot37

private theorem tailRoot35 : (rootSteps.drop 75).any childCheck = false :=
  groupFalse rootSteps childCheck 75 1 partRoot35 tailRoot36

private theorem tailRoot34 : (rootSteps.drop 72).any childCheck = false :=
  groupFalse rootSteps childCheck 72 3 partRoot34 tailRoot35

private theorem tailRoot33 : (rootSteps.drop 71).any childCheck = false :=
  groupFalse rootSteps childCheck 71 1 partRoot33 tailRoot34

private theorem tailRoot32 : (rootSteps.drop 60).any childCheck = false :=
  groupFalse rootSteps childCheck 60 11 partRoot32 tailRoot33

private theorem tailRoot31 : (rootSteps.drop 59).any childCheck = false :=
  groupFalse rootSteps childCheck 59 1 partRoot31 tailRoot32

private theorem tailRoot30 : (rootSteps.drop 56).any childCheck = false :=
  groupFalse rootSteps childCheck 56 3 partRoot30 tailRoot31

private theorem tailRoot29 : (rootSteps.drop 55).any childCheck = false :=
  groupFalse rootSteps childCheck 55 1 partRoot29 tailRoot30

private theorem tailRoot28 : (rootSteps.drop 52).any childCheck = false :=
  groupFalse rootSteps childCheck 52 3 partRoot28 tailRoot29

private theorem tailRoot27 : (rootSteps.drop 51).any childCheck = false :=
  groupFalse rootSteps childCheck 51 1 partRoot27 tailRoot28

private theorem tailRoot26 : (rootSteps.drop 48).any childCheck = false :=
  groupFalse rootSteps childCheck 48 3 partRoot26 tailRoot27

private theorem tailRoot25 : (rootSteps.drop 47).any childCheck = false :=
  groupFalse rootSteps childCheck 47 1 partRoot25 tailRoot26

private theorem tailRoot24 : (rootSteps.drop 44).any childCheck = false :=
  groupFalse rootSteps childCheck 44 3 partRoot24 tailRoot25

private theorem tailRoot23 : (rootSteps.drop 43).any childCheck = false :=
  groupFalse rootSteps childCheck 43 1 partRoot23 tailRoot24

private theorem tailRoot22 : (rootSteps.drop 42).any childCheck = false :=
  groupFalse rootSteps childCheck 42 1 partRoot22 tailRoot23

private theorem tailRoot21 : (rootSteps.drop 41).any childCheck = false :=
  groupFalse rootSteps childCheck 41 1 partRoot21 tailRoot22

private theorem tailRoot20 : (rootSteps.drop 40).any childCheck = false :=
  groupFalse rootSteps childCheck 40 1 partRoot20 tailRoot21

private theorem tailRoot19 : (rootSteps.drop 39).any childCheck = false :=
  groupFalse rootSteps childCheck 39 1 partRoot19 tailRoot20

private theorem tailRoot18 : (rootSteps.drop 38).any childCheck = false :=
  groupFalse rootSteps childCheck 38 1 partRoot18 tailRoot19

private theorem tailRoot17 : (rootSteps.drop 37).any childCheck = false :=
  groupFalse rootSteps childCheck 37 1 partRoot17 tailRoot18

private theorem tailRoot16 : (rootSteps.drop 32).any childCheck = false :=
  groupFalse rootSteps childCheck 32 5 partRoot16 tailRoot17

private theorem tailRoot15 : (rootSteps.drop 31).any childCheck = false :=
  groupFalse rootSteps childCheck 31 1 partRoot15 tailRoot16

private theorem tailRoot14 : (rootSteps.drop 26).any childCheck = false :=
  groupFalse rootSteps childCheck 26 5 partRoot14 tailRoot15

private theorem tailRoot13 : (rootSteps.drop 25).any childCheck = false :=
  groupFalse rootSteps childCheck 25 1 partRoot13 tailRoot14

private theorem tailRoot12 : (rootSteps.drop 22).any childCheck = false :=
  groupFalse rootSteps childCheck 22 3 partRoot12 tailRoot13

private theorem tailRoot11 : (rootSteps.drop 21).any childCheck = false :=
  groupFalse rootSteps childCheck 21 1 partRoot11 tailRoot12

private theorem tailRoot10 : (rootSteps.drop 18).any childCheck = false :=
  groupFalse rootSteps childCheck 18 3 partRoot10 tailRoot11

private theorem tailRoot9 : (rootSteps.drop 17).any childCheck = false :=
  groupFalse rootSteps childCheck 17 1 partRoot9 tailRoot10

private theorem tailRoot8 : (rootSteps.drop 14).any childCheck = false :=
  groupFalse rootSteps childCheck 14 3 partRoot8 tailRoot9

private theorem tailRoot7 : (rootSteps.drop 13).any childCheck = false :=
  groupFalse rootSteps childCheck 13 1 partRoot7 tailRoot8

private theorem tailRoot6 : (rootSteps.drop 10).any childCheck = false :=
  groupFalse rootSteps childCheck 10 3 partRoot6 tailRoot7

private theorem tailRoot5 : (rootSteps.drop 9).any childCheck = false :=
  groupFalse rootSteps childCheck 9 1 partRoot5 tailRoot6

private theorem tailRoot4 : (rootSteps.drop 6).any childCheck = false :=
  groupFalse rootSteps childCheck 6 3 partRoot4 tailRoot5

private theorem tailRoot3 : (rootSteps.drop 5).any childCheck = false :=
  groupFalse rootSteps childCheck 5 1 partRoot3 tailRoot4

private theorem tailRoot2 : (rootSteps.drop 2).any childCheck = false :=
  groupFalse rootSteps childCheck 2 3 partRoot2 tailRoot3

private theorem tailRoot1 : (rootSteps.drop 1).any childCheck = false :=
  groupFalse rootSteps childCheck 1 1 partRoot1 tailRoot2

private theorem tailRoot0 : (rootSteps.drop 0).any childCheck = false :=
  groupFalse rootSteps childCheck 0 1 partRoot0 tailRoot1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem allRoot : rootSteps.any childCheck = false :=
  groupStart rootSteps childCheck tailRoot0

private theorem noFull9 :
    guardedSearch constantGuard dom_63 clipMask (goal_63 &&& clipMask) (maskP testPairs.length) 9 1 searchRoots = false :=
  no9_of_children allRoot

theorem lower : ∀ t, HasCircuitSize 6 targetFunction t → 10 ≤ t :=
  lowerFromReplay noFull9

theorem replacement (s : Nat)
    (hs : HasCircuitSize 6 targetFunction s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧
      ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = targetFunction x :=
  ⟨witness, witnessMono, lower s hs, witnessCorrect⟩

end PEqualNP.Outside.L_meta_82763

theorem PEqualNP.Outside.L_meta_82763 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3936929928 * 2 ^ 32 + 3902851200) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3936929928 * 2 ^ 32 + 3902851200) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s hs
  exact PEqualNP.Outside.L_meta_82763.replacement s hs
