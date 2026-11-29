import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_77248__k10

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



def targetTable : Nat := 16918027949843193856
def targetFunction (x : Fin 6 → Bool) : Bool := targetTable.testBit (tableIndex x)

def testPairs : List (Nat × Nat) := [(58, 59), (36, 38), (11, 15), (17, 25), (7, 23), (22, 54), (14, 13), (53, 19),
 (22, 30), (11, 43), (58, 38), (41, 57), (34, 35), (28, 30), (60, 25), (53, 13),
 (41, 43), (41, 45), (12, 13), (37, 45), (50, 54), (11, 25), (7, 38), (18, 19),
 (60, 38), (14, 30), (17, 19), (58, 35), (7, 35), (60, 61), (14, 38), (3, 19),
 (58, 30), (49, 35), (7, 15), (58, 57), (53, 57), (53, 55), (28, 13), (11, 13),
 (34, 38), (6, 38), (24, 25), (26, 30), (50, 19), (22, 23), (37, 38), (49, 25),
 (11, 19), (22, 38), (44, 13), (7, 13), (26, 19), (9, 13), (42, 43), (42, 46),
 (44, 46), (53, 23), (53, 61), (3, 35), (7, 19), (9, 25), (52, 54)]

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
  | 0, 0 => 0x176de5601712700015aa2b3014603ba012bff02012b3412012885b20123fc1d0121e7ae0114c7c70108746300f8141300f304a000f1d39800e57ba100e231fd00de8aae00d5b94700ca94d500b8489c00b5d60500ae5a2e0091d377007cc4900075d02b006434b7003c9063003a08e600167ad000152292000b0abc0007629b
  | 0, 1 => 0x2a7ca5b02a5169b02a0a6bb029be94f029a217d0296e91a02900b5a0281f8c7026f9d44026e8fb5026e2d15026e2d150263566e025ca0230258045e024dc441024c74c9024a736b02323e8b020999d001e17eaa01cb416901c9facc01c4c66601b6763a01b17d1901a992a20196ac5f01966e04018ac79e017fc7da0178d490
  | 0, 2 => 0x445cb100440e83b043da8b00436a7da04258b4d0403985103fa29b303f7563203d5f0a103b9cf2503b0c4e403afe22c03a258e9039629de03882d37037516ad03746d6b036faf95036bb4f103684ec2035f5f2803576ec6034ef18c032ab821031e57920309f57402fe44f202ecd51a02e16bd402dc954502cf3b9c02bee331
  | 0, 3 => 0x55e1ec30558aaca0558a12f055897b705564f5a0553b32605530c6c0535367b05285a71051df692051d2447051ca92d051bdace050ea4d304f30e4804da298504d26ed204ce6ad004c41e5104aa2f5204a41b2304a04ab7049b86930499ab1604998d72047a57ec04780b720468224b0465ab4004612975045b0054044bdf2f
  | 0, 4 => 0x6f245b506ec83df06bf56b106bc1a7306bae391066b8b9a065fc802065e24c20656d207064fa286064f1d1d0641fde4062bd7f005fc238605f24a6505ee1d9105e1002805d4256f05d199ea05c3fd3105c3ea1205a9fa6d05a9e8f605a81aad05a809b1059a2c2a0572c823056ebdb4056dc4ea056871e60566374d055f6257
  | 0, 5 => 0x8802af3087f2dc90870ea60086a47a50851f21e084242d1083a1b44083059b4081e11b3081790cb07fc30ab07f59db807ed257707daa3d807daa0cb07d7140207c9e0cf07bdc43a07ba3cc407b1fdb9079dd41e078cbb9e0782d1780775b6d10764d9e2075a766607578ded074f2856073c78c10731320b071e8b08070889be
  | 0, 6 => 0xa53b8bc0a369e120a290c070a1f2ced0a162ffe09ea16fb09dcf7fa09d8adc309d2770e09ca25ac09c6ff3c09abe6f3098e2f27098e1b210987d0ce098041690961b4010960bef6095c8e620953f85a0943291d09182ffd09056caf0901e5390900c47408f3062108c5f6af08b7179708a2cf49089d2a5a089c280f089ab485
  | 0, 7 => 0xb9198360b7ed4970b7df0e40b688f560b5f5b060b4f2aca0b40b0420b39a0e80b2d67390b1abbf60b1535b00b00c3ae0af864dd0ae6c0480ad84fc30acf82a10ac9ffd60ac7a7bd0ac420470ab5e0800ab3f96f0ab0ab670ab092170aa5c16f0a8b688a0a8b5eca0a89a4d20a8626cd0a6f0c0d0a6937bf0a62cea40a591eaf
  | 0, 8 => 0xca92ef70ca59bd00c9474df0c8d92a90c80fbcc0c7fde6b0c78aa7c0c7583890c6bdbda0c69ba700c68202a0c6360cc0c605b410c59e2540c56e3ce0c46444e0c412a820c3c59c60c1569f70c0ef3190bf852410bdf788c0bd6a9290bc7cf580bc703490bbd16040bb733300bb2df3b0ba717010b9645760b93bf3d0b9212e2
  | 0, 9 => 0xdf7e1780deb49ae0dd9a7b90dd874ae0dcf79990dc9ad180dbdf5da0db5c7a50db552470da8a8030da6f7ad0d98fde80d95f7fa0d7ffbfb0d79d91b0d72c9f70d5e78ec0d414e7e0d3bd3d90d3b71f20d3751580d31f0e60d2ea1400d1dcfbe0d1b462a0d071eac0cfb62ce0cf8e7820ce4d0bb0cd4d0850cd49cf00cb95e07
  | 0, 10 => 0xf45b8a50f45050b0f3286730f306ce10f2b53680f027e5e0f01b48f0effb5cd0efe57e90efcc51b0eeba1460e8cec200e8c71a10e83f6c80e7e8a440e7b39dc0e7859f10e74edd40e681eb60e678ef10e5b25a00e57ece30e56200d0e52a75a0e3f111b0e262a080e257bb00e22a7a00e1d2fe70e0a89a40e06a06f0e04864d
  | 0, 11 => 0x107542fd1069cfc010632772104a333f102de1361024e82e101d0d711019dee910170bbd10148ba91012b4ac100bcc40100adc040fffdecf0fea43a30fe708f90fe39c8c0fe32a0e0fcd70be0fc20c240fbc1d260fae30190f98e4ef0f96e53d0f9182340f81779c0f72afac0f5bd4770f58ddf10f58ab100f573df60f47396b
  | 0, 12 => 0x122668101222ee4a12211a9f1218f021120f40e3120f2ddf12072b6411ec564211dd019711dc451711d1917611ccc9b611c625e511bc268011b80f2b11a462d8118d66e3116dbb4511599e9f113663d8112bc8e71127b218111a4c9611143dae10fa754e10d4ef4510d019a410c7754410b71f8510b13128108c6a0b108745d0
  | 0, 13 => 0x13cc58a813cc312d13c2bd1313b14beb138b83b3138b3bf71388334e13877a77136be04b135cb9e4135732f4133f4c29132c97b9132b6a2b1328cf52131ad31d130bfa6c12f475e012e0821112b963e612a80227129d44f4129d25d012860a8a127f5b82127afcec127a1170125ce599125047ab124a1388123acfe7123a1d04
  | 0, 14 => 0x14e2228614e1ba6514da7d2414cfec1914be659114bbbcea14b3b56c14afb42114ac3e7514a8d4b314a3586314a0357914905b1c148af08b14754b4514704feb14704d381467df871463df891455881b1442f1f5143619141430f8f2142707141426ee9e142265be141e30321412ae8d13f6b53713f4444113e61f0a13e39363
  | 0, 15 => 0x168f63a71673b8b41665d357165a2ef6164d256c164b24cc16368fab161ad4941611abe9160ece2c160517b415f5c87a15f2985e15e9259515e4f1fe15c62f8d15bad4e415b8b35f15b6cd26158ec36f1582e5331565b51a1562a2c0154167c0153e5213151397e5151141781509b9d714ed131814e8f1bc14e6a2b314e49282
  | 1, 0 => 0x17f09f7217e19bbe17c062fb17b661b217b55ceb17ad5c2f17aa07b31796196a176da798176777dd1763f9d017638e5717635e01175390921752d627173eed7817358c9d1723abc5171b40fd171a6011171259081712387f17102da4170f972117009ff016f4a57716e2a15e16b7805e16b724e116b0419b1696cbca1694ea85
  | 1, 1 => 0x19359d9a19284aa819243b0e190566ed18f95f8318e481ba18e3ce9b18de721418d7d39018d28bfe18cb003918b4788818a1907b1895c2b6188bd90d1885b26e186a0c961855242918533b4e184cc7ce1849c3e4184752a11837a912182bceb0181fff131812c9c5180f868e1807adf917fe8a6617f8cce917f5789717f3b23e
  | 1, 2 => 0x1aa138841a8f72301a8d8e641a8b79d61a818d2b1a7e64a11a5749711a3b30b71a3972f41a36e1121a15a4e01a0942fe1a0927da1a04da711a03b3dd19f2828019f23aae19eaf0c819da675e19d85b5f19d3f74c19b2277f19b1da3319a1a71219a19f9a199b8a2d199994ae1970fb201951d0fc194d93b1193b5dba19388b10
  | 1, 3 => 0x1c0457931bfc77b11bf8c5d61befd2821be526021be431d41bdfc3ce1bcaa7b91bc5acca1bc1363b1bbf9dbc1bbaa5f11bab96311ba2eeac1b95dcb41b94f0e71b8919b51b7e4f511b78a4a01b659c031b3a02dc1b2a94dc1b07a1d81b05844c1b038f381afe2d1a1afd98d81af97dd91ae06cce1ada12751ad7ab951abeec3a
  | 1, 4 => 0x1da20e7a1d9373ca1d875aa21d7faae51d774cf61d45f6961d380e471d2ad2cb1d1fd6e81d0dc00f1ce86e791ce693b41cd613261cd5a7661cc852ce1ca2c3341c9beb021c990e411c8ad7b31c8211da1c6c86e81c63751b1c60c3681c594f0a1c5761be1c50fcfe1c3890831c318ba41c245c011c2032d21c1f175b1c172c30
  | 1, 5 => 0x1ef89bd51eddefed1ece5ff21ec9cde51ec0d5c61eba3d731eb1777f1eae90101eadae851e98638b1e92a76c1e80beab1e7b9b1e1e63a4fd1e6025771e5e39bc1e4d37b11e34db451e224b321e2241891e02c6ee1dfb26ac1df78f641df6a2001de6b90b1de023111dc671fe1dc5dca61dc34cfe1dbe5b4b1db418871da66ce2
  | 1, 6 => 0x20137bbe1feb309a1fe89e521fe830901fe239e51fd8811b1fceec731fba76ac1fb099141fb099141faf25ca1f9e6b601f984b8f1f908de71f8af2271f89be651f7abe0f1f74aa8a1f67cae71f5c70c41f47c8be1f40ab581f40ab581f4079391f3547211f3476a01f33afdd1f2dbc841f1daae01f1874a01f1088b91f08570c
  | 1, 7 => 0x21cdc22a21b934c02184d615217ba003217a3d07217340142166b2df215e5fb62145526e213326812124930d2122ccba211e0d99211ca6ae20f36b5220e0b82420d58db920c51d3020c31d5520c311cf20c1331220bfc44320bf06b020ba3c4320aa580a20a46f6d208471cd206b7d0820691686203d787c202d551620204623
  | 1, 8 => 0x2412892e2409ed6c23ffac5323e533db23e2ded023d1774923b9cd6a23b533fc23b33e6923affc38238bfe102383cd88237fcf55237e05dd2371adea235a9fcd2354c4402325af442319636b2314199c230434842301966322ef3b0322caf0f722b87fa822b28a702289f8e422783846226f7a8b222d7cd821fa58d821dc52f5
  | 1, 9 => 0x2571fbba25625654255dbf12254ff3982545c709252667ca251823622514413b250fdb812502dc47250201f524fe91e224fb695e24e9cb6424e54a2d24e1cf1c24dc34d824cd918924bf5cec24b44e7324b02eb72493a8cd2486d1e42483267f247bdc252473d482245812562456766b2449fe7524347fa0243197032424457d
  | 1, 10 => 0x26cf689926cdd81c26ca901726c9eea626c816bc26c1d04326b816bb26ad60092691d6ea267cd76826757d322674e291267102122668834c26562c6e2634cb60261eb28226188ab62605cdcf25e43aec25de1d6225d79b3825d470a125d13b2c25c24eef25b0431025a1ec45259eb81a2594848f259240c525901b3525898ee9
  | 1, 11 => 0x287af50728779191286e21e1286305022850f29d283c17a328364fd6282bd2002823f855281a58c7280eb2662800df1627ff9ea227e697bc27e63fe027beaf7f27aadd7727a500382790ff85278da6ab27812c212744a608272d2a9627220eb6271edc2d2719b09d26fef20e26fabc1f26f8376b26e63b3826e2993d26da1f28
  | 1, 12 => 0x29b188c329aa47fd298fd2bc2976c0602973aa4529727dcf29653b9f296441b4295e084c295d89272958557a2946151a293da65d2935b7b72933a391290e1019290662c82905b64a28f867de28f7bddf28f7bddf28eba8e728e9aad628e2179528d0ed6828bbcf5528b2b1242891c2ec288e8439288ad8222884c22e2883c8f6
  | 1, 13 => 0x2b00ce682affb5672ae312742add56532adbead12ad671bd2acbb5342acb7bc82aa35c752a95267f2a8fc7aa2a8890622a819a372a768ece2a6a40e92a6699362a5597152a4a82622a43a7c02a18c87d2a0c9aca2a06316229eb6b4b29e6de4c29dde02e29dc615b29d9e9bc29d77c1229d1466829cdb8f029bfd3b729bdd846
  | 1, 14 => 0x2c9ff93d2c9dbf282c9a56592c9231b42c90db7e2c90987f2c6f2ea82c65d0312c56f4672c546eb92c45d5082c44802e2c29e8f02c0a122d2c0079382bfff6952bfd816d2bf8c1d62bcab8582bc264842bc1ef8b2bb6e7742bb436632ba1a51d2b9c60312b41d8232b40bfd72b3b039c2b2fd1e52b26f53d2b247da92b0feee2
  | 1, 15 => 0x2e4b49ab2e375c092e2942a42e02d50e2df476d72df3107c2de084a52ddb731f2dd3cb982dce561b2db532692db0c5872db09c592da9eb1f2da3ee662d9d02782d8f3b8d2d7edf1d2d77a8142d6099ed2d538ccf2d5082c72d4f10672d2eafc92d0e8e6f2cfe0bc92cfcd5862ceccd812ce5a3f62cbcc80c2ca9fdc12ca23150
  | 2, 0 => 0x2fe6924c2fe5ae4d2fe11ecb2fc0feda2fbe3adc2fba383d2fb76a172faa91c82f938b1e2f8a9c2e2f6681782f624e0d2f4da5ca2f4c65ec2f43a3c22f34a81a2f2b8f152f21eb642f11d8452f06be4c2f03cae22efd14c22eefbe132ee73bf92ed117fb2ecc2ad92ebd34f92ebad96c2e86f79e2e84d1942e6e7d4b2e4eb604
  | 2, 1 => 0x316768aa3163cca031603484316000fe31552dc031493e8f31492307313231343131eb463121bf0130fea79c30f6b1d330f3ed1430ef624830ec070630df1fee30d27a4930bfdf8430ba77d930b2a40a30a39257309ede253096e845306e91eb30672087305fc3cb304e3d5130421db9304191d0303b0c7a30372b84300207f6
  | 2, 2 => 0x3301eeda32f80cf132f7834d32e1a18e32c8c86932c87fb332c4372232b54dfe329a097f328cd9df327e9fcd3269de36325e888e325188a13246f0b5322edc1a3229c8193226b0963218536e321238ee320c13d73203abb231f5e49031e7643931c9801931c1430b31b84b8a31ab75af31aa07ce31a8d1d931a60344317e04ac
  | 2, 3 => 0x348c8121347b9a89347a4d42346fb309346fb2e2345d040e344d9ba2344a9f263449d4573433c0103431d1c13428f0c7342125953408b80633f06b2e33efb54a33dd6a0a33d23c4833cbad9c33be115033a5e985339be855339a165933881a7a33853504337b31813368954d335aa5f133586d54334b637d3333f2143315966b
  | 2, 4 => 0x3618949b36182baa3601b1e135f060d635dffd8b35dad4c035da4d4235bb49d235b105e135a9680c358d89e0358796df3585efa73585b2d0357f5b483574016b3558bcc63555aed33545c3de35363a0f3534a1b9352bf1e4350052c734ea98c634e191cd34dc41af34dc318034d939b834ce98a834cb2c1834c9f61034903ad2
  | 2, 5 => 0x37d66df337d52b3b37d1f8213786eae73783125c3766857937642b3f3759dadd3758623b374cb51b374b19a337495a093746f7ca37263598371f3d6d37025e4936f1bac736cc358236c13b7b36bd536036ae332d36a946723679eed33678bb2e36681f4d364e8bac364df72a364157ac363c48b2363b21de363274c5361f1ec1
  | 2, 6 => 0x3977d893395ee541394a658b3941617839319eee391f43a5390bd50f3907224838feb13b38f9066238e8b7ef38e3721d38e0b92138dccd8938d9742d38d0796f38b1c9d838ac31ea38a6684b38970abb3896902d388ac39a38893588388027d8387b000b386f919c386e022c386a4e70383db1be382021e538199a183806d2cb
  | 2, 7 => 0x3a9728503a95d3943a803d463a7d00de3a7ae4713a7404e63a729b6f3a7232483a6ce5433a52ce673a5136a43a50f4a43a5007313a4aa0153a4289d43a3e51a53a2cd5803a2734ea3a1fe15c3a136f723a0b500f39deb4e539dcc3bd39d6190539c9506039c7e28c39c3d2af39bfb68c39b76fdc39abb64e398d61d63983376b
  | 2, 8 => 0x3c8c60263c8835eb3c86c5b23c6f78f03c482f363c43e7273c41e32b3c39b5a73c2fcb3a3c2bc0cb3c214dab3c20a3003c12f3023bf925fb3bb498073bb418e23bb31eca3b93190b3b8e55753b86c7363b8309b03b7ccadb3b75c0b13b73033b3b513f093b3d99f53b2d810b3af639593aee0a553ae204dc3ad8934a3ad556b6
  | 2, 9 => 0x3e40110d3e25e9ec3e2054dc3e15d6da3e01d3cf3dfa007b3deab9233de9fb623dd3546d3dd000063dcde9ce3dcb07e13dc99ac43dbe19c63dbc6ea33db891d73db8443f3da464b93d835f1c3d79f8eb3d79a1673d6d63333d5b82af3d550ba83d4d6cc13d44d62a3d3d103c3d20b9cf3d1f59853d1f35b03ce1c2093cc5a3ef
  | 2, 10 => 0x4019b5f1400d53473fe67e0a3fe239e23fd845153fc4fa423fb932c73fb4c18c3fa1ce743f7988c63f781f563f76f6683f4b56bd3f405f223f3fe2b03f3c30cc3f3bdc753f1f35153f169d743f075c523ef45de73ec088773ebf782d3eaecb7b3ea45d283e7ec3c63e7b20703e733f933e6ab3b43e5a9a183e56386d3e52294d
  | 2, 11 => 0x4169e5684161894b41611a2741606797414b29ef41445b604142bcbb413dbdcd4137b603412a250d41122025411194ca410b238d4101ae1340fc388d40ece35b40dd1e4540a13cfd4099f40f4098ec1040783f4b40687d0a405ba9124058c3b0405385ce40515e9e404c437140442aa440428662402ec8d04022dd72401b5782
  | 2, 12 => 0x4283711b4267c4834265fab14260aff1425bbab8425a7e284244cfc0424327424229a72f422784494222a067421c4b6c421ade5f421a2be3420ff0074208448442007db4420003ba41fd33a641f9a6b141eed40941d711ce41d2898041b3cfa641af19f341ade33c41a42f5641a0b44741a015f2419552da4193da344183a466
  | 2, 13 => 0x4451c5b444517f78443dc7ce44328f224431ba9744303653440f8f78440609c743f35e4543ee855043d9918d43c383be43c2b8c243b5597443a6570c439e45e4439208ef435b556543577ca843463f06433b3da343184b134317b4bc430dea1b42da0e9942cc732142c6b01742c481f842bd2eb442afc95242a45df14294688a
  | 2, 14 => 0x45b9917c45b8e82645af942945a2f980459151714581ab23457b51c3454f4637454cb4f64540f9df4540343c4539923145367109452528dc4514698744fa5aa944ebcd9444e965a444d921e844d7971e44c78cbb44ba538d44b6894944a86f0a44a1bf6c44984dde448d0661448b6eaf44768ed344768ed3445f46c34458f598
  | 2, 15 => 0x46e9487946c45e1d46be0acc46bce8a546b107db46a51ca946a3dd0f4696951c46956ce5468f2f89468d2006468ce001467f03d7466fce3e4657320346558ebe465425c9463525ce463266af4631a9eb4630a9a84629aa1a461463274606ce6f4605787745fec7a945fb08b645f3dc1e45eda32845d560ea45d339a745cf697d
  | 3, 0 => 0x47e17aa147e10fb447e10f9b47d3690247cfe18c47cd3ec247c15d2c47bdd97f47b93f9547b8893547b09f0b47a166a0479228cf477ba1f147796f574777b9dd4774bc60476ffed94764852c474fdfcd473456de472c0ceb472832704726ad6d47266ae4471812de47120ee4470daebc470d6ea547028cd846f9f38f46f332ea
  | 3, 1 => 0x49933b92498e925b49661c3e495b44d4494362c7491e58ed490785f948fcf0f048f7201b48e24dbb48deb11048da35f448d9676f48d2d02348b26bc948a9d4c548a6ab6a48a3a82b48996f524857819a484af2794849381d48419b60482b80d948212d17481b72ec481550f2480d5da147fec58f47fbeca847f20b6a47ecd314
  | 3, 2 => 0x4ad17ff24ac4849d4ac328b14ac30bbf4ab083944aad8b394a91ad734a7fed2c4a7f8c314a78bf2d4a764a774a743a814a72adce4a66fb7b4a52c9df4a529e714a4d89104a3533bf4a26dcd44a1c972f4a1503724a106f224a081adc4a02d52e4a00cadc49f62dc149f05a5449ef3fc549d9f72a49d9e35449bacee449b91a95
  | 3, 3 => 0x4cf0a8de4cee40a74ce3e5064cd5288c4cce01b94cc5ea0a4cbf54d04c9b7f2f4c77077f4c48fcc44c0b917f4bf0fd0e4be160534bdf4d264bcaf4514bc8007f4bc0f7f74bc02b074b9c14a24b8ec0b84b84c23c4b6d20ab4b6009264b478ad34b2b0c814b0e035b4b0df55f4b0da1204b0278114aff512a4af1bc294ae19df2
  | 3, 4 => 0x4ea2a0834e9810ef4e8e84d84e771a6e4e7446594e67696d4e5c22654e57ae1c4e53dfa24e3857cf4e33fed04e33e9e04e01cbe34df864924df399f84df0cf134ded48cd4de3648f4dcef8694dc5720d4db4c4194db4c08b4d920d374d7c9a914d7193024d5f02fa4d50412b4d47a5e94d31d6804d2c34b64d160c8d4cfd6e9c
  | 3, 5 => 0x504cab8450364ae05020295550202955501faa30501abf7a500eae1d500c2e30500607bf4fe721244fc10ed54f8eb79f4f87a08c4f8333714f8088b84f8033be4f7d60724f771e334f752ddb4f6f33b04f4d2e764f4d1baa4f486a574f35e6374f0d26e54efe3fc74ef16c994edd577d4ed81b484ec22a134ec0bcaf4ea44150
  | 3, 6 => 0x5250359a5241c49a523d6b4652306965522105e6521f7683521f5c3151f52c1c51f1917a51c88f97519f96b6519d0b77516e89f9513ef8f85130e7be5122aad5512165325117540850d201e650ce885a50a582af509a608750918bc2508ce3875088bc2b50837f1f5078504c506b179a50688e5b5052f41a50517b98504effa5
  | 3, 7 => 0x539b122c5397eddb53954fbc5393aaa25363cca6535b867253576c0a532f5a66532bf8cb5318c0e55308bbb752fe77b852f42e7b52ea9def52e61bcd52e340c352dbff4a52c69a1052c6962252c1820652bcced1529622e252824503527f0025527e47bf527d6c36527148d4526b6da25269a0e9525d5a5f525867b15250be6f
  | 3, 8 => 0x54936d935486e8d05486e8d0547ca60d5478e33a546b5bd65461b9185456db8b54545dc3544e0167544cdcaa54341aba5430b2aa542cf6fa540d1adf540a2ad153f74b0d53ee30aa53ec1c4e53ebf49c53d2dfba53d0a7d653cdfc5053c406ad53bd28b553b406b453ade89753ac8f8653a655e253a43bef53a30474539fd0f4
  | 3, 9 => 0x55721acd556ddf3d556930365562b6eb5561aa215560dffd554cf2945543d137553bfc5b5526eb1b5525f66855252eac552291a555226ccc5514d7235512a1e9550b04255501588e54ffaf9e54fe7c6554fd085154fc282854eba23554e8c2f554dd73f454da869e54d5e55c54d1c9e454c0399e54b3a86754ad83e654a856db
  | 3, 10 => 0x56a9fff556a833b156a305815699470a5695f1eb568478c0567fac57567bd92e567654545652c7d55648003456398c345634d1d45631216b5630db11562b5c985627a6e755fe67c655f2868a55efc36255e394b055d5b74555c6daac55c0e05d55bff88655a825605596ecaf5596bc17558c0af55584506655808091557fbfc1
  | 3, 11 => 0x5856b24258559cf25852bbc9584621e8582775605811e9bf57f7042557f05f3f57e9c54e57e497d457d7126157c83d1557c5689557bc45e157b2277457a5955c57a52ba4579ad9e757967d9f5793542c574053df573afbf25739bfcd572775c65711635e570962b756fefec556f8e17b56e8297756c8d4c056c4e58756b6f7a6
  | 3, 12 => 0x59ad3b7d598af9a55989c70b5981b63b596da767596afdd459608565595dc45f594f3a445924b79259232b4b5922a04b591bc11f591a082359150c22590f0f59590ac6025904263b58d4a9fa58d24ec558cfb2e358cf14ed58c6a0f958c1d5d158c0d94358bafd2c5894f3ad5890a46b5866e2d1585e7cb5585c04d95856e3d5
  | 3, 13 => 0x5b03c8f55affdee85af801285af5310e5af496fb5adfb8e15ad27c525ac83e8b5ac4b7915ab3bbe15aac34c65aa8a82d5aa335e55a8b45055a7c7a485a63c0325a554d275a34c6fa5a2a13c35a130b865a0c45bf5a01290559fbf04559e8b2de59db740659d4eb7b59d206d359c74f7159c6dfe859c52e6059b6d7e459b28723
  | 3, 14 => 0x5cbeb1205cbea2a25caab0195ca8f8e95c9698535c9431945c8098775c5ca8355c579bdf5c4425a35c3a206b5c30c1665c1dd8dc5c1287b95c1025c75bf5cfc25beba7125bd7d89e5bc9d2635b9d8fa05b9cf5275b94ecca5b93cb3c5b8f30a95b87ef275b81bd1b5b69aa505b61bf7b5b449b905b2eec365b2eab605b044d2b
  | 3, 15 => 0x5dfffcae5dfa786c5de43a465dbeb28b5db735295db4943e5daf87045da5b5175d9defe35d9d3e325d9a3f805d8c982a5d7ed7ba5d7725b25d70f9b45d4c30af5d46c2305d4684695d4545675d44a3125d3cba1b5d2a5c165d2831c95d261dba5d25ffd85d1cca1e5d03869b5d0170a35cee0eb65ce575e25cc7f3565cbf0e03
  | 4, 0 => 0x5f8cdfea5f7dc0915f64b1215f62ce7a5f6266185f58309b5f573b7e5f525c065f50efaa5f364bad5f33d9d55f26e1aa5f26dff05f20d7525f06d9f05efdaa935ef9e3505ef04f3b5eec76d55edef7565ec0aae65ebbaf125eb02e5a5ea800555ea084a05e80a3b75e73e5905e6423835e45bbef5e39a2435e35dce15e246389
  | 4, 1 => 0x612d15c1612cfb4461168d2d61126c1260fa746a60f4f41960ef006160e7ebff60e5149360e38f1960e2d46760db78d760c940d260c3f32e60be69a060a53267608a8e8b6088ab05607cd6ce6073d4ce606fedae605c5cd5602dd4756017f820601651456005231b600356f95ff87dc85fe6c19b5fde03ef5fcfe0845fbab760
  | 4, 2 => 0x6263c950625d72ce6259d4c5625883b9624567bb62431056623c567e622a0bcc6228e4a262110e42620f0cd96207000a61f4b89f61e96bb061d31db261c2232161bcca1f61bcc07861bb63bf61bacfd861b75950619b2f4661972ec8618033cd6176b1036174d8c7616f851c616b1f8b616ad634615602a0614cf07a613bf4ce
  | 4, 3 => 0x63b8161063b44c2063ad844863aba74963a9fcd263a578cb63792e06635884e86351d39c6349ab726348b99a634130fb6339169c631f80cb630e9ec562f022be62ec416762da040962d609ed62c032db62bae4bc62b5c09d62b45acd62aa2ab262a89532629fb7da629ee945629c8265629878dd6289ed036284e0c262660307
  | 4, 4 => 0x64db280364d6327a64cb1bb164c258f064b9e65464b58b0b64b390cf64ad514164ac365664a61b6f64a20c7b649a903364997a8f648acc4c647ca4076474138a6471ad8264717ad564711bfc64704771646f2fc764637c4a64586f906457d989642cae4b63fd983d63f4049a63dfaf0763df5ebb63d6ab0863cf68a463be7fad
  | 4, 5 => 0x66ceed8866bfe2726687cdc6667c9d6f665d3a5b6655d1b76652b1ea664a372b663a684565f5df5965f0355365e191c665dc649365d70f9665d39cff65c92cc065c8dd0565c7b75965c36b2865af32c365950459657fde9965774d3d6575787c657132f46560e08a6547dd7065476d696539cd4965122f696504194664e78ee5
  | 4, 6 => 0x683b8ec1683a50996837740667ffdcda67f21a8467f0c32c67eed38867c8130a67bdb3f567af54d7679cc7a8679b33e167929bd8677f702d676f43676768a7d46767bcfe675cb4a76750c575673a084c6731f10d67264de36720eb5f6712c2386708bd0c66ffb78766fcd4e666f8700966f5d75c66e7be1b66d9a69b66d25f53
  | 4, 7 => 0x699a9245697ffbc7697a78306975f701696f6762696d7889695efa42695df3526955b2c16952609a694ae74b6945e78969370578691c853369066ed56901e6ff68fa76da68f12af268eae7e568dc7f7068ac7272689a6489689980d1688d744268884f74686d904b6865b195685c41ab68580e3d684f01d7684c6ef96842f914
  | 4, 8 => 0x6ae5c36e6acc92646ac7ba5d6ac758986ac66d336ab4a69a6ab2b5cd6aaa3dbc6a80898e6a77e24e6a77279c6a598c2e6a5325406a44b98b6a3a90486a3451ac6a3306006a22ef776a1d9d146a1890556a1566916a1522c16a102dbc6a0bf7f36a01a4d869f40fc869f1c2d869cfcfd069cbfe2a69cadd2a699f8666699eadf2
  | 4, 9 => 0x6c3f06f26c331ed36c245fb56c242d496c1e40386c12c1e36c0af22f6c01608a6bf030f56beb0a566bd3c9786bd0fbf16bb546a66bb3f7136baea6396ba1d6916b9ee9bf6b9c24086b852e9c6b7a27156b60b2436b5f316c6b4ae9736b4505056b3b88276b3890286b2d4f596b1abf096b1a53436b0efec86b0266496aee7128
  | 4, 10 => 0x6d9db8d06d9888626d6aaa096d66c3156d572f2c6d4ff30f6d4aca366d4816466d3b7ad26d2fc1406d2024436d17f15b6d10d6d66d0a8be36d06d2626cfaff7c6cd7d22e6cd53b386cd4a6086cd3ce6c6cc6f6286cc5c30b6caa20fd6ca0fa8a6c804ac46c7e4b856c7af4b86c7505876c701c156c5025fa6c4674826c434c50
  | 4, 11 => 0x6ecb255a6ec5adea6eb49d896e99e3ed6e94d1c76e8fcae96e8e810c6e8c8a446e86a5ba6e82b8a06e7c31056e78c2756e72bcc16e5de3ff6e5670cd6e5437c26e3929a56e3676bc6e2e18836e2b7bbd6e1454b86e1084b76e0343fa6e029ed46dfb5b366de803406dd6f6dd6dca43946dc4375a6dbb9f8a6dad9c3d6da655ad
  | 4, 12 => 0x6fffa34f6ffbfc2d6ffaf7586feea2056fedb6cb6fe84af16fe525ce6fe125256fdb1f626fcb8c376fbcb6776fb179176fab16b06f9e0aa86f98be1a6f97c6b16f726cdd6f6a08516f50ad156f4a35146f434cb86f358a1d6f2efa496f25ec5d6f2387426f0ec4346f0cbe456efe002a6ef224ce6ee84e346ee806c96ee6da73
  | 4, 13 => 0x71564f0a715360d1713d71cf713b9fed712a126f71271a60711ef71c711b6d6b7115f9727115e65f7110cc357101ec7770f70b5b70ee919870e246d870d9d2e770c643ca70bfbc6970b36c2a70a6ee6570a36c36709e178870986b4f70835a4a7082949c7082015e70653661703839597037a6947032351a702570f370184efc
  | 4, 14 => 0x726a8b5b72606f567259fd4f724f15b4723ea07e722c6db67229f1757228da427225ffb47224c0ec7221a48f720c6bc572087e9071f9e1a271ef7f4271eecbf971ed88c371e3707371c71e8771becc3b71be747a71b3fbe071b33b6d71af97ac71a5609871a0eade719174177182af16717a5d9671754cac716749157158c931
  | 4, 15 => 0x73ce5cba73c5b63173bf300073aa741f73aa343573a0da5a73a082d5739e903b739afce27399c080737d80ae73790d3373778b6c73667bed734f4d8773446c9a733efee173330579732c7c07732b36367315237772fcfb3b72f89ff372ebb89f72e9041272e138de72d8216d72b0d86872a16e2f72a0326f7291f9ce7272a61e
  | 5, 0 => 0x752afd6b74fafff974f55c7b74e4979374d5b97474d2d9f174d1001e74cf535974c603bc74b4132b74b32c4774a7f443749b842e749a3a1174986322747c8145746ed491746a7a897462d43e745c4c507455b24e74526add742e8bff74217c9674208234741a98c67411ff5d74092b2a7407e42d7404933f73fe389c73f38c06
  | 5, 1 => 0x76fc3df276f76f1176e6bf9176d93caf76ca831b76be125676bbe579769eaaf576935bc3768cd1497685b97a76856784768384bc76816eef76711331766ea01d766483d876552a3e76411e06762686677623ea2b7616a347760d554175dd429b75a8f5d575a6093d758c39b975635b8e755d0cc47555f5057551cbbe7547f6c3
  | 5, 2 => 0x78213d7d7819ea71781432ce7810843a7808a81277f1dc3277cc534a77cc41c177ca1e4c77c8197d77c7243477c67a2777c1642d77be62da77bd0b8977bb7a1477b51df977acd4a3778c9aa4778ae48b77869171777ba749777a8b3f7770a1697763ba157760888a773b3f8c77382c7c77379a2077191c12770c797277087a92
  | 5, 3 => 0x79afc27f79ae29a579ac7a1f799d048f7991af42798cc8417986fbc07979ba78796afe2c7964465579536a58794887a579381e937931663b792d114f7907666478fb127378fa8f7a78f7080478e6e21178e0447478d894d278d828f678d5828978a406e3789eda50788bdfb07874f827787193497842af25783e4a74783b6fb4
  | 5, 4 => 0x7b6b7ec17b6572217b6470ff7b5633977b52d8097b5176e27b4b5e7a7b49681e7b4722847b45e9de7b44d6af7b42af7e7b3ea9e07af52d0a7ae6eb977ad760f17abfcd067abab5f17aa162517a83d26b7a669b727a4145707a3e963a7a2eb5067a27e1e17a26544d7a1874487a10185879eeb9c679edb40f79e870c179e630f6
  | 5, 5 => 0x7c9242c07c8f795b7c8c69457c8a8fc57c7906f17c65b11f7c5173907c508e7a7c43d2d87c4345e97c3c2b727c3727447c3445c07c33cc367c20761a7c191bf27bfd08fb7bfa82417bf8d2bc7beff8627bdbd9927bd38dc37bcf99f77bcefa8b7bcde95f7bbd2d777bb4e4547bb48c1a7b96078c7b93ef7b7b739f997b7314ee
  | 5, 6 => 0x7dccf54c7dc7acde7da6288c7d9cb5ce7d8a185e7d88bedd7d8698a37d804ea57d7d8cc27d760db67d760db67d65a0137d4cfa747d48f6f37d425b287d3aff7f7d2c129b7d2563c67d223bd57d1bf4467d18f4057d0a9aae7d088bb97cf967767cf331e27ce6bf4d7ce500c07cd6a5927cb970bd7ca947d27c99ff7e7c928916
  | 5, 7 => 0x7f8bd1f67f89ba087f89a7507f897fd57f7aa4337f7173757f58e69d7f5444257f4701897f4581f67f2b712c7f1b60577f07e99c7eff5b2e7efdfbdd7ef51e6c7eb6d4cc7eb285657eb00c997e9dd0b97e9706ca7e6a09407e609a137e4d7f757e4b5df17e3d91fe7e3760187e24ab897e016f7b7e00ae947de4e4eb7dd63ec9
  | 5, 8 => 0x809f090d8097cbcc80938650806c6973806bba4c806b8b9680606d108048af528029ca7d80268694801ff14c8012d6c3800eb6f6800843e4800489117ffd8a6d7ff584a57fe43d467fe1f85e7fdbba6e7fd99f217fd8b50f7fce85ea7fcba1677fc73d3b7fa93e287fa7a0ef7fa36db27f9ffd0a7f9fdecd7f8f6c2f7f8cb4f8
  | 5, 9 => 0x8167d7198161bd17815cfd108156e56a8153cc40814f90b1814c12178149edb8813f3ed6813e6bd18131540b812bf7c481220e41811f9858811d7b54811672028115026b8113a227810eda0f810bec678107370f80fcee7480fa408b80f907b880f1972580dedefc80da849780c5b4bc80c51df380b1f6b480abffb4809f3aa0
  | 5, 10 => 0x82e6c7b282e206a082cf87278286422e82832cfd8280179f826feee6823edaac823e2fe0822cd7de822ca974822bc82b82210c9582155f1c82111d60820c411881eced7381e5703981d511d181d0528e81bf180f81b6c25f81b542e3819ef6988192d3f48191aea6818fccb38178238c8177645a817602078173652e816a0fc7
  | 5, 11 => 0x8470a1b484612d758460c10a8456478e843d60a784379bb08435dbc58422dd58840e20e683f2b3fe83e91d5883dc14ca83d85c7183d3816a83c8dc0383c505d383b61b9183a6da96839eea6683838fc7838038d1837a842b83789976836fa28d836f06ac8363653a832793828326139d8304a60a830270c582fb58a182f1e9e4
  | 5, 12 => 0x85c2675485b5cf2885b5438085aa539c85a8517d85a7f901859574b585889ded858678ca8581c44e85781735855613d98555345f8553640285519c0d85506fdd85398aa085323a03852921a08507691b850768238505c07a84f5d01984b6ccb484a11d43849b5b9784983057848b4d92848a504584851d3b8471dd9b8471c730
  | 5, 13 => 0x872efae5871313df86f57a9c86f00cd086d6ae5d86d18f5386bb933c86b6cc81869edc75866a87508665fe0586625dfd865755f186432a39863cf3468632fe10862e5abd8622a7b586205fce86118cdb86086f5386053c2485f2803885effb5d85ee2aa185ebc37385dcbfc985d90e4285cb20ec85ca85ce85c502f485c42329
  | 5, 14 => 0x8896cb3f887749338874794b88727709886c5ab188688bf2885f1d54884de6938842b7b8883f60828838f28388232eca881f91228819045f8814497c88140c3487d9393887d22a1787c6ba4787bdc19b87ae7abb87a1230c87a0c8a4879c4e7587811852877e84e3877a767b8757afc387451c0b873824f58735f34887356442
  | 5, 15 => 0x8a81299f8a806b718a64ee3a8a611a558a60d80b8a54dd078a4c94fb8a495bfa8a37ec8b8a36880f8a2422698a20f3a58a1b637d8a1919818a161f2889da080589d435fd89b2823b89aa1cd389a988908994db2f89921247898c9cc78959edf58922552389218db68919333f8900144988e89af188e7039888e504fc88d25db7
  | 6, 0 => 0x8c2f1de48c26652e8c247e2e8c0b9c618bfd10338bec31e88bddc3728bd1bcab8baa34b38b924ce18b7e23208b7403308b6c152e8b4996188b3db49f8b33776f8b263de38b1fb7a78b1d5cbf8b13ec7b8afdfa008af1c5488ae347f48adda6c28ac2e68e8ab5ea7d8aa0496b8a91202e8a90cb918a8bae9a8a8b9c738a8958c8
  | 6, 1 => 0x8dca4f478dbc01dc8db502098db3fc808dab5ea68d8b10d28d7210dd8d5959088d50929d8d4011368d3022ca8d24d0c98d23b1288d07c2ea8d0613448ce84f198ce01b628cd9f5568cd5de018cb61b0a8cafa4ea8ca5746d8c907e118c8c2e8f8c8a421e8c84f2fb8c842fee8c7e81ba8c7ac50f8c69db8b8c5f67b88c390e31
  | 6, 2 => 0x8f2b766d8f2522198f0d46cc8f0c11698eeaa7e88ee5e2c58edba0818ed6e5b48ed2866a8eb48c398eac89ab8ea08b498e9c30648e976e848e8e135d8e8987598e76e2ce8e71db408e5f14448e5d0e5a8e42ea628e39d3e18e32ef918e218bf88e05d8e08e05c5a28e0410a68dfac0a38df9c2e88df371bd8df28bc38dd7c716
  | 6, 3 => 0x90c34e1a90c110af90be38bf90b1d0a690b0ab5390915bdf907cab9490759e469067aba89032929f9020395a901196639011912c9010e5cc900246e28feee5ab8fe194258fdc367b8fd682408fcbaa3c8faef9198f9358b88f8fbbb28f8b48168f8b09898f8644e18f7b8c5c8f7022e08f6551448f5a47ba8f57d2bd8f53c395
  | 6, 4 => 0x91e843b791d5d95e91d04d6791c9ac6c91bb049191b6781791b23ecb91a4955e91a00b5e9191bf49918379eb9164f5e49162b3d19161a7f2915214d091504069914f8f6d914bd198914b8764914a5154913a8678912efc7791244b2a91181b04910379dd90f20d9c90ec91e790e6a03c90dd68e190dc282a90d9c43490cdda80
  | 6, 5 => 0x935c473b934ed95b933dd256933d00d293378c60932c1b89932b489d932a24219313476d930574b992f2b77e92eda8c692ea793e92e1e00a92dbb4c992c503dd92b80e2292b80ac792af1bfc92ae175a92ae175a9297ad1892919d97928aedc392892eb79266fed69249767b923988339234bda59219828291fa0a8f91f93665
  | 6, 6 => 0x9452c204944ac27d9445b766944315b1944210d6944153df943fe60b943bfff4943bde4f9437fb81943286de942759f1942660f6942059289407739e93f9416f93e84c3993e3f46493e32acd93b91c2093aa367b93888a99938501d7937b6aa893737aea936f855c936d404d936d29bf936a51ac93682c1f93617575935d24aa
  | 6, 7 => 0x95fb1cdc95ec43fa95e7b1c995b7acbf95aa8f8b9599b003958e9510957a3a8a95799ae9956d822695649906955efac1955b4550952182b3951941ea951719aa94faf9f494f10b8694ee4b4894e316aa94e20ff994c9574894bf75e894b50c87949eedb894985dd2948493bc9483875e947f41bb9478f59694773012946b2270
  | 6, 8 => 0x974ca6cc97475b2a973e49fb9737c23a9736a78a970d4043970b546c96f2fb1096ce775e96be1d1096a0611c969d776096907599968f2621967747959673021c966e7d70966976909663616796628abb9657d1b296568389964621399645f12e9644f32f9643f81f962d62fa961d7345961cc0e19613e4e2960df2c1960b462e
  | 6, 9 => 0x98aa1c2998a5309a98a5309a989d32b99899ba2b988eaeef987a16b49871df809871728b9862b5ab985de114982c7d509828ebb8981acbd99819c721981498fe97f2eb7397e566b297de338697d6123497ce660597c9bdca97c8463497b32f6997ac5d4797ab001a97aa08bd97a551fe978b9a2397761bab974f5a7a974f5a7a
  | 6, 10 => 0x9a248dac9a14747a9a06ae899a02ed9f99fa396d99f809a499ef384a99d62e9c99c70e139996647e997a8bc99977e7d39973e6cf9967a2029960a7ea995ffaa399534288994c8a35994b48a79942d69f9935bfa0992d41b799268ac1990a5e5799072b8398f67c3198ecede398e9f97598cbf89398bd8bd298b8148c98af2452
  | 6, 11 => 0x9c109a9f9bf8604e9befbd729be5222e9bcad3619bb663359bafb9829b957ea69b91f72f9b840d9b9b7a46069b7139309b5bdd2d9b5b462a9b3d967e9b3274f59b1a46669b1496b99afe7d849aec50d19add46559ad3b3149aca93b19aa7e5fa9aa0d61a9a9c42b39a94b6609a845e179a723ae09a5e72769a3f9c439a2e578f
  | 6, 12 => 0x9d96a9b29d8c5a829d86cec19d836dfb9d7199069d6091bf9d5c8f669d56176c9d4adfcd9d481e079d481e079d4375cc9d3fa1f49d2a39d39d1bc1059d10cdec9d0c2f7d9cecf50a9cdad6d49cd6e3889cbbe4f59cb079059cacf8fd9cacb0f09c9bbb7e9c8df0d99c8c24a69c7a49f99c6e0db59c45266e9c2f74779c2be093
  | 6, 13 => 0x9f5a74ad9f59f25a9f559c699f3825b89f1b69979f15bbfc9f052aaf9ef891d89ef43ec09ef3f0489eed8a599ee05ebc9ece10229eb0c4f99eaaf4799ea284a19e9ecca79e9ba4bf9e8eff2f9e8c5afd9e8617119e68140f9e4483279e290f089e152fa59e0cd7049e0b9ad49e00ce6e9dc0078c9db333389da4b2e19d9f3fba
  | 6, 14 => 0xa0bb5bd4a0b069f4a0ab2a7ea0a964e3a0a2706da0998028a0926265a08e2247a086aca1a0849ccfa082f576a06fb8c6a05a9e4ea048521fa036abcfa02a3f83a01e5ccc9ff9e4889ff7e5eb9fd33bdf9fc5e0179fbf3f329fbd961c9fa821679fa5edae9f868bd39f84d1619f83619a9f808b8b9f79c6f79f739b6c9f5fb0b7
  | 6, 15 => 0xa25b7c2ea254ddeaa2417acca23a92d0a2328a94a2255c87a2230224a218ece8a218bb10a2085bffa1f9999aa1f4b003a1df6e01a1dc6d69a1d9f5cba1b4f600a1b4bdf9a1a92119a1a8ec33a19f4deca18800afa178987aa1601698a1586126a14ad888a149d004a123f425a11b25dca0fc0f5fa0f10aa6a0ed4e04a0eae176
  | 7, 0 => 0xa3e8af9ca3ddcb09a3d6e8c0a3c505aea399ef4ea399ef4ea3958a15a37c048aa377c9cba372ebf9a34778bba33ad388a33252f1a3229c6aa3186e42a30b64cfa3097260a2faec25a2f03b51a2ed2d7ba2e38440a2dc8c15a2d831c3a2cf9d78a2cedebda2ccc492a2c944b0a2c13b9ca298db8ba285aadba2732fbfa25e0034
  | 7, 1 => 0xa5788ff0a5620995a5591037a53fd3dba53b9177a535273ba52a0190a51d7d38a4fd681ea4eaf48aa4e60a14a4da0093a4c335caa4b405efa4acd690a49434baa48e7553a487b7efa4873f19a46f5293a4679986a4616158a4384eb3a4374fbaa4358ce9a43096d9a42bf2b8a4211e7fa4158cb5a404782aa3f59836a3ea6c2a
  | 7, 2 => 0xa6faf9e5a6f9e8e0a6f5e128a6f3e43da6f33f59a6eeed8da6eacfb3a6e8199fa6c943ffa6b43742a6a688a3a6a3664aa699d51fa67293aba66f7047a6691968a6605331a657f3daa65476f8a650b678a639ba88a62b3c3ca62a33eba603a8e0a5fb7668a5e66c53a5d0b634a59c038da59b5a7da5869f08a58410a7a57d7993
  | 7, 3 => 0xa92f3cd2a90f59bca907c8e2a8d5f538a8be33c7a8b34e00a8a7ab37a89f10b1a882f297a87e20ffa8685ae9a85ad241a83314fda82de95ea827710aa8196015a8116d6ba80900c2a80135cfa7eeedc5a7ed19e2a7e90f73a7e0fd92a7d34019a7d2f721a7c88160a7869d90a768b510a7530f43a740313ca72987f1a711d3d8
  | 7, 4 => 0xaa5d85ecaa51e79aaa517f84aa455f96aa3837d2aa323fa9aa308e3baa2db68eaa298a78aa213c0baa201928aa16228daa08e0e5aa05fa06a9fd5fb5a9f09a00a9e6901aa9c600c8a9c4b269a9c3df6ba9beb74ea9ae4280a9a9d9cea99d2d55a998b161a9925b90a988a8cda967e413a966eb54a94bdff6a9485b6ea9449100
  | 7, 5 => 0xaba60f59aba573a2aba1d862aba0ea95ab94e504ab943f74ab8f247fab7d8e4bab7922f0ab739013ab6513e9ab634f6eab4e3e4dab2b4df8ab2552b6ab16aa6cab1520d5ab0a09f3ab08a565aafa31b6aad79bddaad5ef6caac4e4c3aab35399aaaf83ebaaabbb55aaa075f1aa8dd624aa894311aa7e0b3eaa7d508caa7b33cd
  | 7, 6 => 0xad1ed7f3ad15a550ad146576acf504abace2d685acdab745acce8a65acc7522cacbefcbbacb9e93eacb98735ac9d1dfbac9b094aac9ada34ac9a6cedac98b26aac95eca6ac899c89ac8867f5ac8081aeac7dfab4ac563ab8ac3e94e4ac34463aac2c0da7ac284ec4ac26af46ac246928abfa56ccabdc1b13abcc38feabb9015a
  | 7, 7 => 0xae8bab6dae88f7e4ae8756a8ae8455baae64e262ae603483ae3f5295ae38aa60ae234959ae1dfe99ae0d227dae021e68adf51376ade6f5d7add85075add5d740add3dd28adcb96e1adafcf3aad9a826aad946076ad945c5ead85a3d0ad827098ad7c75eaad75d657ad711e4ead617dfead52a182ad43f5bcad40f30ead21236c
  | 7, 8 => 0xafefa509afed84fbafd8e8f9afd28754afc52f0dafbbd4b6afb58ab8af78a15baf6fce71af6d4634af6c8ebeaf69ec5baf52b9b9af42029daf40de72af2447eaaf1a5cedaf17a8f8af122c58af079f31af04efe8aefbc557aef069a6aee37decaee34d86aed0d9b4aebb647aaebaa917aea811a5aea76ce7ae975d41ae91dc43
  | 7, 9 => 0xb14c5e8fb1315dfab118c47eb1138447b10c94dfb0fe4887b0f53bcbb0ea97b8b0e51a8eb0dd8404b0d4e2a9b0cd890bb0ad69acb0a89a11b0a7ad8bb0a01feeb09ac013b084db63b06e4975b059dd88b0554808b0529713b048b157b04708ebb03b95d2b033dd7bb02b315db026e32cb01ce50db002fb13aff7c340aff7088e
  | 7, 10 => 0xb2778c9db2612bb7b25ec389b25d1ff4b255bb31b24ed94eb2457846b23bfe6cb23398e9b22ec078b21e62feb20ccd88b20a36c8b1f5a07fb1da0c04b1d1b1cfb1d19b4cb1bc1651b1bab669b1ab930cb1a89f2cb19e212ab195b979b192d98eb18fd912b181e669b17bea16b170530eb16232a0b1604828b15799f5b14d5149
  | 7, 11 => 0xb3e7d604b3d23567b3cfc8ffb3c7c84eb3bfd836b3b90a97b3a64476b3942dfbb38c8195b3851091b36dedb3b3651d0db35f2ce0b35ab5f5b359f8eeb34e9e4bb3479a61b3399a3ab3388147b3303b4fb320fa69b307a45ab2edaf74b2e3fc15b2d85641b2bfdb80b2bf8ef2b2b70158b2aad384b2a5cc3fb2a2b73cb2846735
  | 7, 12 => 0xb56f738fb56f057ab55dae7bb55b18dfb54a8b95b52c2b70b5236ae6b516e09bb50abb19b5056beeb4ec0be1b4e13d1bb4cb3a7ab4bc053ab4b8a878b4b7c8f2b4b46ec3b4b25b5fb4b25794b484e636b4828c3bb482292cb4617f32b4562d16b448629db42fa601b424eb3db4236073b4084121b40686c5b3f7f5a3b3f1addd
  | 7, 13 => 0xb6b38e93b6a69b4fb69e440bb68e9a1fb679bf4db677e2a3b65a8939b651f8a9b6446390b63f3f57b636de7cb62c2146b61ac6e9b61a1611b618a957b614625eb60e6492b60c745ab5f2b374b5f084f4b5e730bab5e42b7cb5d9e5d7b5d85ad1b5c8c1d3b5c7876db5bb9692b5b79ad0b5b3de8ab5affe1cb5a19036b5731451
  | 7, 14 => 0xb8425dabb83ac89ab830b95ab830b95ab82b7d89b81cc211b816ad2ab8103e6db80e8591b7f59636b7f4cad0b7f3b08ab7d1ec76b7c7b85cb7a1f8e6b7889297b77a722cb7764a84b76ac756b745232db7446073b73c2a79b7380664b73058d7b722ca99b71fec24b713b20bb7082388b6e6dc0fb6d9ef6eb6d3e0a1b6c99563
  | 7, 15 => 0xb9df21f1b9d32464b9cb8597b9bf1a8bb9b5b33ab99df7d9b998387ab9887861b9720f33b96bd019b94c8478b9458d9fb9430bb3b9333a3fb910ea20b907c735b8f2e00fb8ef502cb8ef2528b8dd0963b8dba0dbb8d25f85b8cc7667b8c6b72eb8c338e1b8b5cd90b8b48829b8a20572b89cd565b8684306b86107e1b84c9ec4
  | 8, 0 => 0xbb1b8661bb1b68d8bb1a188dbb140e92bb1219f1baf590f1bacb42e4bacaad2cbac538c9bab793e9ba9aa625ba9426dcba8cbfabba852921ba7d3ee8ba7800aeba777cb8ba686b1eba555f97ba46a6b6ba40fc7dba3ea43cba3742a8ba319501ba2cabeaba2c0f96ba25beacba0b7445ba085e64b9f6481db9f19f6ab9edb112
  | 8, 1 => 0xbcba334bbca651abbc94ab4fbc942a29bc79012ebc782aa4bc765634bc5b33afbc52f7c5bc3d546abc342cf2bc179aa5bc0919b7bc0160d7bbe7b190bbe2d0e5bbdd77fdbbdcf8d8bbd80e22bbd05803bbc3dd79bbc35667bbc021d2bb998b46bb947eebbb75eee0bb6ec8eebb659bcabb572918bb4aacb6bb2314fdbb1e9051
  | 8, 2 => 0xbe0e8be9be025d05bdf953fcbdedb80dbde332e1bddcc52bbdb65b9dbda9e6e4bda0503abd90652cbd90652cbd87b800bd7e88f9bd78690fbd5ce55ebd5476a2bd511089bd50c171bd49ce03bd3fb2e3bd32cf9cbd2bc8f4bd2a9ebbbd1700a7bd10eef8bd10294ebd0386ecbcfbcb42bcf60f21bcee4c23bcee3666bce7db58
  | 8, 3 => 0xbf902e62bf8339aabf6e8921bf656738bf55895dbf45a86fbf407e19bf38ac04bf2ad99cbf2007abbf038058bf00165cbefb0355bee98dc1bed7d7d7bed581b4beccc654beb86637beb30f27beacf241be9e29dbbe9e1862be9cab83be98bda5be957043be91303cbe8333f3be71c045be7103b7be5db368be4f4c22be4a904a
  | 8, 4 => 0xc084b0c8c079fe43c07706d3c05eca06c05d6dbbc047b442c0443778c03631e2c0306e02c03034ccc028a329c02020f0c00de526c00d69b0c009414fc0027158bff998ccbff6e7bbbff565f4bff1f2debff16962bff02f90bfd8b6c5bfd32729bfd17b26bfce0cbbbfc4e0bcbfb4c040bfb4812dbfa58330bfa00312bf92470e
  | 8, 5 => 0xc13d2060c13d0e69c13d0e69c13496e6c12b2de5c128554ec1267edec123dedec1237a7bc121998ac11bcf29c1187e2ac1131ad3c10cda11c10c034dc1060f82c1011fdfc0fe6b42c0f5510ac0f14607c0ebaaa8c0e4e2a8c0dd07b1c0d28a1bc0d06d60c0bea736c0ba56f9c0b976d0c0b93c97c0a06eabc09e56ddc08f46d8
  | 8, 6 => 0xc2e45309c2db3e98c2b63023c28efd93c289ec04c26ae5e5c2663921c2658259c253149cc232ff82c2169881c2134dd2c20a255dc1fb39a5c1fb254ec1ee29b9c1e69fbec1e52bbbc1e4f58fc1dc9d25c1cc6660c1c94451c1be826ec1bd0c67c1ae040ac1ad6c93c19305edc1900905c1748b45c171c49fc16b9841c14bf73f
  | 8, 7 => 0xc3fb6a3fc3ed4320c3ed4320c3eb011fc3e05dccc3dbdbd1c3c92600c3be108bc3ba26e9c3b91a14c3b17c83c3a7309dc39b78adc3946109c390719dc3905722c38a53fac3820447c380ad1bc37ef0c1c37bc2d8c375445cc3626eadc3555489c354899dc34f0978c33afd2ec316de79c310cec2c30c7db6c3007c78c2ff4977
  | 8, 8 => 0xc601b74cc5ed2f98c5e3d133c5d6286ec5a2e5dcc5a2b256c5980a4ec594684dc58f557bc5842e90c5827d08c56d593cc5652761c5642a46c52f761cc5284c7cc50d9113c5021d7bc4f75a2bc4e0c500c4d0a005c4ca8d65c4b46e2cc490eea9c4842a5dc42f8044c42943a4c428464bc41bcb5dc4169eb5c41254dcc40a878e
  | 8, 9 => 0xc75e95e3c73a34a5c710647dc6f3d974c6ec3adec6ea878ac6dcd74dc6d9f547c6d59854c6d348fec6ac8f8ec6a08f1ec69d0789c69a7945c67829fcc6775c35c669836ec6694dbac6644010c660a4ebc660848dc65a6094c6516c97c6514708c63ed23bc629efccc6220f2dc619e72dc6154442c6108118c609b076c603f463
  | 8, 10 => 0xc8be7693c8be4be1c8be4be1c8ab5d5ec89aae66c899d753c88d507ec88bc82cc877adadc8767168c8748319c8748319c84a8c20c838e442c8306266c822bf9bc8228c05c821c892c8151d54c800c2a8c7f5ac30c7f0c5d1c7d57e2fc7d21dc8c7cc97a7c7c075b4c79ceeacc792020dc7850255c77bcf53c76b9611c76b85ea
  | 8, 11 => 0xc9d383b5c9d081b8c9cd6f8ac9cc900dc9c2a77cc9b63810c9b045adc9a9da63c99b6e1ec99635b9c9903a9fc984d597c981b232c97a2a8ac978eb67c9717e47c96ea33cc969dd9ec95b21d3c95a8cdac9372f45c934bacfc92693e7c9230840c919f90cc9114a00c90ca768c8fa651dc8de3ee3c8d15d06c8cc0ddfc8bebf4b
  | 8, 12 => 0xcb2a6ac6cb27d9f3cb223639cb201d22cb18dc54caff30c8cadbfc00cad823d3cace6400cac42898cab7c6bdcaaf25f8caaad0a5ca9d9f9cca874915ca74e7ffca71a686ca6bc12dca6bc12dca685f4bca4e6fe0ca4d8fccca4b5a8bca405de0ca40335aca3cbd6dca1903fdca096c8dca0491a5c9f72223c9eb6809c9d5f430
  | 8, 13 => 0xcd262375cd057d8accfd05deccf47b30ccea34ebccbe06c9ccbda628ccb0b384cc868f7acc75bb42cc718dc4cc63d00ccc568f4fcc4cdde4cc3a2576cc369e00cc22e3f4cc1aa0c5cc191550cc1636a6cbfde643cbec73b5cbd50d94cbd15768cbcf2029cbc35c7ecbbe8f48cbbaa810cb725dc4cb66935bcb5fc22acb3d7046
  | 8, 14 => 0xcefe288aceea8ddfcee907b1cedd9047ced2c470cebb70d9ce979268ce8d516dce7d6373ce5ebb41ce39ea89ce272049ce15b215ce138f55cde9f2c5cde6334acdd7a0cbcdd2dbf9cdc54888cdb30171cdae1dfecda8944bcda19699cd9dcbf0cd89d9c4cd739b16cd5f81f8cd58501fcd547d70cd435f37cd41ed7ccd2b6947
  | 8, 15 => 0xd0904d59d086cf10d082ba67d07c66ffd0740d90d0633462d057dedbd0506760d04c7f0cd0475585d03d4405d0357983d027b70cd0273ac7d01f4190d00a47f9d009dacdd0046916cfe91e71cfcf2719cfcb96f0cfbae6e5cfb5b493cfb15342cf8eb9c2cf4d8238cf4a0595cf2c5d83cf0d61a9cf0d4e96cf0d2d7ecf0b6063
  | 9, 0 => 0xd1f6ba48d1eea4d9d1db6addd1d47db8d1c7dd57d1bc52bfd1af7549d1abc714d1a7a777d1890a9ad17bdb42d16ef3a3d1649d64d15e89d4d1583dc0d1525301d1500e1dd14efd0dd13efc2ad1314e59d116d322d10c44ccd0fa2e10d0e06402d0e03beed0ce103bd0c9770ad0ae65afd0ad6342d09e06abd09c64edd0973487
  | 9, 1 => 0xd3370f3fd33259f7d32dfd4bd3153ddcd30e141dd305d17cd3022985d30218f6d2fa06cfd2e0c367d2dd7024d2d939fad2d87c0dd2d6e79bd2b69c18d2b33111d29d4b70d291333ed28bfd78d280674ed27fd65cd27ccc2fd278b09dd26d8734d25fb4dbd25566e5d244510ad21605c5d20ea279d20bd017d2087287d20785d3
  | 9, 2 => 0xd51322b0d506c31fd500007cd4f9a738d4f78876d4e838e9d4e123d5d4b62cc2d483b56ad45d251cd458b506d44df1efd44b8cdbd4495c25d437207ad4292f62d422d14fd409bda1d40732cfd3f37efbd3dbbd72d3cc87a7d3c82388d3c442e5d3b9186cd3a52e98d3725b40d36f0de5d366c7bcd3647daad35ad958d338c208
  | 9, 3 => 0xd68b094bd689f77ed689e10cd64edc74d64e222dd64db336d64a210fd6432f0cd63c5809d635b2abd615cb53d6153ad8d609451cd6074082d603ef3bd5f98b40d5f7def0d5f6b3fed5e03e1fd5dea80bd5d86c59d5bef380d5bcc368d59bb7cad5978e50d5856e13d56b5a2fd54d6f1fd54378f0d54315a3d53345a9d52cc6ad
  | 9, 4 => 0xd7ae85dbd7a0d00cd790c78cd78e6365d77fce13d77ad1f0d771f9f1d76d774ed7682aabd7548774d74c83b0d743bb6fd73ac16fd7310763d7277235d723b204d71fe0a3d6ff7e03d6edb98ed6d2db9cd6d1f5c2d6d0e839d6c78eded6c51b60d6c4b86fd6bbe7dbd6b7daf3d6b5878fd6b146fbd6990a5bd6960738d691690f
  | 9, 5 => 0xd9792261d963969cd957be34d9377d13d8fe4685d8ea582cd8e5813ad8de58cad8dd72ebd8db92d3d8d7e2e0d8d43845d8cfb7b9d8c9bc87d8b84e24d8b411a1d8abc40fd89577a1d89520d6d8911d14d8754cabd861911dd8579637d8507246d8460397d83d1449d83879b0d81eb836d7fc559ad7f1ca90d7f08921d7e0f73c
  | 9, 6 => 0xdabb8301dab27f96da9f6680da9f0b79da887402da6e90bbda6c5b72da61f0ebda5fac4eda47f5cdda30b822da260261da1c2b38da121ad5d9f24581d9f207b9d9f03891d9e389b8d9df7d44d9d62c4bd9d6161dd9c48050d9bfed7cd9bc0ad7d9bab57fd9af581ad9a5a3c6d9a1dc0fd987923cd9839b1bd982279dd97f48d2
  | 9, 7 => 0xdc1db169dc1008dfdc0af3fcdc0a1cc1dc046122dbfa5102dbe52ff8dbca2445dbc3d911dbba6b35dbabf0addba2ebc8db9f8984db9cc5bcdb929125db88dadfdb87ea87db84e94bdb753827db593215db4d9fd7db46463bdb1f60b2db0fc69fdafddad9dafc0a4edaf01f6ddad81e3ddacfd15edaccca9bdaca0ceddac4c7ed
  | 9, 8 => 0xddfc64c0ddfbcbedddf88fc8ddcd69f5ddb4c69fddac1aa1dda363b7dd7c1ae3dd51e774dd3e1869dd19e7ebdd141010dd0b7e1ddcf3c012dced0636dcea20c6dce9e0f9dce76117dce65983dccfb4f9dcc2d187dc9891b1dc87d42edc8389e5dc80d313dc63de6fdc5e6c61dc5b6630dc4c1ee4dc412b9adc34bcc2dc2d7634
  | 9, 9 => 0xdef2da63def03c91dee9caafdee8e6c7ded5d18ddecb73efdec49dcfdec1920edeb6ebd9deb5176fdea90747de9e8786de98e2d5de9653e3de819a9dde7f81fbde7f1039de6537ecde60f554de5ebcd7de5ac710de59b540de4fdfccde34e68dde338435de313e9bde209e88de202ff8de1dbdfede1ca882de117595de0c645c
  | 9, 10 => 0xe057f395e03d00d8e039b021e032787ae031d8cee02cc95fe02a4f67e0213680e0199af8e002dc5fdff7f527dfe27562dfe01e48dfdfa2a9dfdec5fadfc679d2dfc532d5dfada9bddf984270df8f4002df780639df541180df4f684ddf4439bddf441302df399aafdf346d81df17b8c0df14314adf0735f5df05da09def334ec
  | 9, 11 => 0xe192f283e18219ade181f4ace170d745e15d4314e15c7504e14961b0e1418bf8e137e35ee1368e30e13517a4e12c78d2e126965ee125574de11dfc85e10b092ae109258be10753dde0eb6191e0dc9022e0d62036e0bfeb5ee0bd380de0af4f76e0a45a47e09a63b5e093081ce0902899e08e6bf0e089d5a0e07a62ade06a076a
  | 9, 12 => 0xe2f88b1de2f57b24e2f56143e2ebd1d4e2e551dbe2e2e544e2df1d36e2aa1ac5e2993c4de2871e81e27dca30e261e948e257f877e246a4bbe23a694de233806be2292b14e20bb5dce1fee00ee1fb86d1e1f77571e1f32e5fe1e5438ae1dbd606e1cae755e1c03c2fe1bdc2f9e1bb531ce1af1523e1add2afe1a643b2e195c3e9
  | 9, 13 => 0xe4b456ace4aa57d8e4a9591de49b5665e488c8c2e471bf57e467b19de461558be4515f75e44d79b3e4492e58e42a9e2ee42981f8e404188ce3f98999e3d73919e3d1ac90e3d0ff9de3b49442e3aa57cfe3990f26e382867ae37b4d59e377dcede370b8a6e353c512e3451f2ee33a6a13e326e566e30defb4e307da16e305ad14
  | 9, 14 => 0xe671dc28e623ea1ae6216717e6123624e5f3e03fe5b1ca9ce5b1ad0de5ad96fde5997427e58e4d7de58a3997e57f48f9e57f464ee5772899e56989b1e54852fee544b869e541c8b0e53f524be53833d7e53492bbe50b1e66e508076ce4f91e44e4f5dc6de4f000aee4ef41f7e4dd2b0be4dbee2de4d8e858e4ca8980e4b7b632
  | 9, 15 => 0xe7da1351e7b30667e7a2e316e79a8d98e7987e26e7901614e77232fce76b35abe766f48ce766b845e7569037e7505d12e74bb371e728cd25e722c0c9e704712ce7033886e701fca2e6ffb2cce6f4ef21e6f01764e6ecde9be6ce0645e6c7e01ae6bcf251e6b7bdb4e6b27bb2e6a715abe67a9c29e67a2245e6755a27e67491b7
  | 10, 0 => 0xe8ae0d2ee8ad52b4e8a249b7e8998ce3e8970f1be890fecae88f1700e88a9477e87d46e9e879f257e8657b6ee864fc49e8574e26e85403e5e84f9168e84cdc29e848c7c9e8262a72e82012b6e81eb21ee8163365e8141c73e812f09be80ec238e800e36fe8009491e7f2720ee7f099efe7e9073ae7e884c7e7dbe6aee7da9f33
  | 10, 1 => 0xe9fffe70e9fcd2eae9f833e8e9d5c736e9cd8c4be9a794c4e9a4e76be9a45b79e9a22856e99ef5d0e99e572ee98a43f4e9864526e9654ff3e96542fde9335c5ee92e538de91e1cc1e91d37f6e911e21de90ef610e904b78de8f659bfe8e9f036e8d64046e8c5da61e8c57394e8c1d16ee8ba8958e8b63bb8e8b1a64ae8afb846
  | 10, 2 => 0xeb7fe231eb7c7125eb73ee43eb4b5662eb44e78eeb419e11eb3a96e7eb2e7e61eb23423eeb0953a7eb03f199eaf9a8feeaf75fe7eaf46e97ead31309ead15d8deac8030feac53844eab157f3eaab8522eaa58ff1ea805a00ea7aef22ea7a22d2ea696927ea693af3ea545572ea36683bea25bdb9ea21c2cbea1de8bbea04a949
  | 10, 3 => 0xed0cd9cdecfbba79ece9466cece6a109eccc3ae9eccc28b7ecc5ec2eecbe6064ecbcf464ecb88edeecacd379eca58edbec9da45fec9a3a9fec964efaec88e9edec826c9bec5bac30ec351536ec2c76a6ec286e3eec0bf865ebf99f65ebe992f6ebe3fb48ebe023c9ebdf7fe0ebdd8b3febcae397eb9bbf90eb939684eb830537
  | 10, 4 => 0xee376a7bee2db44cee262357ee1a8489ee18e903edf88918edeac3b7ede9f81cede4728cedcc7863edcb8a32edc98fc0edaf2a9beda69c56eda336bded91fb2fed72db69ed6768eaed54f9f3ed541889ed50229ced4b75d8ed48e777ed3bb821ed3aa938ed29d8c8ed2766c2ed26b3d8ed22d478ed11c645ed111ae8ed0cdf59
  | 10, 5 => 0xef8bcaceef7b4bf9ef6b2973ef67b3ecef584112ef51046def4a4707ef467a4def40de6fef3d8779ef377967ef246c77ef176d8aef170d33ef147c28ef125daaef11b5c5eefd373aeedfac44eecd9f1ceeccda41eeaf2ad3ee8983f7ee809499ee720066ee6cf900ee628b0eee4ef717ee4cb992ee4c6a86ee43da5dee3a00ac
  | 10, 6 => 0xf13fe41cf13ed332f12c6e28f113e2edf1108df9f1026879f10013fff0e8f00ef0ddd751f0dba0c2f0cfd531f0cfcf49f0c349cff0c3129af0c19949f07bd7aef0768653f067b533f05eafe8f05df785f03b68e0f01c647af00ca44eeff8083aefec47daefe51410efe040f8ef9f9ea2ef998632ef97cdf1ef90d012ef8d69e0
  | 10, 7 => 0xf2a80e73f28eddfbf289ee59f2794859f276331bf2674b15f26714e1f258c791f2542255f248ba14f242275cf227d5f8f214a499f207135ff1fa41eef1da9b14f1cbf176f1c75df9f1c23685f1a6b568f1a59afcf17fb5fcf178b172f1729228f16f57a7f16d4657f16cd6eff15f9456f15265a7f14cc09af1435485f1427821
  | 10, 8 => 0xf466e9fbf4596446f453c831f43823e1f434e4a9f4275a0ef425da9af41c6bfcf417015df4042d90f3ffc679f3fd68b8f3eeb199f3ed295af3dfcb13f3a76c4ef36dbbe3f366d293f362c0a3f34ec718f341f10af33910e5f32f282df30b7aecf3098a0bf2fe70d0f2ec498df2debf20f2d19fdef2bfa3c1f2ad5b78f2ac74be
  | 10, 9 => 0xf63ffc6bf6253e75f624c870f5fd8130f5de1bb5f5dd7b83f5d9c9f9f5d36dd0f5add0e3f5ad59d9f59c1d7df59aae10f598b3f8f5908795f58a9beff581fc2bf579a5c5f5771b22f55d5984f5588de7f54d8809f53f6d9df537a571f52db836f52a9d57f521435bf5173c9df5075374f4ed56e6f4e49888f4b9db7bf485760c
  | 10, 10 => 0xf8221013f80c3ee9f8013105f7ec6c8cf7e2bbf5f7df706ff7d6d316f7d27c4cf7bf66d4f7bbdf5ef7b5c5cff7b44128f7a9c64af78fa8e8f77d8d31f7706f81f75227bdf74618ccf7444814f728063bf6fcafeef6ef3721f6d97a82f6abef4cf69c8111f69aa527f6916e6ff684e2faf65f6de4f65d092af653bf9af64e4ba6
  | 10, 11 => 0xf9563be7f9468895f9280c8bf908cb4bf8fd8358f8f5cf14f8f00299f8ece7d1f8ec31c0f8ddae00f8dbae52f8da03c8f8d7eea1f8d1c826f8c51192f8b3687bf8b2f8c9f8a608faf8a2fd50f8963a0ff8932ca9f88dc20af88c7a22f8829991f87369b2f868355cf859363bf8545dd7f846e4aef82d4f1ff82c2a18f8272a33
  | 10, 12 => 0xfb3975cbfb1f8cc5fb136ca9fafc3afbfaf4298ffae8c515fae5d139fad0eee3facf22b4fac5de34fac4810efaba74a0fa9ef503fa98ef29fa64d05ffa5c4a86fa4ad27afa2ee969fa19c0eefa10ab2ffa005413fa0043e6f9f86fb9f9bda123f9b66a77f9b3e44cf9a91e46f99fbbfbf986830cf9795084f96f16cff9661fb4
  | 10, 13 => 0xfc9976d2fc9158aafc8ceee4fc809cc2fc7e5f57fc7d7f48fc7d01f1fc783667fc720064fc6e1d69fc6b5f83fc616b3efc5d9c59fc3536dbfc30fe93fc183d8cfc00654dfbfeaceefbfb02c5fbf1e326fbf082a4fbcee50bfbcb5d95fbc22185fba0e39dfb92a5d8fb856700fb7a9746fb630a87fb562a33fb4896befb4268df
  | 10, 14 => 0xfe351e40fe1f6ec9fe1f6009fe0bb79afe027c2afdf6d6dbfdeca868fde720aefde35fe3fdd6cfe1fdd18343fdb67af3fdb029e1fd8d98a3fd8d8edbfd8a6f67fd6c8fc1fd6c3c1afd6beabbfd51f9a7fd3763c0fd33dc4afd32281efd2a3677fd22448cfcffd672fcf47513fcd01b53fccf430dfccf1821fccdd539fcc52baa
  | 10, 15 => 0xffe4a899ffdedfb5ffde0d75ffd3d5a0ffc3d4d4ffb5ff2dff8f79bdff88f7fbff83dcc8ff7000b1ff5fffe5ff5b45e4ff58b361ff2a7867ff1923dfff094d86fefd9bfefeecef14fed322d3fed08b1ffec2c361fea0de41fe98b90ffe966500fe8fe062fe8ccc5efe7bd8c1fe7b2630fe6b6602fe68771dfe4eb533fe3e0df9
  | 11, 0 => 0xfff94eb5fff6fdfa
  | _, _ => 0

private def cutHash (i : Nat) : Nat :=
  ((cutHashPages (i / 512) (i / 32 % 16)) >>>
    ((i % 32) * 32)) &&& 0xffffffff

set_option maxRecDepth 10000 in
private def cutStartPages : Nat → Nat → Nat
  | 0, 0 => 0x1600aac52c27f133894447822410387d43c81c40d786643101730ac850024c10c07a036c18e0b6050024c0e405a02300b002a000
  | 0, 1 => 0x2a614eca4451328293ac9b04c0258127491247222f912886c4202058ff07ce3d11df8ea871c3741b30d3466a31e1850c085e42df
  | 0, 2 => 0x408a000fc87d13df9ea8f1c77a3b31d3ce5c71037a9b64d9c6b73539a4cd02675331991cc72624301179cba25b82d41638ae455e
  | 0, 3 => 0x579ab89592ab0549aa114e0a5b52028a543ea024f5a74d3689a04c2a5a12a2938490a41d1e08dd463a2dd142887438a151078825
  | 0, 4 => 0x6dcb691b1ed7f6b73571a8ed3068cb4019e0cd165b328990ec7162e3115862c1c6062fc57c8bd05df2ea9714b775b12d41656b11
  | 0, 5 => 0x83a417a08b03280dc00dfe0fd77e23eb9f2cf827b53d4de76f22785bbd1dbaec4756ba49cfae6d7303921c70e22707b7d9bc8dcf
  | 0, 6 => 0x9a0cc826272fb9744b4a5792a4947c9c64bb24d91c48824151ee8f0474a37d1ac8cdc60e2cb14c89ec47e21d100870c34e15f090
  | 0, 7 => 0xaf8576eb8f5afaced62aaf955daa654f6a49516a83d3ca9b34c9a57d26e8ff46aa2ad1028554069f74f727933b29d04e3a6dd356
  | 0, 8 => 0x1602
  | _, _ => 0

private def cutStart (i : Nat) : Nat :=
  ((cutStartPages (i / 512) (i / 32 % 16)) >>>
    ((i % 32) * 13)) &&& 0x1fff

set_option maxRecDepth 10000 in
private def cutCodePages : Nat → Nat → Nat
  | 0, 0 => 0x24c7e00000376dc0059b344f80071cb31f001d52723fa0ad0acc5c00000a09f8008b4b317000001b47c003a2ea7bc0050e598f80000084ff001686c5ee00000136fc000005f8f8000014b7f
  | 0, 1 => 0xd5722a2d660000043ffc00669b43b8007def43b000700245e002dedb67c005989c9b800ea6def7000b30e8be002cdd7c7c00000e1ff800da8b77d001aaf3d3e001c8360af98479380d800e2a8e5f
  | 0, 2 => 0xaf9585661e001dc2ddf40046f131780000064bf598acd1cbb686452cc5c0057c519e800000b6ff000002f4fe00000132fc0051a598f800dd166df000b3164ba0000027efc0028c345e8008343a33
  | 0, 3 => 0x1b523cf6000000bdfc0046f20f7800e5a679f000002027e0034111fbc000005f7f800b293eb7000003c5fe0022abd6dc00000131f800000efbf00000054fe00000282fc006b4cd2f80059846df
  | 0, 4 => 0xff537f600000097fc00000f23f8005982c5f00161ddc6600000511dc00000d6bf8000007dbf000003317e00362acc7c0065a9e1b8004ec263b0000008afe00000107fc00000741f800e2e8d1f
  | 0, 5 => 0xc349a7a003a2bffec006a77df78000014b3f000e7cb3be002003b8ec00479771d800001527f0000029a7e001e81b3ed962cc472e000f186cfe000000d26e003ba9e8f800390599780000148ff
  | 0, 6 => 0x1148ecf6002b2cf0dc0051d0e7b800b36531f0000011efe00355d61bc00000e71f800001c37f0000023c76000006ebfc000000adf8000007abf00000214fe0027828fdc00000091f8007fa79fb
  | 0, 7 => 0x38ffe00000017fc000001a9f800000cb3f0000009cf6002842cc7c0000071ffda1756b317001df2be3e0016600f7c0078c9c178008decb2f00000220ffaad662b3b40079a598f8005e6bc1f
  | 0, 8 => 0x937e00000221fc007685b1eda159876575988f81e3a003414bdbc0000065ff800000edff000000ae7eb31599c034001b31317000b366cfe5988e4742a001b0357ec00479473c800518533d
  | 0, 9 => 0x3187e00000462fc000007abf80000141bf000000807e00000360ec00000357f800598a25f0018f117da0023f2397c000007a5f800000207f9151f9dc360025cca77c00000e81ff174725319
  | 0, 10 => 0x38abe003aa8e87c00000eabf8005ba68bd000000f5fe0017fafc7c0078ce7cf800e8ba0af000002287e0000021bfc00000d55f800001a67f00195538f6002ee39f7c006d47a1d800e1c509f
  | 0, 11 => 0x3357e002cbaccdc003d0771d800638b31f001ae23f3e003279d9bc006018b5bf30566700f001d54d16e001dc229dc0057c5bbe800e123e5f000001c97e002f148abc006697fbd8000007d7f
  | 0, 12 => 0x11e4d176000000a6fc00586598bda159853130000035d7e001bda39dc002cc1d0f800000b33f000e51663e000004d3fc0046f59978009a71bef00114ddc76000002def400601972f80000060bf
  | 0, 13 => 0xe408fde00000465fc004b9566f800b7ae42f001b5353de0019623e78003d0473c80000001ff001cc300bf6856623e5c0045a567b800af91e7b0000011afe0000072cfc004df9a37da77706cf6
  | 0, 14 => 0x1dc700be0033d0e87c00000cf5fda1598701700000152fe00000477fc006a7bad7800f186f2f0019e959ba002aa2cc5c00000047f800720dee7000e7cbf3e00000570fc0069c5677800000903f
  | 0, 15 => 0xb74a67a000001d7fc00682b433800d4eee2f001cc159be003413efbf415dc5987800001a45f00000184fe000000e9fc00000441f800001737f001d639a3e003c658cbc00734367f000000b1bf
  | 1, 0 => 0x21fe00000616fc0039f4e2f800000ba7f0012e5963c00000362fc00000c49f800a0b3937000001a6fe003c672a7c0046a598f800001313f0008f8742e0022d32cd800000d11f800b4eb6bd
  | 1, 1 => 0x1c5eee3e002cdd8cbc000003fff800756d2fd0000016d7fe33ba9c03c00665598f80087c9c7b0000039ebe0000042efc00000e1cf800e68ffbb0000017afe00000627fc00771566f80000199ff
  | 1, 2 => 0x32dfe0023c94cefa2acc23ee800f193c370000023f3e0000066dfc00730658f0006da5fbd00000114feda16626d780047e8de780000115b7000b68d16fe339a6ab3c006a74736eab5989c5b
  | 1, 3 => 0xb42b30d92e0000074efc00000ecdf8007a068bb000003647e00000243fc00000e6bf8000011b3f0012e4742e000004e7fc00000e5bf8006a25f9f001e327d6e003950983c0046f8d978000009c3f
  | 1, 4 => 0x598acd57ba002b08e8bc000003bff800712e19f00000257fe0000052efc00555a9f7f8cd56b76d001a55cfbe003b8b2c78005a7adbb800af8f43b001a62786e003431b3f80000082ff800a5e5333
  | 1, 5 => 0x3a4fe0000055afc007457217800518137d000003c57e000004bbfc0000081bf800be17a5f0013c04c4e001bdb57dc007301d0b8005988d1f000001adfe002d39b3fb412cc2fc7800b36135f
  | 1, 6 => 0x13916cbe003b88e85c0000023ff800000d97f0011862d6e000000edfc00000b7bf800000d8770011bc8fde001bdb60dc0036a6cef800e2efc9f0013e84c4e00000719fc002cc2acf80000109bf
  | 1, 7 => 0x3ce7e000005e6fc00000c9ff800000ad7f00179a37dfa09662713c00000af3f800001577f000decb6ee002a891fdfc6775344bf8cd57002b00000324fe0000037bdc0048a7d9d800e2e5f9f
  | 1, 8 => 0x1c5d38be003bad9b7c0000063ff800001d97f0017a6ee3e0036a682bc006a7af9780000153ff001d9637de0000029dfc006a7345780000122ffb4f631dc4e000005fcff34acc57eeb2c4723a34
  | 1, 9 => 0x12d1663e003baa8cf5661a223ef00091516b7001835d5de0039a58cbc0000010d780000121ff9151be2d4e000e61a2f8003ef236f800b428e77000d49a8beb311c94c64003d0299d8000011f7f
  | 1, 10 => 0xfbdc85e00000249fc0000097bf800000dfbf000f59cfbe003ca4f0dc0000060df800ea6b53d00000261fe0025cc8a7c00682771780070c689fe82b3159ba0000020afc00000501f800eb86cfe
  | 1, 11 => 0x2b8fe0000030bfed0acc567a800e61229f0013f5b076003c61ccbc00000939f800e83aaef001dd6e83e00138a21ec004fa9efb800c24acef00000217fe00000739fc00000e35f800f3aff7b
  | 1, 12 => 0x12f7e00000563fc007349e1b800001b1bf000000da7e000004d6fc0000008cf800934ee1f0000037ffe000003a6fc0000076bfacc566a39d00000084fe000005e2fc0068247368000006a7f
  | 1, 13 => 0x9c8b31599e0000018bfc00000ab9f800000037f001cd27d6e00000472fc001f63857800d4e532f000003a2fe003b8c8a7c0039f71af800efdcc1f001aff433e00000052fc000000bdf800e8b1bef
  | 1, 14 => 0x169ec65e0034b682bc0071704ef800000a9bf001169d5efaae7d2b39c002dd09be800d0d632f001570d16e0000079efc006714e378000009ebf000001dffe000001bffc000006f5f800958f59f
  | 1, 15 => 0x10f7e0025c9d97c0000068bf800000e9ff00000392fe002f82cc7c0071645efda198ab317001168ecee001660bc7c00000c75f8007706cf7000a98d16f3f5662b374004b9756f8005984cdf
  | 2, 0 => 0x1915965e00000079fc00730756f8008fca31f0011e426f6000001d6fc003896b3d8000005cbf000000757e002db57c7eddda1598be827acb30f0013916eda000e891ff80000016dfda1598a557
  | 2, 1 => 0x1a1a7d6e003411a2bc00000d7bf800e1441df001cf5473e0035dcfadc007303b2f800d0d3c3700000073fe002a4295dc004738abb8000018bbf000b3146be00000018fc006bb9e1b800000dfff
  | 2, 2 => 0x169e7d6e003baaddf4006d0598f8007fa8e7b0011bdf7de0015fa71f400000c2ff800d055f2f001c5deb3e003b8bab7c005a79e1b8009c8e7df001521e07600000200fc0023e298d800a8ec9f7
  | 2, 3 => 0x1cd16eba002d3d3cdc004df73ef800000f03b000bc04c3e0036a390bc00000109fadd598acdd0000037c7e0000003ffc00000c77f8000016877001dc4ecbe00000070fc002cc230f800000fbff
  | 2, 4 => 0x1a2db07600272173dc000009d9b800cd366df0000008d7e00000581fc00000d68f8008b45333000002147e000004cafc00000b33f800eb9632f001da22d6e001e81b3f80000066ff800dcd9e9f
  | 2, 5 => 0x13ea456600000128fc00669519e800000e8ff000002a2fe000005cffc004fd8fcf800da98a2f0019eaee3e001dc390bc006ab5bb7800000c9bf000000257e003bac79ec004b9298d800b36f41b
  | 2, 6 => 0xf4026f6002b08bcbc00000dc5f800972701f001cc0a636002ceacc7c000008cff8006b268bb001168e06f2296628c74000006e3f8000006cff000002adfe000000417c003cf598d800001837f
  | 2, 7 => 0xb3125be00332bef7e353b83459800ea7427700000104be001f3acc7c0028c50de800f18c9df001d72786e0034114cbc00717a78f800be1586f0011fa2d3e001c8239b6cc2cc566e8008d4ee3b
  | 2, 8 => 0x1cc0e03fdd6d3adad40056d598f800001117fb4eb3138ba00000187fc00682b42f80093aeafd001e3287ee000003affc00000a77f800ee2531b000d80b876003ae4fadc003b8713be829c8b30f
  | 2, 9 => 0x2647e003b89c07c0000025ff800e2f391f0019e8bf3e00000207fc00000de3f8006d4d83b0013f5bdee000000c5fc00000041f800000b2ffd04b30351ecb11c94ce0006f49f5b8000005c3b
  | 2, 10 => 0x9145f87464001b92cc7c006d48df7800eea8a77000fdd663f22a2d17ecc00000b93f8008df16b7001772b0de0004c03c3c00000cddf800001053f0000027c7e000000c8fc004d19157800cf4f9df
  | 2, 11 => 0x2eb7e00000186fc00000d39f8008f31dbb000002dd7e0038b2397c00000175f800d773ef70000026f7e002060406d1c94c1d18800d4e136f001dd5e876002d0aafdc00000ca37800001b53f
  | 2, 12 => 0x987e00237bb8bc0059b166f800bac68b7000003a5fe000003bdfc0000011dfe698f2702bf19aaf4f9e000003fdec0037b6f1b800001b3bf0019e938be00000718fc0030a298d8008ff1f9f
  | 2, 13 => 0xd04b75663a003559b3f80057c72178000002bbf000d49663e0000022cfc00000211f800d0ce27d00000043fe000003b8fc00000943f80072068af000ff4d166000004e6ffbada7367b00000025bf
  | 2, 14 => 0x1a43e0010007fb800000061f800da87b7e0000003ffe00334addf5eb2cc3807800000dbbf000003ba7e003c6479bc0058c7a178000009d7f0012f538f6000006e0fc004822f5d800aa87677
  | 2, 15 => 0x3b7fe003ca50fdc002cc04ef800d5796af0011e0de76003baea7bc00000e13f80072a701f001aad46720000051bdc005612fd7800000e27f001345d5de00000239f6d3da1b36b8008de8e6d
  | 3, 0 => 0xaa7e00339a8cf40000014bf8009c837af000001e67e000007127c00000d2df800ac29c6f0000000d7e0030848abc0075c7f5d8000009e7f0019a63cf600000356fc0056dac378004062c3e
  | 3, 1 => 0x361de001bcacc7c0040c598f800001d83f000002197e00000245fc0048a605e800000be7faf8b31533a0000012afc0067a9e4f800001a87f001cd287ee001c814cbc0060173ef8000007a3e
  | 3, 2 => 0x11bcd15e000005aafc0068252378000004fbf0019c5661e000003e3fc006ebdc8f800000f87f001848e05e00000274fc000005e5f800001e37f9c8ee1662e00334c01ec00000b2ff800000aabf
  | 3, 3 => 0x688ccfc0000057cfc004795675800eeafffbb42b3136ae002be46fbc00000345f80000110bf001e3288ee001a5acc7c0000055de80073eacdf000002a8fe000005fdfc001f6070f000000fc7f
  | 3, 4 => 0x9c8b30e01e0000005ffc0000040df800001ba3f0007a8bf7c002452c5f4005a19fbbda179eb333001c4d1cbe0033d3d67c00000e2cf8000007cbf000002d7de0034104dbc00000deff80000189bf
  | 3, 5 => 0x13e9663e001cfb2c78004c5972f800000ccff000003327fdd6d3d8c9c000008b77800eb0702f000000ba7f229d597ee80059b360f8009e0b31f001aff55be00262c5adc0036a6c3b800c3cb31f
  | 3, 6 => 0x3097fbaad0acc5c00495345b800a78b31fd05805661e0025ca957c0000092bf800d57632f001a7e7d6e00000218fc007537f7d800000633f00180449be00334bd0ec0045a52bb800e28885f
  | 3, 7 => 0x1cc14abe0032ac8aec00000177f80000104bf0000020c7600000480ff3b2cc5227800001693f001e31b0760000049efc00612345b800e61315f00000325fe000006b1fc002cc57ee800c64b31f
  | 3, 8 => 0x1e334fde0034c360ec0077198af800000533f00000295fe0000008bbc00717c02f8000003f1f001e316a3e0023794cbc00730c12f800b23639f00000310fe001cf8e85c00775d057800e0e38df
  | 3, 9 => 0x9c8b30d12e003c66a2bc003746c1d800d573c37000b307d3e003b8a957c00734d047800000d4ff000f58a15e002b0bd6bc00000463f800000b37f5989c4bf360017eacc7c00000aaffe82598accf
  | 3, 10 => 0x1e316f7a002cda397c0045a09ab800b7af47b000b30353e00000457fc00768c2178006c0262b001a9f34de00000758fc0072c9c8f800001457f001aae7d6e000004d1fc001b31d1f000001ca1f
  | 3, 11 => 0x1d0fe00146239f4006825bb6e82658b30e914ee1467200375beeec00000a13b800d049b5f00164538fa001662303e413ef3b2d800000d1fff18b3159ba0038bab37c004df598f8009f93177
  | 3, 12 => 0x914700bf740032a17abe3cacc380d8009f47477000f9ddc76001662667c002cc454b8009cc134f000002a3ee000002f4fdd5b9f7207800b30a57700166de6be0000044bfc0078ce4ef800cf5391f
  | 3, 13 => 0x1c5f1e3e00000181ff412cc1d03800000857f000bcd663a00000438fc0000072df8009e0ecb7001a7138f60027ebfdec00717658f2cc566260d000001aa7e003431d2f800775367b800f3ab77d
  | 3, 14 => 0x39f7e000006c2fd9623909ae0000016b7f000002f6fe0024539f7c0039009b7800c6450af0016c2c65e000005b2fe723ef771980000051ff001831663e000002c1fc00000e26fda179eb317
  | 3, 15 => 0xe4fe0034e4e49c00000585f800e2e3a17d5722966360039f1a2dc003f7771d800000a07f001a6348bfaad3891fe400000a67f8006e25f9f00122a1f76003c61d1bc002cc0aafbb84e268b3
  | 4, 0 => 0x9c8b3159da0000007efc002cc592f8000001eff000e248a7ae25661a2740078c8fcf800d572aaf000002937e00000610fc005619c978000000c7f00000047fe000005e5fc006725677800a1922b7
  | 4, 1 => 0x1291663e003be5617c0026d3b2f80000102ff00000368fe000002a1fc007945bde8005984f1f001e6a7d6e00000790fc00000805f800001987f000b30b33e0039a360ec0028c512ea391d01355
  | 4, 2 => 0x1aae7dee0000057bfc003ab73ef8008fc260f00000274fe00000152fc000008b9f80000086bf000000857e0000020dfe292cc236d800001afff001dd5c85e00355bfaefa2acc09ae8000015d7f
  | 4, 3 => 0x1dc56cbe0023f28cf6d0acc130be82914b30f001198d176001cf9d97c000000a7f80000166df000b751cfa000ae95c7c00000cb9f800b183a2f00000227f600341669bc000002edf800000f2ff
  | 4, 4 => 0x1dd5c4ee000000c3fc000007fdf800001367f001c988fbe00268cc5bc00000523f800000a33d000003957f685d02cc5c0078c6f7b8008dea32de68b3159ba00159a2fbc000001aff800e68b7bd
  | 4, 5 => 0x1a6df7de002d3b60ec00331598f8008f28e7b00000026fe0038bc8a7c000003f3f8000000a3f001a61bdee0023784dbc006866c1d800ac2b30f00183ce05e00000312fc000003a9f80000052bf
  | 4, 6 => 0x1031dc760031e22fbc00000137fe4f59846cf0013e8746e0000041ffc0075ca23b8000008bbf001a9e7cde001bd8989c006a72f57800000877f000002c87e002780e8dc007552bafacc566700f
  | 4, 7 => 0xaf8688746c0016615d7c00000689f800001acff000000b2fe000004bffc0000019dfda1658b31700120a3f3e001660b15c002cc1b0f800cca6f2f00000053fe00000009fc0039f720f800598b11d
  | 4, 8 => 0xd04b30ec9f69d662b37400000ef8f80059831df000000e7fe00218acc7c00000021f8005ba702d0000004f7fa19662b374000000d5780073e531b001275663e000001c8ff413ab5987800000cb7f
  | 4, 9 => 0x16f7e0039a47e7c00000f03f8000004f7f0000028c7e000003fbec0050552bb800001dd7f00171d59de000006cafc00000c1ff800ed14337000000e2fe001fe97cec007758df7800b3ab33d
  | 4, 10 => 0xf19cd2721e003aab2c78007173b2f800000d92f001d71b076000001fdfc0067ac02f800001361f001a9d663e000004c9fc00000347f800001cc7f0000005c7e001cf9c07c00717756f800eea68b7
  | 4, 11 => 0x1297e001a5a7ef400000603f80000040ff001b30d16e00000178fc00000a3dfeab9f49c73000f411cf600348e867c005e9914f800000047f001a09d03e00000134fc00000d99f8008a4b33b
  | 4, 12 => 0x13d5663e00334b90bc0000083df8000018aef000003007e00000383fc007551d0b800001137f0000013effe32722ddb40063c598f800001967f000f41e6f6003ba9edf8000005bbe800cf4acdf
  | 4, 13 => 0x1b47fa096623e3c006868fcff8cd569c6b001770d9fc0036a655bfae2cc566e800d771f9f598acd353a000001d2ff412cc29858008e6b31f001cd1bdee002dbd9b7c000007b7f8008f266fb
  | 4, 14 => 0x1a6ddc5e00300d61bc00000b6bf8000014ebf000003c1fe00000044fc00000c3bf800cf4cb1e0000023cf600000654bc005a78fcf8000009bff0011e4bbf6001cfb7b7c004798df5800001097b
  | 4, 15 => 0xf3fe003879d97c000008edf800001027f001b42705e0033d4f57c000004bbf800c9eb32f001e32d0ee003bfbfdec00717298d800000947f001a9d1cdfa09661c03c001a2089bf2a9145f9a
  | 5, 0 => 0x1c5ce03e0033d0e85c00000803d8000007ebf47253026b20000041bfc00717598eda15b4b31700000399ff228bf04d680000022ff800001373ff19cd16eba00000184fc0000037df8000013fbf
  | 5, 1 => 0x169dbdee0000024ffdd5b9059878003665fbe00169e85ee000002a3fc0000086ff8008c2b31f0016844c4e002d0d9bdc000000c178008f2e63b001a19bdee0027d290dc002b32857800ac2acef
  | 5, 2 => 0x149e456e003a0ce4bc005616597000eb91f9f001a09663e000007297c007292eef800001de7f000001f4fe0000031dfc007975bbe800000d63f0000013dfe00000531fc00000b17f800000277f
  | 5, 3 => 0x1e87600000669fc0072e367f0004e26cfe000001f57e00000444fc006ab3a5f000cd31bef001149663e003b8d917c0045223fdea77de764f000a30bf7200000161fc00000015f800001d6ff
  | 5, 4 => 0x1a0b3d3e001b517ee80000015ff8009faa33d001979663e0000054afed0acc23eb800000c57f001d7f8bbe0000051dfc00000499f800b0c9b77001b936a3f22a37acc3c00000dbbf800b373f5f
  | 5, 5 => 0x104c4c3e000003357f34cf0598b800af8f47b0011e62b6e0000054bfc005877a1d800000e07f0000015c7e001c29a2f40000050df80000011ff000001a4fe002b08e89e721a223fb0008dea1af
  | 5, 6 => 0x1fd7e00000464fc006d4807d800000e03f000001b3fe002ee58cbc0045a519e800cf5229f0018a06f5e000ec838f80000008bf800001133f001d71bdee00000254fc00741e68f80056666ef
  | 5, 7 => 0x1cc2823e00341239bc004da8fcf800000acbf001aae88ee003c647f7c0053d598f800c9e47ef00000353de003a9b90bc00000937fda7756b31d0018d5d5de002ff5a1dc00000cbbf800f18ff7b
  | 5, 8 => 0xead663e000006b7fc0000032df800598ab5f00153c8fde00000327fed0cbd598b8000012a7f756dedb0660022d098dc004bd915d800e82b77d001315cfbe0039a5a1dc000006e7f800b42f3fb
  | 5, 9 => 0x2a6fe0000026bfc00000ce3f8000004b3ff19cd3009e00000705fc00000e0ff8000018e3f0000001e7e00000054fc00714472e8008b441f7001c3ca3b6001cfa957c004b9130f800000c4ff
  | 5, 10 => 0x1aae187600343665bf412cc5676800e60261f000002817e00000468fc005dc9f5b800000d33f000003397e0000057efc00000135f800000e19f001772786e001fe898ac00000e07f800d1cdef7
  | 5, 11 => 0x70826de0033d1d97c00771130f8009c8b76f000a9938fa0011f230bc003b81b1d800ac322af001c5f023e00000500ffc66015bb68000000f7f0019e9d5be000000b3fc0058c2fd7f45b42b317
  | 5, 12 => 0x347e00000051fc000005cbf800eaa531b001a1ad0ee0036a3eeec0000009ff8007ac6cfe001aae37d60022d32cdc002cc160fb8934447fc0000006f7e0000041cfc006ab6c1d8006c0593b
  | 5, 13 => 0x1607e00000647ff414c559878000014c3f0000009ffe0035deb47c00000eadf80047c8ab700163138de002d3da1dc007303d4f8009fab77d000e41663e000005b1fc000007ffd800972cb1f
  | 5, 14 => 0x13e7e00000489fc00000d9ff800000907f001cc1963fa09662953c0000045ff800a6068b7000002fc3e000000a4fc004f02fdb800000d03f0000034efe002ffd9b7c000001b7f800ed0b31f
  | 5, 15 => 0x13f63cf6002f2561bc00000ce7feab598acdd001cd16ebe000003c3fc00000ea7f800000b7fd000b311f3e00000088fc00628598f800001783fb4f66de837a0ad0acc3c00000b99f8009f45fb7
  | 6, 0 => 0x3cffe002b0babbc0040502fd8005e2b31f001cb4ecbe000003cefc00771658f800914e83e000bfc697a0038bcc57c00000b6cf800cd3826f001e6a88ee00000265fc003d02ebd8000010d3f
  | 6, 1 => 0x19e8a63600000298fc00000a41f8005f83a1f0000017e7e000004f9fc000002b3f800f18ff5f000001027e00000194fc000002f5f8009e09c77001c5d4abe00000157fc00000ef1fda17deb317
  | 6, 2 => 0xda9467a0025cacc7c003946edb8000013b7f000001187e00000682bc0045a599b800001853f000b31063e000001bbf8007347fbd800e58701f001584ecde0027d271dc00555598f800518a0fd
  | 6, 3 => 0xa1fe000004c2fc00000f3bf800598b27d0019e8e03e001c8239bc00000029f8000019fbf001d72d0ee000006cdfc004fd1c6f8000014a3f000002c17e001dd04d5c00000bc7f800e54d49f
  | 6, 4 => 0x1a7fe0000071d7c000004b1f80000171ff001c5ceebe0000035dfc004e4367f000ca0702f000001517e0000049a7c00000a3ff800ca25cef001cc1663eb315991b7400000c6bf800b82b31f
  | 6, 5 => 0x1dc5663e001661137c002cc364f8000006c3f000b31253e00285acc7c0078cefef800001443f000003767f2296617e6c0000017df8008deb31f0000010a7e000004cadc00000c95fa712fc47f9
  | 6, 6 => 0x169dfef60033b2cc3eaa2cc236b800ac2532b000b748f7a00000359ec004fd7a1d800d0cff7b001aae3f3e0000042cfc00000653f80000160ff0000027b7e0000000efc0037b598f800000ca3f
  | 6, 7 => 0x1584e05e00000316ec003ec598f800000173f00000351fe000001a0fc003fa2fddf8cd04b76d0011fa2d2e00000120fc002cc486e8000019eff001e25fef6002c63d6bc0079d3dbf000000a5ff
  | 6, 8 => 0xdecb26e0000061ffc004ce6f7b800001cebf000b30d9bc00000494fc0069c915d8006d4d92f000000f2feb31599c0b76a5a1598b800b253c37000003287e003415a15c00339367f000d04fbdf
  | 6, 9 => 0xb42ee1662e00000239fc004fa7adb800000313f001229dc76001c12cc7c0046f4737800d4f3f6f00166ec63f22a37bb8ac004f07adb8006c03a3b0000019efe003412afbc006ab6f7b800598965f
  | 6, 10 => 0x1e6fe003ae3fdec00548771b80097247df000002af7e0027d19ddc00591757e800da1a1af0011688fee000003fcfc000004abf800000b53f914ee0d16600000193fc006ab519d8009772e5f
  | 6, 11 => 0x17eacdbe00000777fc00000285f8000014abf000002b0fe0000030dfed0acc472aaf3598260d000001c85e002d39e8f800000621f800001c57f000e41b05e001dc19bdc00000f1ff800eaef43b
  | 6, 12 => 0x1619666e002780f0dfc64e47713800b913c37001cc08fbe000006b8fd662b31d0eb94598acdd000000eafe002b09a2dc00745c1b780000150bf0000023e7e002fe4b97c00000a6ff8000013aff
  | 6, 13 => 0x1551666e0011f03c74000004a7f800000103f0016bed3de000002f1bc00000c4bf800b0eee370000036c7e00000751fc0000095df800ee247df0000038f7e002c64e4bc00000e4ff800001453f
  | 6, 14 => 0x144be000003e5fc000003f7f800001e23f001e330f5e0020b089ec004bd972f8005baa53d001cf1467a000002aefed3acc52ae800000843f0000033cfe001cc390bc0047e512f800762702f
  | 6, 15 => 0xba559fa00304acc7c000001abf8009e1393700000085f600355c16ec0078c9f578000011e3f000003547e00000657fc006a78ff7800001a47f00000342fe003c659b7c004c5598f800bfef43b
  | 7, 0 => 0x1b1a5cbe0027d4e4dc00000273f800e8b16b7000000667e001662a67400000ebbfacc52a6897000c0883fa00322b27bc005bb598f800e694277001685663e002c84e47c00000cadf800f18a33d
  | 7, 1 => 0x1dfe000003b0fc00000337f800000d5ff000002a47e002922cc7c000005a5f800ceeb31fb435f1662e003a2cb97c00000d83f8000010c3f0000039efe0000070efc002da567eda15986897
  | 7, 2 => 0x23dfe00000360fc0047e1d0f80000134bf000002cbee0000047efc0058c5987800f19741f00169e0c77a096626d3c000000cff8006ce9c5f0011fa37de001661e17c0059b1307800cf5315f
  | 7, 3 => 0x1804d9fc00000177fc006829fb7800518262d000b315fbe0000006efc007282e6f8000011bef001aaf32de002be548dc000000f1ff8ce68700f000b30cc3e0033d2957c00000b73f80000180ff
  | 7, 4 => 0x33e7e00000276ec006a776978000017cff000ec4d16e003c64e4bc00000aa3b8000007dff00000309fe00355b14ec000002dbf8007defb3b001919915c003a2f307c00000b69f800000ec7f
  | 7, 5 => 0x11e4de7600355da1dfc62dd38168000000d3f0000004afe0000035cfc00000e64f800ee3d15f00000317fe00000019fc005a147cbf8c9c868a7000001a77e00000091fc000003c9f8000004dff
  | 7, 6 => 0x171d38f60027d2cc5c000000cbf800d8d3f370013c1662e00334be8ef7568259878000017d3f0000010ffe000002edfc002b3367f00000161ff00169dcc7a0000002cfc00000297f8005981cdf
  | 7, 7 => 0xc2fe002b0cc5bfc647938158000014dbf0012e5f7be00000035fc00775807d800cd34777b42b30a62e000001edf800000731f8006f63a37001169f7ee000005c0fc001512877800d69aadf
  | 7, 8 => 0x517e002724aabc00000e11f8000008cff0015854ade001661517c000001ddf8007fa765b000000b17f69ecdbb85f55cfa9159800001cdbff19dd7091e003412ddbc000009dff8000014bff
  | 7, 9 => 0x37fe00000593fc002cc05ef8000018dbf001e33065e00000069fc002cc106f800e60fbdf001c1c71ae001662697c00771030f800d89a9ef0015508fee00242bfdec0000089df8000005aff
  | 7, 10 => 0x1dc5f7be000004adfc000003b5f800e6966df000bcd663e0017eacc5c00784c297800001233f001315627a000001b6fc0078c5bbe800a4823a70019c536de002d091bdc00000169fcb4598acdd
  | 7, 11 => 0xd04b30e59e00000689fc00000b8df800cd391af000002f8de002d08b1dc0000049be800e68a33d0000023afe00000552fc0059755fb800bff7e1f000003cbfe000d98e8dbc66ab9155800bc55f2f
  | 7, 12 => 0x1777e003a09c0bc000008e3f80070eb31f001aadb5760016e898b400000623fb2c598260e000000117e003c6479ec0048a3adf000b18f43b001e333d1e000002affc00000b57f800001533f
  | 7, 13 => 0x37e7e002ff9bbf800000ad5f800c03632f000000b7fe001b4271f800784598f8000007a3f000001cf7e0000065ffc000009e3f800ac2134f001cd1b57c002d3afff40000078bf80000011bf
  | 7, 14 => 0x1e3200f6001d039f7c00686b36f8008f2262b000002387e000005b7fc006ab7fbd80000070df0013f5c85e000006fefc00000903f800000bfff000001227e001cf8987fbada77fb9800518a25f
  | 7, 15 => 0x1b525cbe0034328cf6aa9a223fb000b4f66df001aed467ab302683c740020c23ff000bb8d83b001b522d6e000001bafc0028e3817800001882f00000271fe003c60e37e4547e2fcd2cc1d02607
  | 8, 0 => 0xf88e05e0022d3b8dc004dd598f800001a53f00000314fe0039a3fbec0023e472e8000007b3e00000397fe00000533dc005a7519e800001437f000001657e00000175fc0058c5677800966b31f
  | 8, 1 => 0x5cff61ddc271cc00389598e800000a33f000764eb7c00300cfadc00000675f800972ee1f001228d9fc003986d47c007945bbe800d5746f70011bd465e000004e5fc00000e83f800c033c37
  | 8, 2 => 0x13c159ee003983b87c005a11d1b800001a2bf000acc427a0022d239d400771da8facc566461d0010c0bf76002c632cbaee2cc566e800f18f43b0000003b7e00000611fc0039f658f800598345f
  | 8, 3 => 0xa38d16e0000060bfc006d0d577800728702e001cd16efba09660983c007122c8fda1598a4570013e959ee001b017eec0039f6c0d800e54cb1e000001477e0023319bec004b9472e800b0cfbf7
  | 8, 4 => 0x23376000001e3fc003d01315da1598135700166de876003980307c000004c1f800ee2ee1f0000035a7e003ae59b7c0076f972f800598b11f00000075ffa09d02cc3c00000b85ff8ce69824f
  | 8, 5 => 0x13f637de0038b8987c004f0659b000001e4ff0017c23f3e00000338fc00000735f800eb8a33d000001f17e0016626d7e30bb8345b000001103f001cc11cba000001677c00000a39f800b183a27
  | 8, 6 => 0x1dc51cba0000070cfc00754770f80000009bf000eacd9fc00000406fc004fa659b000e691e7b001e5200f6000004fdfc00000083f80079eb33b001ca8742e001b0271ec0000056df8005ba702f
  | 8, 7 => 0x11be2d5e00361cb93c002091d0f800b4eb5fd00000104fe00000370fc0039f598f800000fdbf001468222e000ec9b3f800598771bacc5665f9d000002057e00000325fc002ad23fe800f19a9ef
  | 8, 8 => 0x5ffe002ee47e7c0000002bf800dd4b31f001cd200f600000102fc00000c9978008b468b7001a196efa00000416fc000008b5f8000019b3fd04cb1661e000bf12cf8006015bae8005980e1f
  | 8, 9 => 0xc7fe000007017c00000ad9f800001753f0012e4d13e0014624df4000006f1ff75b42b31700000090fe002d3addf40057c8b5b800000b5ff0000030e7e0039c7177c0058cb137800cd33db7
  | 8, 10 => 0xb4ef41dc6600000567fc00717442f8008d66cfe0000016efe003bad48dc00000b1fe800001ab3f001955663e0000023ffc00717658f8003662c3e001e327ade003aada7dc0057c972facc5669c5d
  | 8, 11 => 0x12e64abe00000757fc0058c91578000003fff0010302076002d3c79ec00000873f800000c53f001cc2be3e00000205fc00730344f8000016e3f001a1a3cf60039dacc7c000004a1f8004e24d3d
  | 8, 12 => 0x3597e00000645bc000008fff800bb8def7001dc6be3e00358c5adc007347a1d8008c268be000000e15e001660937c003fd1d1dc8a8fca31d00177285ee003b89a27c001b3299d00000125bf
  | 8, 13 => 0x700d9fc001661cb7c0045a299b800eeb61f70000027e7e00000278fc000004c3f800000077f001645663e0023f17e7c005699f5b800000f03f00000369fe003232cc7c00000941f800000a83f
  | 8, 14 => 0x1662be6e0038bacc7c0000023df8009e122b7001554d9fc00000348fc004b9298f80000083ff00166de83e000000c0fd960e81313000eb8b77d0000037cbe003c62dff400000b31f800000f4ff
  | 8, 15 => 0x5985304c1600000169fc00771c24f8000019dbf00114d467a001e7acc7c000000a1f8000003f7f0011f938bea54d111fdb4167a59878008b515f70013ea456e001eb360ec00000d17f800000a6bf
  | 9, 0 => 0x1dd7413e000005fffebe48a345b000e69a9ef001d72007600000342fc005bd73ef800eb91e7b001e33415e000003edfc0058c7577800e60531f001968e05e000000ddfc00000527f800000c6ff
  | 9, 1 => 0x30afe002d3bd0ec000000aff800ee2531f000003897e003c669f7c000006e4f80087cb31f001630ecde001bd97edc0039f6f6b800001c29f001a19e876001cf91f7c00000769f8000005aaf
  | 9, 2 => 0x19e8363e002b29c0bc00000507fbd6598acdd000002d17e00000272fc0070998af8005185fbb00000352fe00000170ffbabfd598d80000154ff0000001b7e00257cac7c004005bbe80072c701f
  | 9, 3 => 0x1b57e001b42cc78006f3d4f7800001653f000ded38ee00000112fc000005e0f800eb838df001aae4176000005defed0d8b598b8000005f3f000d8538ee00000744fc0000061df800f3b00fb
  | 9, 4 => 0x2707e002781d9dc00000f0bf80000161bf000003487e00387acc7c001f6071f0009f4eaf7000d81ad76002c60b0bc000006f9f800ce2b32f000000557e00000363fc004f0757b800df21a5f
  | 9, 5 => 0x1631dc6e000003defc00000d89f800001c5bf000000327e0000018efc006a7d0d78005989f9f0000004e7e0027d1d9dc000001a5fe69b42b317000001097e0038ba297fc6775b4eb80000196bf
  | 9, 6 => 0xdedbaee00000085fc003fd345b800598261ff18fbddc36002c614cac001c00fff000001553f000003407e00282bb8dc000004c7f800000ff7f001a9ed3de00293907dc000009e7f800614531f
  | 9, 7 => 0x2b2ffdd6d3d9b5c0075c8a7d80059841df000001f476001911c0bc000001c5f800740b31f000003117e003ae3d0ec004e46c1d8000015a3f000002ec7e0000028ffc00000bbbfe8259847cf
  | 9, 8 => 0x1630e05e00000556fc00686c7978000014777001dd27d2e000000e1fc00565345b800d5766df001d15cfbe000005c4fc006829e97800c435f2f0000022afe001c299bf4002cc3ecf800e54531b
  | 9, 9 => 0x1e8f60000069bbf53bef5987800bb968770019e84c3e0023f3d67c00000529f800000e17d001aad467a000002bcfc0071723ef8007c49c7b000b315ffa0038a2397c004df6c1d800bff7c6f
  | 9, 10 => 0x3227e0027d14ccc0047966dd8000003f3f00000078be0000077ffc0000085bf800000eabf00000302fe00355e32bc004f029998009f722b7001bad663e001c137cbc002cc3d4f800598121f
  | 9, 11 => 0x9148e4bf70000006e3fc00000525f8006580f1e001cd3415e0022d28cd4006281bd3800e3eb31f000b300bbe001962cc7c00000355f800efe68b70000011dfe0038fb277800000101fce4598acdd
  | 9, 12 => 0x3697faad662c474004f0381b800000c8bf001e31c85e0026ccb97c00000105f800000e8bf000002e5fe002d3bffec002cc442f800001ca3f001d7353de0000057aff414bd598780000013bf
  | 9, 13 => 0x12e426be000001bcfc002cc4617800b42f3f300000133fe0018a17eec00000339f8006c0b31b0019d94ade0037f8937c004fa381b8007a4b31f00116826ee00375e7a7c00000a7ff8007709b7b
  | 9, 14 => 0x2effd17412cc3c005a12fdb800b4cb77d001e33145e001f7b9f7c000e8078b800001417f000002427e000004a5fc0067a658f8007acdef7000002c67e0034c390bc005f8b4ef80000073bf
  | 9, 15 => 0x36cfe000005e7fc00000bdff800724b31f00000066fe0039804d7c004c5367f000b6d69df0015844c5e002be505dc00000de5f8005988ab7001d55663e0027304dbe4ebb84e3c800af8833e
  | 10, 0 => 0x389fe0000010dfc00000855f800d0da0af000bcd667a0027617edc0046f21b7800000187f001a9e005e0014a9b3f8000005bff800f18702f001a09f35e000001defc00000bf7f8008f2acef
  | 10, 1 => 0xdf14ade003bac5adc007309c87800000bfbf001a0ad3de002d0a71dc00717316f800000b4df0012290d7ccb0a6098a800000057f800b4e6efe001d178bbe000005fafc0077109af800e7b391f
  | 10, 2 => 0x137e3f3fdf2be5613c0078cb837800ae0b31f000003887e0000073cfc006ab5bbe8006ecacf7001aaf065e002c61b3b800000dc8f800001a4bf001dd65cbe00000746fe451a22fdd0009c91f9f
  | 10, 3 => 0x1e3237de0019b3357c00000831f800eb8b7fd000003037e002e6acc7c0053c453a80000036f7001dd7983e001662c67c00000e28f800ac2cb2f000fbc49be0033d2cc7ca60e81311800bb8ff7b
  | 10, 4 => 0x169dba7a0000040efc000007ebf800eebdc5f8f3158e066000d984d780000041df80084a593b00000105fe003b94f0df415a15983800001e33f0012a8e05e002872ddf7413ef5987800518a27d
  | 10, 5 => 0xda8bf7600000698fc006018f1d8009c8def700000354fe0017f8d2d40050b9c9b8005d2b31f0013f4226e00000602fc0077580bd800d57003b0016b1b076000007267c006ab8f3d80000100fb
  | 10, 6 => 0x4c5e002cd8e87c00000b37f800e68e42f00171e4576001662297c006512fd7800da8e7df000001ba7e0017e0e85c0075cd057800e2efbdf00000316fe000005cefc002da598f800000ac7f
  | 10, 7 => 0xa30747a0023c9d1ec003fd2fdd800f187b7e00000331fe003642cc7c002cc486f8004ec262b001e50e05e00396acc7c00775b31b80000128bf0016e9cfbf228bf14ce8004df6f7b8000018c7f
  | 10, 8 => 0x12ed663e001c4b83bc007308f2d8009aae42f000002557f69d661b378000006bff800ac2b32f000ee1cfbe0035fcc57c004af598f800be0abbdd5722a3f360022811f7c00000ba5f800c02d83b
  | 10, 9 => 0xb3076be002d0bd6dc003273b2f800b7ab31f000ff538f6002c6295bc00000a21b800000f1bf000002e9fe000001ccfc000001f7f8000003d7f001631e55e000005d0fc00000d79f800b19316f
  | 10, 10 => 0x617e0016e80ff4006717df78000016f3f000001f777dd6d3bd0cc0079a5bbef30cd2700f0000027b6e001bdacc5c000006bdf800598b13d0015c2b0de001cfa39740030729958006c0acfb
  | 10, 11 => 0x2417e0000036ffc005a77fb98000008e3d001a9f4fde00355c53ec00000845f800bad69f7c02b3159ba000004f4fc005dc55de80000093bf000000ee7e00355bd0ec0064f598f800d0ce42f
  | 10, 12 => 0x13c262ee00000706fc0000016bf800d373f6f00000096fe0000077cfc005a7771b8000013dff0011a8b9f6000003d9ff6a6825987800770db7d000002497e00000683fc00000f29f800b4ee42f
  | 10, 13 => 0x2ff7e00334cb97c004f052bb80000132ffb42b311cae003cd400ec004fa98bb8005a89c7d000000ff7e000000f2fc00000849f800cd316b70019e88fbe00000227fc00360659d000f086cfe
  | 10, 14 => 0x1b51707a002c604d3c00383345780097ab31f000000637e000003e4fc00000e69f800e2fb51f000000157e000004d8ff413b85987800e691bef001a7334de0027d295dc00745c297c8a8b4b317
  | 10, 15 => 0x927e0000044ffc00571598f800616b31fe8b69d663a000003dffc006659c97800001e1ff0005301e360024e2cc7c006abd4f7800000c33f001aad59de001b00e8cc00730cd2f800000baff
  | 11, 0 => 0x1dc734be0037facc7c002dd1d1e800000df7f0015f1cfbfa9df7bb8ac00000ce9f8000005f7f000000aafe001f79ea7c004f057fbe825988e4d658b3159b80038bbb87c0039f344f8003c268be
  | 11, 1 => 0xb30c5be002ae2cc7c00000ea5f800001bcff000000bffe0016603c740078c3d9f000eb8e42f000002867e000003c4fc0078cc137800d8cb31f0000000b7e0000031efc0000060ff800001357f
  | 11, 2 => 0x19a7e0035dc6fbc000002e7f800e2e8e5d0013c026ae00278073dc0056123f7800566746f00000153fe003c6677bc00000677f800b7b586f001686726e00300c7e7c0000096df800e3efbdf
  | 11, 3 => 0x3b87e0027d04d5d662b31d0a800d0d1bef000002237e000006bbfc002cc54cf800000243f0000016c7a000003e6fc006abc797800000f27f000003b4fe000000a8fc00000377f800000b87d
  | 11, 4 => 0xac76001febd6ec006c6cf4f800b4f1bef000002e57e00000792fdd5b906c15800972659f000003437e0023c8e8ec003c9345bda7b18b30f001bacebfda5b412cc3c0073d566f800000373f
  | 11, 5 => 0x313de00000723fc002cc3acf8004d4702f000001dd7e0016211ff400753c1b78008fcacdf000db4d17a00000519fc00000f13f800e8b9e9f914a30bf70000001a1fc00000b1cf80000169ff
  | 11, 6 => 0xb31003e00000299ff412cc344780000038ff000002297600300b7bdc002e9078e800000a2ff000e7ca63e00000104fc00000631f8007de50ef0000030c7f228bf04de8007557def8000007f3f
  | 11, 7 => 0x1fdfe00000697fc000001abb8005988bdd000001047e00179884f4007282fcf800f193ea70011f9963c003bad05df4157c598780000048bf000cd98b76000000f9fc000004fff800914d83b
  | 11, 8 => 0x1000e05e00000729fc00000dcbf800e2e689f000ded59efa09662b374005dc845d800d36ed2f000b30423e001a5b487c005292999800001767f001aad6ffa002d3c95dc00784b197800b42b317
  | 11, 9 => 0x3ae7e00000540fc000004d5f800ae0fbdf0000031bfe003a6b7bdfc66865987800000da7f001d7237de003ca609bc003a173efb2c130134e00000329fe000d99adf800717af8f80098ae27d
  | 11, 10 => 0x712a54d16b229662b37400000b8bd800001583f000f4074760033d3ef7c00000129f800001513f000000213e0023c1d9ec0068247c7800e8b586f0011f8742e001c4a95f400000776f80000091ff
  | 11, 11 => 0xeadb0763a04c04d1c005f0519e80000193ef000ded966c00000576fc0056154d78005986cdf000001827e000006f4fc00000cd1f8000005b770000031efe0023c90bec006abd0578000012f3f
  | 11, 12 => 0x79ce07c00000335fc00000633f8006c0767b000003b0fe0000054fbc000009a1f800000ce7e0017c6d3dfa096614c3c00000323ff8cd0d9e8f001391fef60020d0ccec006e2598f800aec68b7
  | 11, 13 => 0x72fe00218221e4004822fdd8000005eff001772cdbe00000400fc000008f3f800000937f00113c8c7600222acc7c00000a45f8008f31bef0010f98a7400000425fc00000d1df800770571f
  | 11, 14 => 0x17a6be3e002b0befbc007557fad80000136bf0000014f7e000000eeddd5acc566e800d0446ef00000297ee002ee28cf40000058ff800d4e3a2f00000171fe0038b94c7c00000835d8008fcee1b
  | 11, 15 => 0x2f15e0000062afc003906c1d80000088ff000000457f22a3f46f3c0079a5bfe8000004a7f00000280fe0000071bfc00000803fda1598abd7598accecba003105a7bc006c5d0578008449c7b
  | 12, 0 => 0x1228e8f4002ced9b7c000002c1f800000aaff000b30473e001feacc6c0000034ff8008f0703b00199700de002eb2cc7c00000975fda77709c7300122a3f3e0034e2cc7c0000050bf800000e1bf
  | 12, 1 => 0x1806d0ef2f5662716c00000cb1f8009f4b137001a45d5be003b8dc77c006d4cf4fbb8598689700166cbf3e003aaa397400000db7f800001747f0013908c5eeadc837b9c00000923f800da1392f
  | 12, 2 => 0xe25663e0016623974000007a1f80000007ff000d80e07600371561bf55ab34e3580000060ff001630d6de00000384fc00000d93f8005981fdf000002ba7e00000336fc0028c2fde800f18fddf
  | 12, 3 => 0x2fc7e002d0ab3dc0036a2fdf48a8b4ee33598acca632003b7acc7c00000791f800914def700166d38be001cf84d7c0067a770f800001b5ff0000005b5e00000453fc0000007df800001787f
  | 12, 4 => 0x36d7e002c428cf400000019f8004fc47fd000001dcfe0025ca397c00000733facc5668f9d000000127e00146271f40000067ff8008fceadf001aadc85e001c8164bc00000eedf8008b48e77
  | 12, 5 => 0x1157e00000572fd662b3380e800001c91f001d70f67c000d9898f800000333f8000016dbf000001807e001e4a71ec00696598f800001afbf0019e91cba00138973ec0064664578008fc765f
  | 12, 6 => 0xb31553e001e032ce800000e99f800001153f001646c65e00000527fc0046f8a97800b42cb36001b52b0de001780983c0050e771b800e608e5f00000242fe000005dbfc006ab8d5d800bb8b77d
  | 12, 7 => 0xeadbdee0000069ffc000004eff80000018bf001c3ca3be000005a6ff412cc52278008f2a23b001dc51cbe003bab9f7c0037b6c1d800d043a2f000001c67e000002e6fc00000233f800b2eb31f
  | 12, 8 => 0xd04b30269e0000060dbc0037b23fb000e1c531b0000003afe0034c3e8ec0066958be8008f2463b0017723cf6003759b3f80048a7c5d8000007b7f001585dc5e00000114fc000003d3f800ee2ff1f
  | 12, 9 => 0xead2c7c0016605f7c0032c367f000ed11f9f0000024d7e00000135fc00000335f8000003bff001314e97d6867eacc5ebe2cc344b800001a8bf001c06d3be003961a27c0037b3b3b800a1c702f
  | 12, 10 => 0x1c5c26be0016618c7c006017fbd800000ef3f00000044fe0033d1a27c002dd2fde800000f83f00000051fe00000684fc00561473680000067bf000001017e0023f14c6c00000e3bf800f19956f
  | 12, 11 => 0x190fe000004cefc0036023fc8008ac7037001aae37de00000256fc00000826f8000000a7f0000011f3e00000222fc00000b1ff800d05684f001255663e0033d57c7c003644e378000013abf
  | 12, 12 => 0x2a1fe0000025afc0059b7acf800eea24df000001fffe0000075afc0067659978008fc701f00000355fe002a431cd800000e8ff800000593f00000249fe003092cc7ca609809a580000162bf
  | 12, 13 => 0x20a5e0020017eec0078cb237800001e6ffeeba09661e0023c97eec006542fd78007faacfb0011fa2d6e0016ea71f40000020bf80000097ff000002eafe003b89c03c0078cc8d7800720def7
  | 12, 14 => 0x1c77e003415a1dc00000907f800a1c68b7000deca66600186b0a7c000008b5b800598531f000002447e001eb28cf5f7bb834598008df16a7000002877e001048e85c006ccb4fb800df3a19f
  | 12, 15 => 0x14e7e0000051afc004794e3d8004344b3a001dd78bbe003ac2cc7f55cfa598b800bb8f43b000b30d9fc0026e39f7c000003a3f800e6066df001a71d8de000004b97fc66867de7800adb1e7b
  | 13, 0 => 0x11fa37be0016a2b3f400000df5f800000ecbf000003983e003b899b7c005302799800e605ddf001584d15e001bd9c0dc0018b23ff00000139af0016304c5e003baae0f4005a1915b8007facb3a
  | 13, 1 => 0x362fe00262c30ec00000cfbf800000e2bf00169c226e00000305fc006b4914fd7cac268a700000390fe001d0acc7f412dd5986800da1806f0000008dfe002be561bc0067a298fc8a8fc5f9b
  | 13, 2 => 0x1217e0039497e7c00461345b0009af1e7b000e40745e001ca390bc003fd1d19800ee26897000d21963c000000b1fc000003d9ff8cee3390f00000202f7e3355acc3c00771762f800001dc5f
  | 13, 3 => 0xb30a3be003aa3b17c00000ea8f800cd2e7df0003c878be001b0295ec002cc582f800d4f772f0013c04c6e0000054efc001d623ff00072cb31f001baec65e0030f0483c00000011f80098ad83b
  | 13, 4 => 0xb688ffa0039f2cc7e3cbd63815800b37391f000003cd7e00000435fc001a409ab8000002b3f001631965eee1662716c00000e6ff8008a65fbb0013e84c6e000004fcdc003d02fdd800e60e61f
  | 13, 5 => 0x1584a65e001ca1c0bc005a13b3b800000d67f001420d16e0027228cf40075c819d800cb66cfe000002587e00000508fc00000c67f800b42eaf7001e3201f6000000327c0000001ff8000016c3f
  | 13, 6 => 0x1cabe0026fa8cf4001ea345f2cc566a55d00000385fe0000069afc003d65bbe800d0cfa3b00000144fe0000001bfc000008bdf800001b7bf98ab3159ba001e8271ec00000baff800000c29f
  | 13, 7 => 0x16f4d9fc000006aefc0036009ad80000053bb0019e8e4be0027d32cdc006a72fd7800598a9bd0000022ffe00000316fc0000010df80000078bf0013c1966e0036a1d7f9b52712fdd5a1598acdd
  | 13, 8 => 0x11bc745e00213a39d4003a95bbe800000adff000730bf7c002c62ccbc00000639fe82cd2b30f001aacf67c002453fdec005a77a3d8008f2f5bb0014ccb26e000d991ff800613af97800598869f
  | 13, 9 => 0x1684a666003329c0bc0072a598f800000327f000e61cabe0000023af40000070bf800d4e9c6f0000031f7e000000e8fc0000083bf800000e53f0017e2ee3e001c137bdc00000301f80063868b7
  | 13, 10 => 0xd572294672000003adfc0073d52af80000080fe000b3026be0034c4f6dc00000e65f800000f63f001c5f34be002d0a3edc00000de1f80000186bf001d1574fa001662917c002cc518e80000161b7
  | 13, 11 => 0x11f94abe000000e2dc005dc377f00000188ff00000310de002c82cc7c004f0599b800b427037000001347e003bae14bc006a24e3d80098b1f9f000002aa6e0000066ffe7247938158008b4a337
  | 13, 12 => 0x1ca5eb3e0000046afc003fd757d800000cbbf001832725e000002bafc000008abb800001b7ff00137e6c3e0000010efc006ab7cfd800d05772f00000236fe00000782fc000001edf8009f4b337
  | 13, 13 => 0x332fe002110d8ec000001fdf8000015aff001301fef60016606a3c0000031bf80000054ff000ff4ecf600000427fc00000371f80000176bf00000268de0033d04d7c00271113d8009c8b77d
  | 13, 14 => 0x11862dde0020b4137c004c56f7b800dc9a19f0000018bfe003baacc7ddc1a223fb000d049b4f00183d663e001b426df800745367f000ea6e7df001aad38f6001eb3d0ec000001a1f800000b55f
  | 13, 15 => 0x1229577a000005eefc004fd972f800b426cb7b4f630d9dc001d5ad4f40037b52bb800e2e0f1f001b92d3be0000068ffc00000217f8009146ebe0013f62d6fdd5661a25c004e48f3d800418333e
  | 14, 0 => 0x1e333d5e002d3d30dc00000f1df8004e2747b000b309a3e003662cc7c00000ac5f8000008d3f001e3170fa003b3c79ec0020c412f800d045faf001dc5473e000004a6fc00547659b000f347b3e
  | 14, 1 => 0x1a9deb5e0038bd007c002dd598e800e24eadf000002997e00000156fc00000d5bf800b1847ef001cc27ebe000f21c0f8005bdb197800eeb9e9f00000289fe00000226f400000737f8004b062fc
  | 14, 2 => 0x1d77e001cfb5d7f8ba391306800ee33f5f001a0938de002cc28edc002cc4faf800a788a77000003387e003983f67c0057c5b7ece4770ace70000006d7e00000795fc0056109b78000003e3f
  | 14, 3 => 0xff4e07600300a8cf400000c2178000018e7f00000234fe001b42cc7c0000005bf800eb0fbdf000fbcd9fc000001c3fc00295367b000000867f000001147e0000047afc00601b36f8000009dbf
  | 14, 4 => 0x1817a002d7babbc002cc3cef8009c8f43b00166d59be0027d11fdfc65a1598b800e2e8bdf00113d59f6000003ebfc004f023fb800598111f000001487e0023cacc6c0037b09abc8a8de5faa
  | 14, 5 => 0x1a18245fe3355bef3c000002c7f800000393f001dd68d6e00159a8cf4002cc22ef800eeb586f000f5844f79a5661c03c004fa567780000074ff000000e27e003be5613c00000b5df8000012d3f
  | 14, 6 => 0x2547e002cdb2c78002cc546f800d0cfbbbb42b304c0f686cdacc5c006869edb800001947f0000016cbe002f4479ec00000b09f800ef1c5df001b1b5fbe002ee390bc00389599ed7c34447f6
  | 14, 7 => 0x365fe001cfa397c00000203f800001df7f000cb1467800000063fc0039f6c1d800b16b31f000b304ebe000002c5f4005a77ddd800e8b632f0000006cfe001f79477c00000042f800000c83f
  | 14, 8 => 0x1229a974002cd8e85c005ff972f800000737f001e75707a00000167fc00000383facc5669b5d000000e57e00000058fe722b3345380000053ff001b40e05e00000722fc006a79c978000016a3f
  | 14, 9 => 0x168662ee002f846fbc00000179f800b182daf0008003ffc000005f7fec32cc4dabacc4e247dd000002477e000000b7fc007345b1e800e2e961f00000099fe00000238fc003d0598d800e3ec9df
  | 14, 10 => 0x122a1176003a2cfadc00349598f800d04f5af0016854aee0036a1b3f80045a507b800d8d3eb7001d16786e000005c3fc000000dbf8000017c3f001d41c85e001c817ebc0039f72078005183a35
  | 14, 11 => 0x146fe0033d6697e3cab338158008302c3b000002b27e00300addf400509757b8000010ebf001b0e5cde000003d4fc000007f1f8000007c3f0018f2725e00000559fc005bbb43b800a341137
  | 14, 12 => 0x3687e0031ba21bc00775c277800b37625f00177237de001c02cc7c00000e05f800b18fbef000001447e001dc1b3f8002d7567e8007209c6f00000219fe0023517eeed3c8a7719800001b9bf
  | 14, 13 => 0xd04b311c9e002a8918dc000009b7f800d4eb30f0000021b7e000001b9fc00000231f80000157ffbfd685662e000005dcfc0065d598fc8a518a25d00000380fe003c66c6bc003fa598f800001243f
  | 14, 14 => 0x1a09d01faae452b3ac0000096bf8007126cfe000c9d663e0011c9b3f000000d87f800770a339000001a0fe0016ea3af4004a9598fcbd914b31be69685662e00300c79eed0bcf598d8005baacfd
  | 14, 15 => 0x166e453e002783efdc00717472f800001bb7f000002d1fe00000423fc003906eb7800b4213570019c5663e0016612c7c00000b53f800e0eb31f000e248ffa0016603c7c00000281d800000b45f
  | 15, 0 => 0x1e7f600000383bc0047f757f0000016bff9151bd465a0000053efc0032c5bbe0009f4fbf7cd27004c5c0023cab3ec0000057bf800000b63f001630d9de003b8ce07c00672598f800000b87f
  | 15, 1 => 0x1229e4f6b311f2303c000001c1f8009145cfb0000014b7e0023797ebc000003dff80073ed81f001e3f8bbe0000059dfc000007e5f80000103ff0019a6b0de0000068dfc0048a519e800000bbff
  | 15, 2 => 0x1dc6b2bfa1ad0acc5c00000025f800d05392f5988e44c1a00000466fc004b91f8f80000092ff000003b17e001660de7c000008b7f800000f9ff0000037cfe00000750fc000002fdf800000e7df
  | 15, 3 => 0x1a9c305e002b69a2dc006820d578000002b7f5988f9152f69ed0acc5c00000a19b800c4e38ef001d29b07600262bfdec000000e5f8000015b7f000b74746a000001d8fd962cc1d0b0008f2cb3a
  | 15, 4 => 0x1275e876001660a47c006017a1d80000034ff000003977e00000271fc0000072ff800001637f0006ccd17c003ae2d8f4006e29e1b800001043f0011bd38de002982cc7c003fd52bd8003ec6937
  | 15, 5 => 0x1b97e003a9acc7c00000117f8008f23a33000002d07fe33bae863c000007eff80073edef7000002563e002f8ddcbc00000e15f800da9632f000002c47e002cdbab7c0057c367f0005988bdf
  | 15, 6 => 0xf4159f6001461d9f400730378f8000004eff000001a8be0000022dfc00000315fc8a740b31e001cd3413e001662657c000001cdf8007ace42f000ead467a0000036df400000acdf800b36765f
  | 15, 7 => 0x3827e0026c48a7c000005e1f800001a57f0000033c7e00000375fc000005d5f8009bf32b70000026bfe0016a295f4002cc2f4f800af8ffbb001631dc5e001f7add7400360131d800000eeb7
  | 15, 8 => 0xeb9685662e00353e01bc0039071b7800eeab6fd001740ecbe002cd8b07c006d49e1b800d04b77d00131586fa001fe94eec000006a5f800e2f0c1f000b31183e003412cc3c00368599f0009689c7b
  | 15, 9 => 0x6cca67c000007177e723b83813800001983f000001197e0034e4fadc0079d598f8007a0cb3a0000008efe00000201fc00000a71ff8ce60700f0016311cda0036a4fadc003fd09ad800000a7ff
  | 15, 10 => 0x13e9dc6e000004f2fc00430443d800c5722af00000246fe001662587c005c7598f800000b83d001a0b3d1e00000027fc006c398b7acc566261d0013c1dc6e00186934e40072a472e800914b77d
  | 15, 11 => 0x3d07e002098983c003fb757d80047c260f001da1467a003c645adc000000d8f800b63586f000d81967600353ab3bc0000037bf800000783f000e41ad5e000002befdd02cc566e800b36531b
  | 15, 12 => 0x13e91cea002cd9c07fba9a223fb000001937f000002c97e0026c3ab7c0044f381d800001b57f00122a3cf600278239d40078cd397800ee93eb79151e637d6003c64b97c003d01d198005185339
  | 15, 13 => 0x2067e0022d0989c000007adf80000035bf000a30e07a0027208edc004e47217800f19cc1f001a9d965c00000237fc0046f7ad78000007bbf001585e1de00000262fc00000be5f8009e0702f
  | 15, 14 => 0x338de0000019dfc00650598f800756b77d001aac245e003191c0bc0000059ff800b1868af000003507e000002bbfc00000a2ffb2c598acdd0012e44c1e000000f1fc00000947f800000de7f
  | 15, 15 => 0x2dfe003980983c006a71d1380067ab31fd04b31579e00000110fc00000999f800b429b77001251663e0016e9d9f400000afff800000d2ff000f40ac760026fb90bc0058caf97800f19dc5f
  | 16, 0 => 0x30f7e0000030ffc002cc472f80084aeafb000001d4fe000000f3fc000007e1fc8a770b31b001cd306de0000038dfc0047e130fbb84e247f90012e6553e0000059ffc00000bd2f8006c0b33b
  | 16, 1 => 0x11e4ecf6002781a2dc006543b378000003c3f0000027d7e000001e6fc00000b91f800ee2260f9c8700d14e000004f0fc002d4598f8008fc41df0011e5d5f600000146fc0000021ff800f08ff7b
  | 16, 2 => 0xb30a13e002b0acc7c0030d598f8000014f3f001a0b00de001c82cc3c0057c9f5b800914f43b000001ad7e0027d1a2dd962391316000af93c370000022efe00000377fe4528c2fdc8008dea33d
  | 16, 3 => 0x1cc2725e002c614cbc000003e9f800000b4ff0019d948de001fd3b8ec004fa0bfb800973249f0000015cfe0032ebef7c0053c345b800cf48e5f000f9cbf7600000632fc006eab43b8003ce47fe
  | 16, 4 => 0x3727e003412b3bf55acc566680000190ff00000255fe8e47409894000007d1f8009fae7df00076471be0023f32c7c0000011bf8005ba5339658b30a634001bd898dc00727598f8000008dbf
  | 16, 5 => 0x1956766e0039a4b97c0060c3817800598101f000000ae3e00178acc3c000001f5f800b366cde001cd22d6e0000013afc000009c9f80093b269f0000020cfe000002fdfc004ae598f8009c91bef
  | 16, 6 => 0x1b18e97c00000614bd6614c1d0980000137ff001e10f47c000003a4fc00000971f8008c6f43b000001e8fe00353c8abc00000ecff80000032bf00137e37de0016e9c0f4000000d5f800001c53f
  | 16, 7 => 0xb30663e00000726fc00000283f800e2a8a5f0013e8a66e003b88f27c001b309bf000e69cc1f000e7dbc3e0034132cb8003d0757de82b42b3270013c0a66e001dc13cdc000004617800eff4177
  | 16, 8 => 0x1337e0000022adc00000eaaf800000f1ff0010c1663e003c6612bc0037b659b800001147f8f31bce056001fba71ec005614737800000edbf00000005fe00262c82ec000008a0f8007a0767b
  | 16, 9 => 0x16f5b076002b0d5ebc004798add80000149f7000998d16e00000635bc002cc336f800a90b31f000001b27e003b8f347c006a2915d80000050ef00000050fe0023c9c0ec004e492bb800000897f
  | 16, 10 => 0x11bd661e0000046efc0000074bf800001183f000dedb066002d0bcfdc006821d13800d0d16b7001cb0cdbe001b02cc7c00597598b8008fcb31f000d808ff600000131fc00000673f800d7716b7
  | 16, 11 => 0x12e7e000002cc7c003b1598f800d0d2e5f000b30bbbe0000060cff414fd5987800f0fdc5f000000b47e0021f314ec000005adf800c12f5af598acd21ba00000099fc0071d658f0000005e7f
  | 16, 12 => 0x2afe00000595fc0067c598f800f19685f001b073d3e0000072c7c00000cd7f800001cfff00169e5cbe0000028affc64e459878007a02c3b000003607e00245089ec00752e60f800b4f16b7
  | 16, 13 => 0x1cc2d3be002cdcc57c00587598f800e2f3f5f001a9cecde003986867c007308f3deabb42b317001dd7ac3e003ba9b3fbc66ab9f538000013eff00000315ffaae4546fac006a77577800598791f
  | 16, 14 => 0x1a09f79e001bdaccdc0060172178000017a3f000fbdb47c0025c8f97c00771d0cf800b36a55f00000164fe00000681fc00000ca9facc56647dd0000028b7e003539d0bc004798dfd8000019e9f
  | 16, 15 => 0xc47e000004e8fc00000279f800000513f000001237e003b8da77c00000c81f800eeaffbb00000303fe003415a11c00729380f800cf99e9f001686cdbe001cc2cc7c004c5519e80000059bf
  | 17, 0 => 0xe4159de003ae45adc002e101fe800b37630f001a1a7e6e0000076afc00000b39f8008a446fb000f40e077e33baeab3c00000949f800914747bd04b75661e000004b7fc00000933f80052aa33d
  | 17, 1 => 0x8e41e3a000001affc000009cef800001923f0016844c6e0034148abc007456c1d800000183ff18b75663b9c56626d3ed0acc236b8008fd1b1f000000d47e003ae4b97c0000073bf8005981a5f
  | 17, 2 => 0xb2eb3157afe33008983c0062856778007eef5bb001e5d663e000004a7fc00335380f80000100ff0000001bff2f5662b374000006d9f800d4e532b9c8ee138e60000014dfc00000657f800b42e837
  | 17, 3 => 0x2f67e00000331fc005613453800001603f000b3157be0033d0697c00390659700000096ff000002d67e0000002efc00000ac378007de103bb42b3058ae003ae7307c006099c97800b18136f
  | 17, 4 => 0x374fe0026c4c57c0042c473c800c9e46efe8ab3159ba0027abb8dc005b6756f800c6e8e6d000003057e0026548adc00669401f000ee3d71f0011f88fbe003539c0bc0028c09ae800000bdbf
  | 17, 5 => 0x180637de0000015dfc00000c69f800598911f0013e938f6001c80e89c005a1659b800001337f001806cbee000000b1dc000001b1f800000f6bf000001d9fe00000700fc002cc079e800f2f9e9f
  | 17, 6 => 0x218fe003bad8cbc000005d1f8005986e9f001cc23cbf228bf098a8004fa09bb80082c226bd57228e8f40000049dfc006827577800001807f000f01967600000284fc004f009bb8005feb31f
  | 17, 7 => 0x287ff22a3f45a5c004e48cddb2c2983a320013156efa000003a8fc00781b1978000019d7f001a08ecde000000dffc005c1567780000110ff0018f0e05e8e4a6098a40000018ff8007ded83b
  | 17, 8 => 0x1f77e00000171fc000004c9f80084e8e77001a7cecbe001bd91fdc0046f5677800000c6bf001dd7953e0016ea95f4005bd6f7b80060e532f00165d59ee002399c0bc0000088ff80000163bf
  | 17, 9 => 0x1329d5ee0000074dfc005a77fbb800598a31f00169d01fc0000016efc00000475f800001697f00154559ee003a0acc7c003d0367d000c4e3a2f00000353fe003349b3f800000567fed4598b25d
  | 17, 10 => 0xff44c7600237b2cb8007759f5b800001dcffb42b3159aa0023ca95ec00000eddf80000144bf7deb3159ba0000049c7c007759e1b800001bbbf0013163cf6000007397c000006a1f8005d20f3d
  | 17, 11 => 0x239fe00000546ffc660159878000013d7f0011ce37de00000091bc00000ec7f8000018f3f000b31473e003c259b7c00548639b800e8b1f9f000001967c00000613bed0acc1d0b800b42b337
  | 17, 12 => 0x11bc744e003c660fbc0000013ff80000010bf7deee0ecb6002ee530dc0068247d78005ba135d000001ddfe000001b5fc0048a72178009ea68b7000b31303e00000415fc0073066cf800d04532b
  | 17, 13 => 0x30dfe00000529fc0000087bf800001307f756b308fba0000005afc000000d7f800d04702f0012e4ccbe000003d7fc00734c217800000b8bf000002247e000000e8dc00000313f8007c4b31f
  | 17, 14 => 0xa5514ee00218427dc004c57a1d800860ee3b0000015a7e0020b2cc7c005a15b5b8008b4b31f0000000c3e0023c84d6c006d46c1d800e8adef7000ff40bf6001feb2cec00726230f8008b51537
  | 17, 15 => 0x1dd56eba0012c18bf8000002b1f800001187f000ff5eaf6001e8295ec002d7598f8007a0f2bb000001c5fe003c626d7c0047e7def800914a25f000001c47e0000012bfc0067a9faf800000ddbf
  | 18, 0 => 0x213ee000006a4fc00000ad3f800000c8fff19391f79e003553fdef34cf03813800d3cf43b001184d16e00000589fc003ab7217800690cb1f001068747600000226fc003b86c1d8008fcee3b
  | 18, 1 => 0x115fe002c63d0ac000005f1f800cd3632f000a54697a00000682fc0078c73ef800001daffda8b3159ba000001acfc004221b19800eaaff7b000001997e0000057dfc003903b378005bab31f
  | 18, 2 => 0x122a37de0034c39f7c00000a23f8004183336001ae753de000001d7f800000a43f800001c83f000001e0fe00000525fc00000094f80000114bf001e323cd600000059fc00360473c800628b31f
  | 18, 3 => 0x32f7e0018b1c0ec00529299b800d572e5f0011fd663e001f7b7bdc005a123fb800e5b3f5f770b3159ba00353cc5bc000006c5f00000122bf0000019f7e000001a4fc003fd599d800d5716b7
  | 18, 4 => 0x507e002cc2cc7c00000ebdf8000016fbf000001817e002b0cfdbc00000efdf8007a0135b000000e37e00000748fc0039f1307800c12acef001c551cba00000248fc006a752b7800000dc5f
  | 18, 5 => 0xf18fbd6eba9c4d111ff0006467ad7800001167f000001ee7e001c814cac00000dadf800001717f0019a67d6e000001c7fc000007f3f800d76b17d001cc355be000002dbf400000075f800cd33c37
  | 18, 6 => 0xed1663e000000cffc005ff598f800da9557700000231ffe33412cc3c0017e20fd000eb9842f000002f27e0000053dfc000002bff800b4eab7d001c5d1a3a003b8eab7c00676598f80096922bb
  | 18, 7 => 0x1a9d61de0028d4e6bed3bd0598d800ee3439f0015f1b076000001a6fc003903817800000eaff00000156fe001feadaec006d48fcf800b432f77000000cffe00237babbc00360345d800000b17f
  | 18, 8 => 0x36e7e0032ecf0dc00000981f80000024bf000000ecfe00000724fc00000bd7f800001a4ff000002b9fe0035384d3c000007e7f8000015bff001aae7e6e001f7be2ec0046f3b378000010f3f
  | 18, 9 => 0x17e262be003141c0bc0078c5c1e80000080ff0000008e7e0000041afc004fa56738000013fff0011f9dc3e000001d0fc00000553f8000017d7f0006ccd87c002aabb8dc0078ce2ef800000a6ff
  | 18, 10 => 0xaf8b3159ba002b0aa0bc004e0598f800b0cb31f000003217eb31599a2740000063ff0000005b3f000002bc7e00000798fc0000035df800000bb3f000da9663e00272385f400000ef7f800e8b6877
  | 18, 11 => 0x1c87fe33babfd6c0000097df8000011aff000000183e0038b8983c00000ee8f800da8def7000b30693e000002e4fc0073473ef8008fc8e5d000000587e00353951bc0065a598f8009c83c5f
  | 18, 12 => 0x2b77e001b014cec0000020df800ed11bef001cd2866e002629bbf800554598f800914747e000e41bdde000002d0fc00000679f800001c25f000ff5663e003c23d0ec003fd23fdaf3598261d
  | 18, 13 => 0x1dd783be003415a1bc002b347ce800001a9bf001595663ecb07404d580068252b7800000533b00191a725e003a0bef7c003b86f7b8008de532b472260269a00000768fc0068298b7800000523f
  | 18, 14 => 0x11bce05e00334cfbdc00547659b800000aa3f000003337e00000558fc0078cce578004726cfe000ee14676003c670f7c00000827f8000008fbf000003147e002e09c0bf414f45987800001617f
  | 18, 15 => 0x700ccfc002654c5dc00551381b800d0ce7df000003c37e0000077afc00771381780000112bf000000e07e002d0befdeee5a1598b800712def7000003b6fe001bda39d4000005e3f800598af1f
  | 19, 0 => 0x12e4743fcd3412cc3c00000973f8008fc689f001e31d03e002aa9a2dc0045a1d1b800b4ee7dff19805f79e0000020cfc00734126f800efeb31f000001367eb315994c7400000aabf80000115bf
  | 19, 1 => 0x10af6000005c1fc00000097f800d04134f000764e8fcee16626d6c0000022df800644b31f00000267fe00000308fc0057c8fcf8000003b3f00000203fe001dc1b3d80030d23fe8000002cbf
  | 19, 2 => 0x14c2726fa096eaccb4007457fbd800b18b31f0013c276ee003c622fbc00734e2ef8006da5cfd001915965de3353bef3c0059b130f800e603a1f000b30de3e00000730fc00000f2dfda179eb313
  | 19, 3 => 0xadfe0000050bfed0acc2fcb80037447fe000a304c7a00000361fc00000423f800000e4ff00000237fe0000075ffc00505598f80094ab31f0018c8a156000006e1fc0000050ffc8a8de5fab
  | 19, 4 => 0xd04f99661e002dedafbc0037b345b800be178af001dc4d16e002859a2dc00000893f80051841fd0014cdd5ee0023545adc000006f7f800ee23a1f000003b8fe00000113fc00000365f80000092bf
  | 19, 5 => 0x1e11fff600000458fc0075c73efacc52a47dd00000283fe00375d9b7c00000449f800000db7fd0da09661e00000676bc00565ac37800af8def7001c38a63e0030f048bc00554237bf8c598700f
  | 19, 6 => 0x1229fbf600000025fc001a409bb800c402c2f000fbd6ebe003bae823c00258345f0008fc531f000000706e000001f3ff415a75987da15989c57001d156a7a00000550fc005c79f5b800001d53f
  | 19, 7 => 0x1b52d0ee0038be867c00000271f8000011d3f000003b97e00294934dc00782ee2f800f19a7cf001d72866e00000074fc00000099f8000000cbf000001f67e00000033fc00000d19f800b36cb1f
  | 19, 8 => 0xe414ade00353a6dbc00000027f800e2f69df000000d9fc0000030afc003b8629de86d059e8f001dfeb0de0019628cf40047e8aef800bc5772f001315c85e003c67557dd5b9f6c0d800001023f
  | 19, 9 => 0x1390245e003c62cc7c00000e23f8008feee3b001685dc6e0034967a7c0000072bf800000e0bf0000007bfe003a29e8f800000aeff800f1971ef001b52926e002c6239bc003fd7dfd800000967f
  | 19, 10 => 0xa4fe00000343fc0036009bd800a48ee37000000a576000003feec00000bd5f8006f65337001d544c1e000002e0fc00669a1fb800a4823b7000002cd7e001c11a2dc000006f978009c87aaf
  | 19, 11 => 0x166d663e000003967c0039823fe8009e08e77000003b67e000001a5fc00000be3f8006e8b31f0016851cea0010d12cfbae6825987800b18ee2700169ebb6e00000604fc0000042ff800d30b31f
  | 19, 12 => 0x24bfe0000042bfd662b3522e80000131bf000003277e002f6c7e7c002dd131ec8a8b45fb20013e91cee000000abfc00000649f800001387f0014c09e6e000001817c000005b9f800f199e9f
  | 19, 13 => 0x1aad62fa002552cc7c0000080bfacc566135d0018ac83de00000780fc0075ce2ef800001d67f001a633d3e000006fdfc0039009a780000048ff000000467e003c6650bc002cc519e800caaacef
  | 19, 14 => 0xb30e63e0016e9eaf400000c41f800001353f0000029afe00262c6fbc00000363f800001ae7f65853026b40023c898ec005d0598f800eead83b0019e84c1e0039a71f7c002bf3817800f18b69f
  | 19, 15 => 0xee1b5760038548a7c0000052bf800f19cb5f00000139fe000003cafc0035e598f800eff84ef0011bd4adf391662b334006465677ce4914ee330000035b7e000004c5fed0bd6598b800ba6b31f
  | 20, 0 => 0x208fe003808b07c00000d3df8008fc429f000002597e000000c1fc006d47fbd800844b31f001198e0760027a2cc7c0032c5bbe8000016eff000002d0fe001a5a71f400000219f800001827f
  | 20, 1 => 0x2927e002eb3fdec00000214f8000019dff001686be6e00328bb8bc00000549f8000018b3f0000035fbe5307404d4c0078c2857800f19586f001e51663e002781c09c00482598f800b4268b7
  | 20, 2 => 0x2c65e00000346fc006824db7800a4868b7000002767fdd5662b374000003c3f8000017dbf001d579a3f69ddc2cc5c0067a398f80000095ff0000031ffe000005bffc006ff1267800000b57f
  | 20, 3 => 0x1377e0000034afc00745a13b8009f522bb0017c22d6e00000742fc000002a1f800000afff0011e596760023f28c74005f3b197800bfcb31f001d7387be001febb8ec00000331f8005983c9f
  | 20, 4 => 0x11bc269faad662b33c001b32ebf000001a1ff001df7b8be0023f04d7c0000029df800000e47f000000886e000d10ccf8002cc18cfda7b366cde000000eefe002c74e47c00734598f800001ca9f
  | 20, 5 => 0x166c8fbe00375682bc0000024ff800b7b66df001852d3de0022791fedd5b9f6f6b8007a0263b00000247fe000004e2fc0000009af8000001cff00000086dfdc6722b33c00000587f8007fa8e79
  | 20, 6 => 0xb43391662e002ee4b97c0028c23fe800b42533700000258fe0038998b7c005dc8b5b800cf4f91f0000033ffe0039a67a7c000001e1b8000013eb70000011e7e0016eaccf400000b20f8000013c37
  | 20, 7 => 0x10b117f6001f32cc7c003c9598f800d0cbcfd001e30cdde001661737c00726566f80000085bfb3139159ce000006fbfc00000223f800001823f0017c662de00355addb400000785f8000003d3f
  | 20, 8 => 0x1dd63f3e00000269fc005489c9b800000d57f001a19663e0023caccec0037b09bb800eeb5577001bade876002b08c2bc006c3972f800001b1ff0019da7ede00000151fc00446598f800d76b31f
  | 20, 9 => 0x1df2b0de001c816abc006a71317800f19bfdf000f419676003289a2bc006ab73ef800f12b31f000e7cb23e0000002ffc00000c99f800b4eb31f001675663a003981187c00000107f800e61771f
  | 20, 10 => 0x19a5b076000002c8fc005b372178005e69dbb000ff4d176001f6271ec00771bb8fc8a8b4a33500000065fe003c667cbc006010917800000bcff0013116efbe33bace43c000005fbb80000183bf
  | 20, 11 => 0x19ead3be003b145adc00000597e800efeb6fd000fa1d5f600000541ffc63ef3807800d0472ef000b3071be002292cc6c0045a2fdb8009f43bb70013f4d9fc002be3fdec00000d5ff800d0d9e9f
  | 20, 12 => 0x210fe0000051bfc00745b36f8000013bbf001dd5bdee003c6398bc002dd4e1e800000127f00000010fe00000145fc0000070ff8004da46df0012e4bf3e000002d9fc002cc1f2f800e69586f
  | 20, 13 => 0x12e538be0038b239740030d60f7800e8aa33d001a9d965e002413efec0000093ff8008b6ee2f00116938ee00000077fc007302fcf800001917f000003c27e001e8babec004227dfd80000070bf
  | 20, 14 => 0x146c2fee003b897e7c003d0599d800000ac3f001cc2b6be003ae2cc7ed3bef77198005989a9fcd2b3159bb69ecdd8c3c002d723fe800c24ff7b0000038e7e000005dffc006695bde8008f315b3
  | 20, 15 => 0x1e32d0ae002bb2cc7c000001857800f18fbdf001cc138be0016e91ff400000967f800ac2f26f00000320ffe33baadd740039f7217800de8b31f0018f5663e00353bd2bf55e825987800001bdbf
  | 21, 0 => 0x1dc538be0000074ffc00717d56f80000076ff001d733d3e002d3d61bc000009bbf80000065ff001cd0fb7c003ba9b3d9d5b60598d8000013ef70000037afe00343561bc0064f59878007fa533b
  | 21, 1 => 0x1686cdae000005b3fc00000841f800b36fbdf000001ce7e000002fafc00400598f8008f2b31f0011e48ff600000366fc000003f1f800000347f001ca1dc3e003108bcbc00691cd2f8000005abf
  | 21, 2 => 0x337e002d7d7cbf61cc597278000001f3f0018dd1cde00000539fc006821317800e6984ef00168548ee0000001cff412cc2367800e8afefb000fbd467a002be2aef4006a75997800001d93f
  | 21, 3 => 0xad7e001c29c0f40075ce5af800b4213770000017bfe00334c7e7f983d63807ec5d04b30f000001627e00000330fc003ef793d800000b47f001a09d05e00216239ec0000024bf80000057bf
  | 21, 4 => 0x1fa7e003a2addf6d3bd0367d0008a7141f001645dc6e003ae561bc00000ca5f800b366cdf0000003d7e002ff9b3f80000060f7800caa702f000000dbfe001ba3717c000004dbf800b193f6f
  | 21, 5 => 0x1a09965e0034e3d6bc00000071fe01b42b317e2ecb11cb80000012efc000001217800972f59f000e7c743e0000039ffc0000032bf80093a9c7d00000181fe003a9b60ec00775e82f8008b4f5b7
  | 21, 6 => 0x3757e00334b7bdc004fd9e1b800000ab3f000f41663e001e811fec00000e87f8000001c7f000b300fbfa72723b89c005bd7a1d800001caff001c4d1cba002413b8ec004f07c5b80066cb31f
  | 21, 7 => 0x1ca0d13e000006e7fc0078c7fad800e60f59f0013f67d6e003a2c79ec00775b43b80000165bf001e32eb3e0022d110dc0000035bf800001e67f0013322d6e00000619fc00453598f800000d9df
  | 21, 8 => 0x1cfe000003ddfc00000e77f800da966df001dc5eb3e00000509fc00000959f800b0c9c77f19dd7009e00000655fc00000655ff174723a15000002cf7f685662b35c00000d37f8009f49c73
  | 21, 9 => 0xe61390e01e001f7addf4002d3380f8006c0d77bf19cd3431e0016622a7c000006a3f80000151ffb3b3f5663a0036a28cf4002f31096800d4f2eef00000287ee001661997c00000078ff719c8ee17
  | 21, 10 => 0x2c8fe0000003d7c00598b19780000142bf00000059bfa09660e83c00682599780000191bf0000000f7fa09662b334006a723f7800c4e3a2700166ddc3e003aa3d67ed0b2c598b00000024ff
  | 21, 11 => 0xb308a3e0027b3abdc001c209a7bab6f6b317001a7d663e001fe84dec00000397f8000010b3bf19a196eda00000140fc0023e4607800000b3bf0000003efe00000637bfb8ce43807800770a33d
  | 21, 12 => 0x1d15e876003982d37c0069c9c978000017e7f001c5c743e00000717fc004e4972f800e68b6fd001a89663e00000486fc0039013178009c916b70011e5f7f6002cda3974006547df7800ee2799f
  | 21, 13 => 0x18d4b25e0000036bfc000000d9f800eeab75f001c98e03e0016619e7c004df8b5b8008fe68be0000021dfe000006b0fc005ffb197800001d59f000001e7fe0034167abc00000a07f80047c8a97
  | 21, 14 => 0x263fe0000043efc0034b4fde775b4eb317000b31113e003bfbfeec0048a5b1ef557deee1b001a18ebfc000003acfc00000ddffda7b18f42b000b3044be003984e47c004df972f800000873f
  | 21, 15 => 0xb312fbe001c832cbdf7bb8598df757fa68b3ee3390d12e00000529dc00000321f8000007c7f000d811cf6003babfdec007719c8f800ecfcc1f00000173fe001661647c0058c367f000b4e75fe
  | 22, 0 => 0xe95f80000074be
  | _, _ => 0

private def cutCode (i : Nat) : Nat :=
  ((cutCodePages (i / 256) (i / 16 % 16)) >>>
    ((i % 16) * 39)) &&& 0x7fffffffff

set_option maxRecDepth 10000 in
private def cutWirePages : Nat → Nat → Nat
  | 0, 0 => 0x1e001e000000000003fffc000000000007f80000000000000f0f00000000000019998000000000002aaa8000000000002aaa80000000000033330000000000001e1e00000000000003fffffffff800000007fff0000ffff0000fe01fe01fe01fe01c3c3c3c3c3c3c3c26666666666666662aaaaaaaaaaaaaaa
  | 0, 1 => 0x1e1ffffe000000003c3c3c3c000000007878000000000000f000f000000000018181818000000002828282800000000282828280000000030303030000000001fffffe0000000003fc03fc0000000007f80000000000000f000f000000000019801980000000002a802a80000000002a802a8000000000330033
  | 0, 2 => 0xaaabfffe000000015555555400000002aaa8000000000005500550000000000a0a0a0a0000000011111111000000001f9f9f9f8000000033ff33ff000000006667fffe00000000cccccccc000000019998000000000003300330000000000606060600000000088888888000000008888888800000000fff0fff
  | 0, 3 => 0x1e1e1e1e000000003c3c0000000000007800780000000000eeeeeeee0000000199999998000000033330000000000006600660000000000c0c0c0c0000000015555555400000002aaa8000000000005500550000000000a0a0a0a0000000011111111000000001dddddddc00000002fafafaf8000000055ff55ff
  | 0, 4 => 0xaa000000aa000000cc000000cc00000078000000780000000ffffffff00000001fffffe0000000003ffffc3c000000007fffe66600000000ffffaaaa00000001fffe000000000003ffc3ffc000000007fe67fe600000000ffaaffaa00000001fe01fe0000000003fc00000000000007e7e7e7e00000000fafafafa
  | 0, 5 => 0x1e1e0001fffe00003c3c00003c3c00007878000000000000f0000000f00000018180000181800002828000028280000282800002828000030300000303000001fffffffffe000003fc03fc03fc000007f80007fff800000ff000000ff000001fe00000000000003c0000003c0000006600000066000000aa000000aa
  | 0, 6 => 0xa0a00000a0a000011110000111100001f9f80001f9f800033ff000033ff00006667fffffffe0000cccccccccccc000199980007fff800033330000333300006666000000000000cc000000cc000001818000018180000222200002222000022220000222200003ffc00003ffc0000787ffffffff80000f0f0f0f0f0f
  | 0, 7 => 0x15555555555540002aaa80002aaa80005555000000000000aa000000aa000001414000014140000222200002222000040004000400000007777000077770000bebe0000bebe000157fc000157fc0002aaaffffffff80005555555555550000aaaa0001fffe00015554000155540002aaa800000000000550000005500
  | 0, 8 => 0x1ff540001ff540003fc03fc03fc000007f8000007f800000ff00000000000001f9f80001f9f80003ebe80003ebe80007878787878780000f0f00000f0f00001e1e0000000000003c0000003c0000007777000077770000cccccccccccc000199980001999800033330000000000006600000066000000c0c00000c0c0
  | 0, 9 => 0x1400140014001400140014001400140018001800180018000ffffffffffff0001fffeaaabfffe0003fffccccffffc0007fff8787ffff8000ffff00ffffff0001fffe0001fffe0003fffc0003fc000007fff800078780000ffff0000cccc0001fffe000155540003fffc000000000007ff800007ff80000ffcc0000ffcc
  | 0, 10 => 0x6600660066006600cc00cc00000000019800000198000003000300030003000440044004400440044004400440044007ffff8007ffff800f0f0f000f0f0f001e01fe001e01fe003c003ffffffffc007800787878787800f000f00ff00ff001e001e001e001e003c003c00000000007800000078000000c000c000c000c
  | 0, 11 => 0xaa01fe00aa01fe01540157fffffffc02a802aaaaaaaaa8055005500ff00ff00aa00aa00aa00aa015401540000000002a8000002a80000050005000500050008800880088008800fc00fc00fc00fc019ffff8019ffff8033333300333333006601fe006601fe00cc00cffffffffc0198019999999998033003300ff00ff
  | 0, 12 => 0x198000001980000030003000300030005555550055555500aa00aaaaaaaaaa015401540154015402a802a80000000005500000055000000a000a000a000a001100110011001100202020202020200040404000000000008000008080000000ee00ee00ee00ee017c017c017c017c02affff802affff8055555500555555
  | 0, 13 => 0x1fe015401fe015403fc0003fffc000007f8000007f800000ff00000000000001f801f801f801f803e803e803e803e807878780078787800f000f0f0f0f0f001e001e001e001e003c003c00000000007800000078000000ee00ee00ee00ee0199999801999998033003333333333006600660066006600cc00cc00000000
  | 0, 14 => 0x1feabfe01feabfe03fccffc03fccffc07f87ff807f87ff80ff00ffffffffff01fe01feabfeabfe03fc03fccffccffc07f807f87ff87ff80ff00ff00ffffff01fe01fe01fe01fe03fc03fc03fc000007f807f8078007800ff00ff00cc00cc01fe01fe0154015403fc03fc0000000007f8078007f807800ff00cc00ff00cc
  | 0, 15 => 0x61e061e061e061e0c0ffffc0c0ffffc18199998181999983030f0f03030f0f06060607fffffffe0c0c0c0ccccccccc181818187878787830303030303030306060606000000000c0c00000c0c00001800180018001800202020202020202020202020202020203fffffffffffffc07fffff807fffff80ffffff00000000
  | 1, 0 => 0xbfe0bfe0bfe0bfe15541554155415542878287828782878505ffff0505ffff0a0aaaaa0a0aaaaa14143c3c14143c3c2828282ffffffff85050505555555550a0a0a0a1e1e1e1e141414141414141428282828000000005050000050500000a000a000a000a0010101010101010101ff81ff81ff81ff8333033303330333
  | 1, 1 => 0x111111115555555422222222222222204444444444400000888888888008800111111110101010022222220000000004444400444444000888808088888080111000011110000022200000000000004404440444044400808080808080808100110011001100020022000000000004000000440000000707070707070707
  | 1, 2 => 0x15541554155415542a2a2a2a2a2a2a285055555050555550a0a0a0aaaaaaaaa141414141414141428282828000000005050000050500000a000a000a000a0011ff11ff11ff11fe23322332233223304554455445544550888ffff8888ffff11119999111199982222aaaa2222aaa844444447fffffff88888888cccccccc
  | 1, 3 => 0x1e181e181e181e183c283c283c283c287807f8007807f800f000f00ff00ff001e001e001e001e003c003c00000000007800000078000000e0e0e0e0e0e0e0e199819981998199832323232323232306066666060666660c0c0c0ccccccccc181818181818181830303030000000006060000060600000c000c000c000c00
  | 1, 4 => 0x1e1e1e1ebebebebe3c3c3c3cfcfcfcfc787878787ff87ff8f0f0f0f0f0fffff1e1e1e1e1e1e1e1e3c3c3c3c3c3c00007878787878007800f0f0f0f0c0c0c0c1e1e1e1e141414143c3c3c3c000000007878780078787800f0f0c0c0f0f0c0c1e1e14141e1e14143c3c0003fffc00007878000078780000f0f000000000000
  | 1, 5 => 0x20202020202020203ffffffc3ffffffc7ff87ffffffffff8fff0fff0fff0fff1ffe1ffe000000003ffc00003ffc00007c7c7c7c7c7c7c78f5f0f5f0f5f0f5f1e7e1e7e1e7e1e7e3c3ffffffffffffc787ffff8787ffff8f0fffff000000001e1ebebe1e1ebebe3c3cfcfc3c3cfcfc78787ff878787ff8f0f0f0fffffffff
  | 1, 6 => 0x3e3e3e3e3e3e3e3e545454545454545498989898989898991ff11ff11ff11ff22aa22aa22aa22aa44cc44cc44cc44cc888ffff8888ffff9111555511115555222266662222666644444447fffffffc8888888aaaaaaaa9111111133333333222222222222222244444444000000008888000088880001100110011001100
  | 1, 7 => 0x41414141e1e1e1e082828282aaaaaaa905050505050505020a0a0a0a0a000004141414140014000828282820202020105050500000000020a0a000a0a0a000414101014141010082800002828000010500000000000002080a080a080a0804040404040404040800280028002800100050000000000020000000a0000000
  | 1, 8 => 0x50015001500150008aa88aa88aa88aa91515151515151512222aaaa2222aaaa444444455555555488888888888888891111111000000002222000022220000440044004400440083fe83fe83fe83fd07850785078507820aaa0aaa0aaa0aa4141ffff4141fffe8283c3c28283c3c105055555050555520a0a0a0ffffffff
  | 1, 9 => 0x5401540140014000a802a802200220015005500000000002a00a000aa00a0005401100154011000a8000002a800000150000000000000028a8a8a8a8a8a8a85151515141414140a2a2a2a22222222145454540000000028a8a0a0a8a8a0a05151111151511110a2a00002a2a000014505450545054502888a888a888a888
  | 1, 10 => 0x5511551000000000aa22a802aa22a8015444444554444442a880000aa8800005501550155015500a8a8a8a8a8a8a8a95115511551155112a0aaa0aaa0aaa0a5401ffff5401fffea803fc02a803fc015005555550055552a00aa00ffffffff54015401fe01fe00a802a802aaaaaaa95005500550055002a00aa00aa000000
  | 1, 11 => 0x5554000155540000aaa80002a80000015550000505000002aaa0000888800005554000000000000aaa2aaa2aaa2aaa15505550555055502aa0aaa0aa00aa005541554141414140aa82aa80000000015505500555055002aa0a0a0aaa0a0a05540000155400000aa22aa22aa22aa215445544550055002a88aa8888888888
  | 1, 12 => 0x5555414155540000aaaa8282828282815555050000000002aaaa000aaaaa0005555111155551110aaaa2222aaa800015554444444444442aaa8888000000005555100155551000aaaa0202aaaa02015551111555511112aaa0a0aaaaa0a0a5554015555540154aaa80003fffffffd55500007fff80002aaa0000aaaaaaaa
  | 1, 13 => 0x5555555511100000aaaaaaaa200220015555555404040402aaaaaaa222222225555555414141414aaaaaaa802a802a95555555000055552aaaaaaa000000005555554155555540aaaaaa22aaaaaa215555500555555002aaaaa00aaaa00005555540154015400aaaaa800000000015555454555554542aaaa0a0aaaaa0a0
  | 1, 14 => 0x555555555f5f5f5eaaaaaaaaabfeabfd555555555557fffaaaaaaaaaaaaaa005555555555554140aaaaaaaaaaaa22215555555555500002aaaaaaaaaa0aaa05555555555115510aaaaaaaaa802a8015555555550000002aaaaaaaa8a8a8a85555555541414140aaaaaaaa828000015555555500050002aaaaaaa88888888
  | 1, 15 => 0x5555ffff5555fffeaaabfffeaaaaaaa95557fff80007fffaaaaffff000000005555ff555555ff54aaabebeaaaabebe95557777555577772aaabbbbaaaabbbb55555f5f55555f5eaaaaabfeaaaaabfd55555557fffffffaaaaaaaaffffaaaa55555555ff55ff54aaaaaaabebebebe95555555777777772aaaaaaabbbbbbbb
  | 2, 0 => 0x5d5d5d5d5d5d5d5caeaeaeaeaeaeaead57fffffd57fffffaaffaaffffffffff55ff55ff55ff55feabfeabfeaaaaaaa957fd57f807f807faaffaaff0000000055ff555555ff5554abfc03feabfc03fd57f8000557f80002afaaafaaafaaafa55dd55dd55dd55dcaaeeaaeeaaeeaaed557d557d557d557aaaaffffffffffff
  | 2, 1 => 0x6060606000000000c0c00000c0c000018001800180018002fffafffafffafff5f5fffff5f5ffffebebebebffffffffd7d7d7d7d7d7d7d7afafafafaaaaaaaa5f5f5f5e1e1e1e1ebebebebc000000017d7d55557d7d5552faf0f0fafaf0f0f5f5e00015f5e0000beaabeaabeaabea9787d787d787d787af00af00af00af00
  | 2, 2 => 0x66660001fffe0000cccc0000cccc000199980000000000033303330333033306644664466446644cc03fc00cc03fc0198019807f807f8033003300330033006600660000000000cc000000cc00000191919191919191930f030f030f030f06161616161616160c0c3c3c0c0c3c3c18181818787878783030303030303030
  | 2, 3 => 0x66667e7e66667e7ecccccffccccccffd9999999ffffffffb333333377777777666666667e7e7e7ecccccccccffccffd99999999999ffffb3333333333333336666666666660000cccccccccc00cc0199999999818181833333333222222226666666600000000cccccc00cccccc019999818199998183333222233332222
  | 2, 4 => 0x7667766776677666ec02ec02ec02ec01d5d5d5d5d5d5d5d373737373737373767fffffe67fffffecffccffffffffffd9ff99ff99ff99ffb3ff33ff0000000067fe000067fe0000cecececececececd9bb99bb99bb99bbb33f333f333f333f6667fffffffffffecccffffccccffffd999ffff800000003333777733337777
  | 2, 5 => 0x7e7e7e7ffffffffefcfcfcfcfcfcfcfdf9f9f9f800000003f3f00003f3f00007e007e007e007e00effeeffeeffeeffddddffffddddffffbbbbbbbbffffffff7777777777777776eeeeeeeeaaaaaaa9ddddddd99999999bbbbbbbb000000007777555577775554eeecccceeeeccccdddd80005ddd80003baabbaabbaabbaa
  | 2, 6 => 0x8181818181800001030303030003000206060604040404040c0c0c0000000008181800181818001030202030302020206000006060000040c0000000000000810181018101810101010101010101020006000600060004000c000000000008000000180000000fffcfffcfffcfffdfdfdfdfdfdfdfdfbf3fffff3f3fffff
  | 2, 7 => 0x8889999888899999111111133333333222222222222222244444444000000008888000088880001100110011001100207fe07fe07fe07fc0f0c0f0c0f0c0f081998199819981990303ffff0303fffe06078786060787840c0ccccc0c0cccc81818181ffffffff03030303c3c3c3c206060606666666640c0c0c0c0c0c0c0
  | 2, 8 => 0x980180019801800130022003300220026000000660000004c000000000000009191919191919191232323230303030246464644444444448c8c8c8000000009191818191918181232222232322222246400006464000048c0c8c0c8c0c8c09111911191119111200320032003200226622662266226644c4c4c4c4c4c4c4
  | 2, 9 => 0x991000019910000132033203320332026262626262626264c44cc44cc44cc4498199819981998193003ffff3003fffe6007f8066007f804c00cccccc00cccc98019801ffffffff30033003fc03fc026006600666666664c00cc00cc00cc00980198019800000130033003000300026006600440044004c00cc0000000000
  | 2, 10 => 0x999800011110000133300000000000026646664666466644cc0ccc0ccc0ccc0998199819801980133033303030303026606660000000004cc0cc00ccc0cc00998181819981818133000003330000026446644664466444c88cc88cc00cc00991199111111111132233220000000026446600664466004c888888cc888888
  | 2, 11 => 0x999980019999800133322223333222226664444666600004ccc888888888888999911100000000133322003333220026664040666640404ccc4444cccc44449998181999981819333003333330033266600007fffffffcccc0000ffff0000999800019999999933300003333000026660000660000004ccc0000c0c00000
  | 2, 12 => 0x999999988888888933333330303030326666666006600664ccccccc0000cccc999999980000000133333303333333026666644666666444ccccc00cccccc00999998019998000133333003300330026666600000000004cccc8c8ccccc8c8999981819999818133330303333000026666060606060604cccc0c000000000
  | 2, 13 => 0x999999999999980133333333333303026666666666644444ccccccccccc0000999999999981998133333333322332226666666660066004ccccccccc000000999999999191919133333333030303026666666606000004cccccccc000c000999999991111111133333332222000026666666440044004ccccccc80808080
  | 2, 14 => 0x9999fffe000000013333ff333333ff326667e7e66667e7e4ccceeeecccceeee9999bbbb9999bbbb33333f3f33333f3e666667fe666667fccccccccffffffff99999999ffff999933333333ff33ff3266666667e7e7e7e4ccccccceeeeeeee99999999bbbbbbbb333333333f3f3f3e6666666667fe67fccccccccccccffff
  | 2, 15 => 0x99ff99ffffffffff33ff33ff33ff33fe67fe67fe66666664cffccff00ff00ff99ff99fe0000000133ff333333ff333267f807fe67f807fccff0000ccff000099f999f999f999f933bb33bb33bb33ba66ee66ee66ee66ecccfcccfcccfcccf9999ffffffffffff3333ffff3333fffe6667fffe66666664cccffff0000ffff
  | 3, 0 => 0x9fff9fff9fff9fff3f3fffff3f3ffffe7e7e7e7ffffffffcfcfcfcfcfcfcfcf9f9f9f9f999999993f3f3f3c3c3c3c3e7e7e7e7800000004fcfcccccfcfcccc9f9e1e1f9f9e1e1f3f3c00033f3c00027e667e667e667e64f0fcf0fcf0fcf0f9e019e019e019e013b3b3b3b3b3b3b3a6e6e6e6e6e6e6e6ccffffffccffffff
  | 3, 1 => 0xaaa0aaa0aaa0aaa15511551155115512a807f802a807f8055005500ff00ff00aa00aa00aa00aa015401540000000002a8000002a8000005454545454545454a1e0a1e0a1e0a1e1434343434343434282878782828787850505050f0f0f0f0a0a0a0a0a0a0a0a141414140000000028280000282800005000500050005000
  | 3, 2 => 0xaaaaaaaaeeeeeeef555555557d7d7d7eaaaaaaaaaffaaffd55555555555ffffaaaaaaaaaaaaaaab5555555555540002aaaaaaaaa802a805555555550505050aaaaaaaa888888895555555400000002aaaaa802aaaaa805555505055555050aaaa8888aaaa888955540003fffc0002aaa80002aaa80005555000000000000
  | 3, 3 => 0xaeaeaeaeaeaeaeaf57fffffd57fffffeaffaaffffffffffd5ff55ff55ff55ffabfeabfe0000000157fc000157fc0002aeaeaeaeaeaeaead577557755775577aabeaabeaabeaabf5557fffffffffffeaaaffffaaaaffffd555ffff00000000aaaaeeeeaaaaeeef55557d7d55557d7eaaaaaffaaaaaaffd5555555ffffffff
  | 3, 4 => 0xbebe0000bebe00017c017c017c017c02effeeffeeffeeffddddffffddddffffbbbbbbbbffffffff7777777777777776eeeeeeee66666665ddddddd55555555bbbbbbba000000017777333377773332eeeaaaaeeeeaaaadddd0000dddd0000bb99bb99bb99bb997557755775577556e806e806e806e805cdcdcdcdcdcdcdc
  | 3, 5 => 0xc1c1c1c1c1c1c1c1838383830303030307070705050505060e0e0e000000000c1c18181c1c18181838282838382828307000007070000060c0e0c0e0c0e0c0c141c141c141c1418003800380038002fffafffafffafffdfdfdfdfdfdfdfdfbebffffebebfffff7d7d7d7ffffffffefafafafafafafafdf5f5f5f00000000
  | 3, 6 => 0xd9d99999d9d99999b3b28283b3b282836760000767600006cccecccecccecccd941d941d941d941b003b003b003b0035757575757575756aeaeaeac0c0c0c0d5d5d5d555555555abababa8000000035756060757560606aeaaaaaeaeaaaaad5d40001d5d40001ab03ab03ab03ab035557555755575556a00ea00ea00ea00
  | 3, 7 => 0xdd55dd5555555555baabbaa8000000037556600775566006eaaaaaaeeaaaaaadd540001dd540001b803b803b803b8037007700660066006e00ee00aa00aa00dc01dc0000000001b8033003b80330037005500770055006e000000ee000000d9d9d9d9d9d9d9d9b3b3b3b3333333336767676505050506cececec00000000
  | 3, 8 => 0xdddc0001dddc0001bbb80003333000037770000555500006eee000000000000ddd9ddd9ddd9ddd9bbabbbabbbabbbab7707770777077706ecceecceecceeccdd99dd9999999999bb33bb32a802a8037667766000000006ecccccceeccccccdd995401dd995401bb300003bb3000037557755775577556eaaeeaacc00cc00
  | 3, 9 => 0xdddddddd55555555bbbbbbb8000000037777766777777666eeeeeaaeeeeeeaadddddc01dddddc01bbbbb3b3bbbbb3b37777575777775756eeee0e0eeeee0e0dddd9999dddd9999bbbb3333333333337776666555500006eeecccc00000000dddd5555dddd5555bbbaaaab333000037775555555555556eeeaaaa00000000
  | 3, 10 => 0xe000000000000001bfbfbfbfbfbfbfbf77ff77ff77ff77feeeeffffeeeeffffddddddddffffffffbbbbbbbbbbbbbbbb7777777777766666eeeeeeeeeeeaaaadddddddddddc0001bbbbbbbbbb33bb337777777775577556eeeeeeeee00ee00ddddddddd9d9d9d9bbbbbbbbabababab7777777707070706eeeeeeecccccccc
  | 3, 11 => 0xe0a1e0a1e0a1e0a1c0c3c0c3c0c3c0c38007ffff8007ffff000ff00f000ff00e001e1e1e001e1e1c003c003ffffffff80078007f807f807000f000f0f0f0f0e001e001e001e001c003c003c00000038007800600060007000f000a000a000e001e00000000001c0030003c003000380050007800500070000000f0000000
  | 3, 12 => 0xe181e181e181e181c303c303c003c00386078606060606070c0f0c000000000e181e001e181e001c3030303c303030386000007860000070a0f0a0f0a0f0a0e141e141e001e001c283c2828282828385078500000000070a0f000f0a0f000e1414141e1414141c2800003c28000038407840784078407070707070707070
  | 3, 13 => 0xe1e1414141414141c3c282800000000387850007878500070f08080f0f08080e1e0a0a1e1e0a0a1c3c0c0c3c3c0c0c387800787878007870f00000ffffffffe1e00001fffe0001c3c00003c3c3c3c387800007878000070f00000f0000000e1e0000181800001c3c000028280000387800000000000070e0f0e0f0e0f0e0
  | 3, 14 => 0xe1e1e1e00001e1e1c3c3c3c00000000387878607878786070f0f0a0f0f0f0a0e1e1e001e1e1e001c3c3c003c3c0000387878007800780070f0f00000000000e1e1c1c1e1e1c1c1c3c30303c3c3030387860607878000070f0c0c0c0c0c0c0e1e1818000000001c3c30003c3c3000387850507878505070f0a0a0f0f00000
  | 3, 15 => 0xe1e1e1e1e1e00001c3c3c3c3c303c30387878787850785070f0f0f0f000f000e1e1e1e1e0000001c3c3c3c38383838387878786060606070f0f0f0c0c00000e1e1e1e180018001c3c3c3c28282828387878785050000070f0f0f0a000a000e1e1e1e101010101c3c3c3c14141414387878781818181870f0f0f000f000f0
  | 4, 0 => 0xe1e1f5f5e1e1f5f5c3c3d7d7c3c3d7d787879f9f87879f9f0f0f0fff0f0f0ffe1e1e1e1ffffffffc3c3c3c3ffffc3c387878787ff87ff870f0f0f0fcfcfcfce1e1e1e1f5f5f5f5c3c3c3c3d7d7d7d7878787879f9f9f9f0f0f0f0f0fff0ffe1e1e1e1e1e1ffffc3c3c3c3c3c3c00387878787878606070f0f0f0f0f0a0a0
  | 4, 1 => 0xe1ffe1fe01fe01ffc3ffc3fc0000000387ff878787ff87870ff00fff0ff00ffe1fe0001e1fe0001c3f3c3f3c3f3c3f387d787d787d787d70f5f0f5f0f5f0f5e1e7e1e7e1e7e1e7c3c3ffffffffffff8787ffff8787ffff0f0fffff0f0f0f0e1e1fffe0001ffffc3c3fffc000000038787ff878787ff870f0fcfcf0f0fcfc
  | 4, 2 => 0xe7e7e7e7e7e7e7e7cfcfcfcfc3c3c3c39f9f9f999999999f3f3f3f300000000e7e7e1e1e7e7e1e1cfcccccfcfcccccf9f9800079f9800073f0f3f0f3f0f3f0e667e667e667e667cc03cc03cc03cc0397979797979797971f1f1f1f1f1f1f1e1ffffffe1ffffffc3ffc3ffffffffff87ff87ff87ff87ff0fff0fff0f0f0f0
  | 4, 3 => 0xebebffffebebffffd7d7d7d7ffffffffafafafafafafafaf5f5f5f5f0f0f0f0ebebebeaaaaaaaabd7d7d7d400000003afaf8787afaf87875f55555f5f55555ebea0001ebea0001d7c3d7c3d7c3d7c3aaafaaafaaafaaaf500f500f500f500e9e9e9e9e9e9e9e9cfffcfffcfffcfff9f9fffff9f9fffff3f3f3f3ffffffff
  | 4, 4 => 0xf1f1f1f000000001e3e3c3c3e3e3c3c3c7c44447c7c444478f80000f8f80000f1e1f1e1f1e1f1e1e223e223e223e223c007c007c007c0077ff77ff77ff77ffefefefefefefefefdddffffddddfffffbbbbbbbfffffffff777777777777777eeeeeeee00000001dddc0001dddc0003b803b803b803b8075fff5fff5fff5ff
  | 4, 5 => 0xf555f555e001e001eaabeaaaaaaaaaabd557d55000000007aaaf000faaaf000f5555555f5555555eaa80003eaa80003d007d007d007d007a00fa00f000f000f401f40154015401e803e80000000003d0078007d0078007a00aa00fa00aa00f4000001f4000001e3e3e3e3e3e3e3e3c7c7c7c7878787878f8f8f888888888
  | 4, 6 => 0xf5f5555400000001ebe80003ebe80003d7d0000787800007afa0000aaaa0000f5f4000000000001ebe3ebe3ebe3ebe3d787d787d787d787af0faf0f0f0f0f0f5e1f5e154015401ebc3ebc000000003d7878787d7878787af0aa00faf0aa00f5e00001f5e00001ebabebabebabebabd647d647d647d647aaafaaafaaafaaa
  | 4, 7 => 0xf5f5f5f591919191ebebebeaaaaaaaabd7d7d7d000000007afafaf0fafafaf0f5f5f555f5f5f555ebebe803ebebe803d7d7c7c7d7d7c7c7afaf0f0fafaf0f0f5f5e1e1e1e1e1e1ebebc3c2aaa80003d7d7878000000007afaeaeafafaeaeaf5f59191f5f59191ebeaaaabebeaaaabd7d5555787800007afaaaaaaaaaaaaa
  | 4, 8 => 0xf8019801f8019801f0000003f0000003dfdfdfdfdfdfdfdfafffafffafffafff5f5fffff5f5ffffebebebebffffffffd7d7d7d7d7d7d7d7afafafafafaf0f0f5f5f5f5f5f55555ebebebebebe80003d7d7d7d7d787d787afafafafaaafaaaf5f5f5f5f401f401ebebebebe3e3e3e3d7d7d7d787878787afafafaeaeaeaea
  | 4, 9 => 0xf9e19801f9e19801f3c00003f3c00003e767e767e767e767cccfcccfcccfcccf999f999e001e001f333f33333333333e667e66000000007cccf000fcccf000f9999999f9999999f3300003f3300003e547e547e547e547c00fc00fc00fc00f801f801e001e001f003f00330033003e007e00000000007c00f000fc00f000
  | 4, 10 => 0xf9f9d9d9f9f9d9d9f3f33333f3f33333e7e6666787800007cfcccccccccccccf9f9999800000001f3f2a2a3f3f2a2a3e7e00007e7e00007cfc0000f0f00000f9f8000199980001f3f0000000000003e7c7e7c7e7c7e7c7cf0fcf0fcf0fcf0f9e1f9e1e1e1e1e1f3c3f3c330033003e787e78000000007cf0f0f0fcf0f0f0
  | 4, 11 => 0xf9f9f9f9f999f999f3f3f3f3f003f003e7e7e7e7c7c7c7c7cfcfcfcf0f0f0f0f9f9f9f9d9d9d9d9f3f3f3f333333333e7e7e7e545454547cfcfcfc00000000f9f9f9e1f9f9f9e1f3f3f333f3f3f333e7e7e007e7e7e007cfcf8f8fcfcf8f8f9f9e1e1f9f9e1e1f3f3c3c3c3c3c3c3e7e7878666600007cfcf0f000000000
  | 4, 12 => 0xfdf9fdf9fdf9fdf9fbebfbebfbebfbebf787f787f787f787eeefeeefeeefeeefd99fd99fd99fd99faabfaabfaabfaabf007f007f007f007dfdfdfdfdfdfdfdf9fff9fff9fff9fff3f3fffff3f3ffffe7e7e7e7ffffffffcfcfcfcfcfcfcfcf9f9f9f9f9f9e1e1f3f3f3f3f3f33333e7e7e7e7e7e00007cfcfcfcfcf0fcf0
  | 4, 13 => 0xfe00000000000001fbfbfbfbfbfbfbfbf7f7f7f7e7e7e7e7efefefefafafafafdfdfdfde1e1e1e1fbfbfbfbbbbbbbbbf7f7f7f666666667efefefeaaaaaaaafdfdfdfc00000001fbfbf3f3fbfbf3f3f7f7d7d7f7f7d7d7efef0f0fefef0f0fdfdddddfdfdddddfbfb3333fbfb3333f7f55557f7f55557efe0000fefe0000
  | 4, 14 => 0xfe015401fe015401fc02a803fc000003f805500550055007f00aa0000000000fe014001fe014001fc022003fc022003f802a807f802a807f003300ff003300fe001e01fe001e01fc000003fffffffff8000007fff80007f000000ff00ff00fe000001fe000001fc000003c0000003f800000660000007f000000aa000000
  | 4, 15 => 0xfe01fe0066006601fc03fc003c003c03f807f8000007f807f00ff0000000000fe01f801fe01f801fc03e803fc03e803f8078007f8078007f00f000ff000000fe01e001e001e001fc03c00000000003f8077007f8077007f00cc00ff00cc00fe019801fe000001fc03300330033003f806600000000007f00c000ff00c000
  | 5, 0 => 0xfe01fe01fe019801fc03fc03fc02a803f807f807f8000007f00ff00fc00fc00fe01fe01f401f401fc03fc03c003c003f807f80780000007f00ff00ee00ee00fe01fe0198019801fc03fc0330000003f807f80600060007f00ff00aa00aa00fe01fe0154000001fc03fc0280028003f807f80440044007f00ff0055005500
  | 5, 1 => 0xfe01ffe1fe01ffe1fc03ff33fc03ff33f807fd57f807fd57f00ff55ff00ff55fe01fe67fe01fe67fc03fc3ffc03fc3ff807f807fffffffff00ff00ffffff00fe01fe01ffe1ffe1fc03fc03ff33ff33f807f807fd57fd57f00ff00ff55ff55fe01fe01fe67fe67fc03fc03fc3ffc3ff807f807f807fffff00ff00ff00f000
  | 5, 2 => 0xfe1ffe1ffe1ffe1ffc3ffc3ffc03fc03f87ff8787878787ff0fff0f00000000fe1ffe01fe1ffe01fc3c3c3ffc3c3c3ff8780007f8780007f0cff0cff0cff0cfe15fe15fe15fe15fc17fc17fc17fc17f81ff81ff81ff81ff00fffffffffffffe01fffffe01fffffc03fffffc03fc03f807fff80007fffff00ffff00000000
  | 5, 3 => 0xfe89fe89fe89fe89fcfffcfffcfffcfff99ffffff99ffffff33ff33fffffffffe67fe67fe67fe67fccffccffc03fc03f99ff9999999999ff33ff3300000000fe67fe01fe67fe01fccccccffccccccff9980007f9980007f30ff30ff30ff30fe45fe45fe45fe45fc47fc47fc47fc47f87ffffff87ffffff0fff0fffffffff
  | 5, 4 => 0xff111111ff111111fe200003fe200003fc07fc07fc07fc07f7f7f7f7f7f7f7ffeeffeeffeeffeeffd7ffd7ffd7ffd7ffaaffffffaaffffff55ff55fffffffffeabfeabfeabfeabfd57fd57fc03fc03faaffaaaaaaaaaaff55ff5500000000feabfe01feabfe01fd555557fd555557faa80007faa80007f50ff50ff50ff50
  | 5, 5 => 0xff540001fe000001fea80002aaa80003fd50000000000007fa8ffa8ffa8ffa8ff41ff41ff41ff41fe83fe83fc03fc03fd07fd0505050507fa0ffa000000000ff41fe01ff41fe01fe828283fe828283fd000007fd000007f88ff88ff88ff88ff11ff11fe01fe01fe23fe2222222223fc47fc4000000007f88ff00ff88ff00
  | 5, 6 => 0xff55ff5400000001feabfe83feabfe83fd57fc47fd57fc47faaff00ffaaff00ff55fe01fe01fe01feabfc02aaa80003fd57f80000000007faafaaaffaafaaaff55e141ff55e141feabbaabfeabbaabfd566447fd566447faaaaaaffaaaaaaff555555fe000001feaaaaaaaaaaaaabfd55555000000007faa0000ffaa0000
  | 5, 7 => 0xff77ff77ff77ff77febffebffebffebffd57fffffd57fffffaaffaaffffffffff55ff55ff55ff55feabfeabfeabfc03fd57fd57fd555557faaffaaffaa0000ff55ff55ff41ff41feabfeabfe23fe23fd57fd57f807f807faaffaafaaafaaaff55ff55e141e141feabfeabbaabbaabfd57fd5664466447faaffaaaaaaaaaa
  | 5, 8 => 0xff999999fe000001ff33333333333333fe66666000000007fccaa88ffccaa88ff980001ff980001ff300003fc000003fe60000666600007fcc000000000000ff91ff91ff91ff91ff03ff03ff03ff03fe07fe07f807f807fc0ffc0c0c0c0c0ff81ff8000000001ff03fc03ff03fc03fe060607fe060607fc00000ffc00000
  | 5, 9 => 0xff99ff99f999f999ff33ff33c303c303fe67fe6776677667fccffccccccccccff99ff9955115511ff33ff3000000003fe67fe07fe67fe07fccff88ffccff88ff99fe01ff99fe01ff33fc03fc03fc03fe67f80666600007fccff0000000000ff99f999ff99f999ff33c303ff33c303fe677667fe677667fccccccffcccccc
  | 5, 10 => 0xffdd5555ffdd5555ffb80003ffb80003ff67ff67ff67ff67feaffeaffeaffeaffc1ffc1ffc1ffc1ff77ff77ff77ff77fe7ffe7ffe7ffe7ffccffffffccffffff99ff99ffffffffff33ff33ff33ff33fe67fe67fe67f807fccffccffccccccff99ff99ff980001ff33ff33ff03ff03fe67fe67fc47fc47fccffccff00ff00
  | 5, 11 => 0xffe00001fe000001ffc00003c3c00003ff80000000000007feeffeeffeeffeeffddffddff99ff99ffbbffbbfeabfeabff77ff77f807f807feeffeeeeeeeeeeffddffdd99999999ffbbffbaaaaaaaabff77ff7000000007feeffccffeeffccffddff55ffddff55ffbbfc03ffbbfc03ff777777ff777777feeccccffeecccc
  | 5, 12 => 0xffe1ffe000000001ffc3ff03ffc3ff03ff87fd07ff87fd07ff0ff00fff0ff00ffe1fe01fe01fe01ffc3fc03c3c00003ff87f80000000007ff0fcf0fff0fcf0ffe1f5e1ffe1f5e1ffc3c3c3ffc3c3c3ff878787f8000007ff0f0f0f0f0f0f0ffe1e1e000000001ffc33303ffc33303ff855507ff855507ff00000fff00000
  | 5, 13 => 0xffebffebffebffebffcfffcfffcfffcfff87ffffff87ffffff0fff0ffffffffffe1ffe1ffe1ffe1ffc3ffc3ffc3fc03ff87ff87ff878787ff0fff0fff00000ffe1ffe1ff81ff81ffc3ffc3fe83fe83ff87ff87f807f807ff0fff0fcf0fcf0ffe1ffe1f5e1f5e1ffc3ffc3c3c3c3c3ff87ff8666066607ff0fff0aaa0aaa0
  | 5, 14 => 0xfff5fff5fff5fff5ffebffebffc3ffc3ffd7ffd7fd57fd57ffafffaff00ff00fff5fff5f5f5f5f5ffebffebc3c3c3c3ffd7ffd555555557ffafffa00000000fff5ffe1fff5ffe1ffebfeabffebfeabffd7f807ffd7f807ffafafafffafafafff5e1e1fff5e1e1ffeaaaabffeaaaabffd00007ffd00007ff8fff8fff8fff8
  | 5, 15 => 0xfffdfffdfffdfffdfff3fff3fff3fff3ffe7ffe7ff87ff87ffcfffcffccffccfff9fff9fe01fe01fff3fff3f3f3f3f3ffe7ffe787878787ffcfffcccccccccfff9fff800000001fff3ffc3fff3ffc3ffe7fe67ffe7fe67ffcff00fffcff00fff9f9f9fff9f9f9fff3c3c3fff3c3c3ffe66667ffe66667ffc0000fffc0000
  | 6, 0 => 0xfffe0001f5f40001fffc0003c3c00003fff8000780000007fff0000eeee0000fffe000199980001fffc000330000003fff8000606000007fff0000aaaa0000fffe000154000001fffc000282800003fff8000444400007fff000055550000fffe000066660001fffc00003c3c0003fff8000007f80007fff000000000000
  | 6, 1 => 0xfffe0067fffe0067fffc003ffffc003ffff80007fffffffffff0000ffffff00fffe0001ffffe1e1fffc0003ffff3333fff80007fffd5557fff0000ffff5555fffe0001fffe6667fffc0003fffc3c3ffff80007fff807fffff0000fff00000fffe0001ff980001fffc0003fea80003fff80007f8000007fff0000fcfc0000
  | 6, 2 => 0xfffe1e1e1e1e1e1ffffc3c3c00000003fff87807fff87807fff0c0cffff0c0cfffe1415fffe1415fffc1417fffc1417fff8181ffff8181ffff00fffffffffffffe01fffffe01fffffc03fffffc0003fff807f807f807fffff00ff00000000fffe01e1fffe01e1fffc0333fffc0333fff80557fff80557fff0055ffff0055
  | 6, 3 => 0xfffe8889fffe8889fffcfcfffffcfcfffff99ffffff99ffffff3333fffffffffffe6667fffe6667fffccccffffc0003fff999999999999ffff333300000000fffe6601fffe6601fffcc0c3fffcc0c3fff91117fff91117fff1111ffff1111fffe1ffffffe1ffffffc3c3ffffffffffff8787ffff8787ffff0f0fffff0000
  | 6, 4 => 0xffff1111ffff1111fffe2223fffc0003fffc444444444447fff888800000000ffff1001ffff1001fffe0203fffe0203fffbbbbffffbbbbffff5f5fffff5f5ffffeabfffffeabfffffd5557fffffffffffaaaaffffaaaaffff5555ffff0000fffeaaaaaaaaaaabfffd555400000003fffaa807fffaa807fff5050ffff5050
  | 6, 5 => 0xffff5555dddd5555fffeaaab33322223fffd555555555557fffaaaa00000000ffff5541ffff5541fffeaa23fffeaa23fffd5007fffd5007fffaa00ffff0000ffff540154015401fffea80000000003fffd4547fffd4547fffa0a0ffffa0a0ffff4141fffe0001fffe828282828283fffd050000000007fffa000ffffa000
  | 6, 6 => 0xffff818181818181ffff030000000003fffe0007fffe0007fffbbbbffffbbbbffff5f5fffff5f5ffffeabfffffeabfffffd5557fffffffffffaaaaffffaaaaffff5555ffff5401fffeaaabfffe8283fffd5557fffc4447fffaaaaffff0000ffff5555ff555555fffeaaabfc02a803fffd5557d7d55557fffaaaaf0f0a0a0
  | 6, 7 => 0xffff9999fe019801ffff3333f3f33333fffe666787860607fffcccceeeeccccffff999999999999ffff3332aaaa2223fffe666000000007fffccc0ffffccc0ffff9911ffff9911ffff3003ffff3003fffe6007fff80007fffcc00cc00cc00ffff980000000001ffff2323ffff2323fffe0607fffe0607fffc0c0ffff0000
  | 6, 8 => 0xffffdd99ffffdd99ffffbaabffffbaabffff7007ffff7007fffececffffececffffd5d5ffffd5d5ffff8383ffff8383fffeeeeffffeeeeffffcfcfffffcfcfffff99ffffff99ffffff3333fffffffffffe6667fffe6667fffccccffffcc00ffff9999ffff8181ffff3333fffe2223fffe6667fff80007fffccccffcccccc
  | 6, 9 => 0xffffe1e155554141ffffc3c000000003ffff8607ffff8607ffff0a0fffff0a0ffffe001ffffe001ffffc003fffc0003ffff800780078007ffff00000000000ffffddddffffddddffffbbbbffff3333ffff7777fffd5557fffeeeeffff0000ffffddddddddddddffffbbbb33333333ffff777555555557fffeeee00000000
  | 6, 10 => 0xfffff1f1fffff1f1ffffd7d7ffffd7d7ffff9f9fffff9f9fffff0fffffff0ffffffe1e1ffffffffffffc3c3ffffc3c3ffff8787ffff8007ffff0f0ffffc0c0ffffe1e1ffff4141ffffc3c3fffc0003ffff8787ff878787ffff0f0ff00f000ffffe1e1f9f9e1e1ffffc3c3ebebc3c3ffff878787878787ffff0f0ccccc0c0
  | 6, 11 => 0xfffff9f999999999fffff3f000000003ffffe787ffffe787ffffcccfffffcccfffff801fffff801ffffebebffffebebffffd7d7ffff8787ffffafaffffaaaafffff5f5fffe0001ffffebebebebebebffffd7d787878787ffffafaaaaaaaaafffff5f400000001ffffebc3ffffebc3ffffd557ffffd557ffffa00fffffa00
  | 6, 12 => 0xfffffe01fffe0001fffffc03ffc3fc03fffff807fe67f807fffff00ffaaff00fffffe01fe01fe01fffffc03c3c3c003fffff80666666007fffff00aaaaaa00fffffe0000000001fffffbfbfffffbfbffffe7e7ffffe7e7ffffcfcfffff0f0fffff9f9ffff9999fffff3f3fffc0003ffffe7e7e7e7e7e7ffffcfcf0f0f0f0
  | 6, 13 => 0xffffff55ffff5555fffffeabfffc0003fffffd57fd57fd57fffffaaff00ff00ffffff5555555555fffffea800000003fffffd07fffffd07fffff88ffffff88fffffeabfffffeabfffffccffffffccffffff87ffffff87ffffff00fffffffffffffe01fffffe01fffffc03ffffc003fffff807fffe6007fffff00ffffaa00
  | 6, 14 => 0xffffffe1ffe1ffe1ffffffc3fc03fc03ffffff8787878787ffffff000000000ffffffddffffffddffffff33ffffff33fffffe67fffff807fffffccffffccccffffff99fffe0001ffffff33ff33ff33fffffe67f807f807fffffccccccccccffffff9800000001ffffff03ffffff03fffffd57fffffd57fffffaaffffff00
  | 6, 15 => 0xfffffffe001e001ffffffffc0003fffffffffff80007f807fffffff0000f0f0fffffffe00019999fffffffc0002aaabfffffff80002aaaffffffff00003333fffffffe00001e1ffffffffc000003ffffffffe7ffffffe7ffffffafffffffaffffffe1ffffffe1ffffffc3fffffc03ffffff87ffff8787ffffff0ffff0000
  | 7, 0 => 0xfffffffe1e1ffffffffffffc3c3c3c3ffffffff878780007fffffff0f000f00fffffffe18181819fffffffc2828282bfffffff82828282ffffffff03030303fffffffe01fffffffffffffc03fc03fffffffff807f80007fffffff00f000f0fffffffe01980199fffffffc02a802abfffffff802a802affffffff00330033
  | 7, 1 => 0xfffffffeaaabfffffffffffd55555557fffffffaaaa80007fffffff55005500fffffffea0a0a0a1fffffffd11111113fffffff9f9f9f9fffffffff33ff33fffffffffe6667fffffffffffccccccccffffffff999980007fffffff33003300fffffffe60606061fffffffc8888888bfffffff88888888ffffffff0fff0fff
  | 7, 2 => 0xffffffff55540001fffffffeaa82aa83fffffffd54455447fffffffaa00aa00ffffffff54000001fffffffea2a2a2a3fffffffd05050507fffffffa0a00000ffffffff40014001fffffffe22222223fffffffc44400007fffffff88008800ffffffff01010101fffffffddddddddffffffffafafafafffffffff55ff55ff
  | 7, 3 => 0xffffffff99819981ffffffff32233223fffffffe60066007fffffffcc000000ffffffff91919191ffffffff03030303fffffffe06000007fffffffc000c000ffffffff77777777fffffffebebebebffffffffd57fd57fffffffffaaaaffffffffffff55555555fffffffeaaaaa803fffffffd55550507fffffffaaaa8888
  | 7, 4 => 0xffffffffdddc0001ffffffffbb33bb33ffffffff75577557fffffffee00ee00ffffffffd9d9d9d9ffffffffababababffffffff07070707fffffffddddddddffffffff9f9f9f9fffffffff33ff33fffffffffe6667fffffffffffccccccccffffffff99999801ffffffff33330303fffffffe66644447fffffffcccc0000
  | 7, 5 => 0xffffffffebebebebffffffffcfcfcfcfffffffff87ff87ffffffffff0f0ffffffffffffe1e1e1e1ffffffffc3c3c003ffffffff87860607ffffffff0f0a0a0ffffffffe1e00001ffffffffc303c303ffffffff85078507ffffffff000f000ffffffffe0000001ffffffffbbbbbbbbffffffff77766667fffffffeeeeaaaa
  | 7, 6 => 0xfffffffffdfdfdfdfffffffff3f3f3f3ffffffffe7e78787ffffffffcfcccccfffffffff9f80001fffffffff3c3f3c3ffffffffe667e667ffffffffc00fc00fffffffff5f5f5f5ffffffffebebc3c3ffffffffd7d55557ffffffffafa0000fffffffff5e1f5e1ffffffffeaabeaabffffffffd007d007ffffffff8f8f8f8
  | 7, 7 => 0xffffffffff81ff81fffffffffeabfeabfffffffffd57f807fffffffffaaaaaaffffffffff540001fffffffffe83fe83fffffffffc47fc47fffffffff55ff55fffffffffe67fe67fffffffffc3ffc3ffffffffff807fffffffffffff00ff00fffffffffe01e001fffffffffc033003fffffffff8055007fffffffff000000
  | 7, 8 => 0xfffffffffffeaaabfffffffffffccccffffffffffff8787ffffffffffff00fffffffffffffe0001fffffffffff3fff3ffffffffffd7ffd7ffffffffff0fff0ffffffffffe1fe01ffffffffffc3c3c3ffffffffff800007fffffffffeeffeeffffffffff99ff99ffffffffff33fc03fffffffffe666667fffffffffcc0000
  | 7, 9 => 0xffffffffffffffe1ffffffffffffff33fffffffffffffd57fffffffffffff00fffffffffffff9f9ffffffffffffebebffffffffffff8787ffffffffffff000ffffffffffffddddffffffffffff3333fffffffffffe6007fffffffffffc0c0ffffffffffff5555fffffffffffea803fffffffffffd0507fffffffffff8888
  | _, _ => 0

private def cutWire (i : Nat) : Nat :=
  ((cutWirePages (i / 256) (i / 16 % 16)) >>>
    ((i % 16) * 63)) &&& 0x7fffffffffffffff

set_option maxRecDepth 10000 in
private def cutLeftPages : Nat → Nat → Nat
  | 0, 0 => 0x1000000109000010e0a40a1349900951010804021120122100802045244005030120509a4c004a8e0a40212418008500000100210200202020000000040000504201010040040860200812410000423e2689d948dee41c612bc7b2d90e5a943ea1992d64edc8b5c3989d1cd3387c8c6d9dc6ed780bbabe29c0b6946b8a9c
  | 0, 1 => 0x70721d09adc804b8a0c432021280083000806000240000420310c80002002041022110101400408a084020210800830008060000400000202004000400000870564509adc806f860288812530004e0001100002400094100a220410400130301444092180026060200012510000600011100004000900000000004000008
  | 0, 2 => 0x70765d89a5c846e80048b9010a10858000916200040109000100c404204204000044480840842c00048a8010a000581418866042521106382a264494c4213870520d89acc844b88080110010108020000022002001004202004400004200000000080000840008080000010000020000022000021000383b2e8494e0033c
  | 0, 3 => 0x20144488a48842e00008810000008480000002021021020383b2a84d6e0037c30365509a5c006e80048a00002000480008844021100122100a2204524001707052010928c00438000000001000002101080400010010210080004104000103012010920c0042880c8b9011a1085a14199760635211b6181a2e44d6c42178
  | 0, 4 => 0x600000020040001000000200008400008040000800383b2ec4d6e4237c406659808d4846d84068b9115b1085e0c0d97626b7011be383b2cc494e0233c0024588009004250c0ecbb1149908dd1c1d9762697211ba38390cc4d664225c40621980844844880040310000008000c0d9562697211ba382b22c4d664237c
  | 0, 5 => 0x71d20709a4ce34a8a3840602008c6810060008000018c0020e1008000230a041182030100402408a0840202008c281006000800000080020200000000308007076df89add866fc60298c12532044e9c14a1c26936092b180843049048101200008200001020044021081041200048c040182482008081808400490480010
  | 0, 6 => 0x20804008408008403000c01080041014f2a0c040178d03392c4304904f1812727edd89adde56fc84911100103ca029c96a1426937852b21244000000f0802020880000016100484900000001c200008220000006000120204000000b08000208000000080004e3a50e1241ac6859c7d97e26b739dbe28f10d8084a31a0c
  | 0, 7 => 0x7052810928d61438e0a5021241ac28500002000000584002021008000230a042010800820900020602402124180085000000000000000021e44300420f184253ca0701844e348c67310c1349304149cff97e26b7219bf01d62f404284316273da0709a4c824ac07100c01081041080e200800000080101c4000042040040
  | 0, 8 => 0x73da8109a4de14a887d43301089ca9110f280402113852201c4000000030800339a8709a4d824ace4b50a1349bc29588873122292610b9110c4204524c005202088000001000040410000108100101c74a1c269358d2a18db2b84d2e0137431920709a4c024a803000400000040000608040211001221008020452400050
  | 0, 9 => 0x1001000508000010000044000240400000040010200000439ff6fc4d6ef3b7e73fedf89a5de76ece7b51f1359bce979cfea7c26b778d2f39ef6384d6ef1b7e73da8709a4de34ac8795060108bc69188e6218229278c2919cd4384d26b1a5673da830920d6342c07110400002c60098f6a1422937852b39ed0384d2671a54
  | 0, 10 => 0x8c01806408110115180300c80022020a30040190200404446004030000880820c018064081101110000000000000009cf6e9c36b7f8d2f28e1918284b31a0c3011a60d29b02034e0eeff1b5bd0cdf1418cec142580906180ab30694d01138100122050920201000024408004040000004801024800040800110080901000
  | 0, 11 => 0xb014e60921b02265e0ecff135bd0cdfa0091fa0214a18b1580a330494d0113a8004660001202245000044000040400a00118000048009040022200000001220004660001202241380344ca1262422bff6e1db6b37cd6f6724c032040f888abc11866d28912135f8efbbdb5bb28ffb3106239020650455e0ae23694c881ba
  | 0, 12 => 0x460000120024040288810410004c1f14e05b4a35c54e3e29c0b69468829c3c11806d28910130180300c80022020030040190200404416084034104880903010000920800020402000104100004000000000000000000000000000000008c05e66409312355200acc0a124044abcf7b9c2697f8dbb41c6330042941162
  | 0, 13 => 0xbc15e06d29b10371184af1c8124286a23015819024840d44600903200108080bc14e66921b12365782b88da512206eab87311a292640f9560a6274524ca1f2ac14c46820910365180100c00022020a3011018000040d01e0af33694d891b831966709a5e026e8606cee134bc04dd0c051982486808980000110000101000
  | 0, 14 => 0xbf9de66dadb923f5fcbbccda537e66ebf75f9db4a7dcddf7e3bfff6d6fcb3febc35feedadb963f5f8abddda5372c6ebf1dffdb4a7c49df7e2bf3b6d6fc93febc15e66d29b12375180bc4c8126246aab05799b082c48d95e0af33690d891b2bc11a26d28b12135180344c80062420ab05791b0a6c40dd5e0ab33694d091b8
  | 0, 15 => 0x50412a0509263010e7b71e1b59bc697909262010207840528e1858284231a0c70775d8dadce56f880821108101ca021418c6414251850620208402040308080001000400061000000210081000002101002000001840020208002040308080000080000000001ffffffdb5bfeeffbff7f9db6b7fcdff47c4d132001b9882
  | 1, 0 => 0xbdb5fe7f39b12b770348fc242240548c4684e85c6480a04b9fd5f8ddaff1e5703a83e1295282886a3c4762622cc7815c7d9fe6ef7a1bbe80d23f494a94356151e23b1319602c1a0340742422405004060088484080a0080101c090890040101a01812100008020340642422405007f157b9b4a6dccdd6620c432040b888a
  | 1, 1 => 0x7052010928c00438602402124180085000000000000000000010080002002042010000820800020000000000000000000080400010010210080004104000100000000000000000000000000000000080480420830010a08010080802002040002010000400408000000000000000000000000000000020f09d0b0c931c09
  | 1, 2 => 0x7c53816d28d71538e0a6021a518c2871c14e0434a35850e3829808694630a1c504301050846141800020008000c20000004001020000042021008000230a04bc17e76d29f1277c602cce1243c04cd0f04e05b4a34414e39ed4384d26f1a5631920709a4c024a8e0a5021241ac2851c1d97626b7211be181b2a84d2e00374
  | 1, 3 => 0x51e23b1311663c0aa3c6322e308c38350fa8644a5138722a0f10cc94a272e4541e2191210461c0a03000024200c3004008060484000200a8f1998b8cb31e0d31b6771b31e02e6a6364663663c05854c6c8dc6ed780b2a98db3b8ddaf0177511a2331311602c0a03004424204050040080c048448020080d1088908200605
  | 1, 4 => 0x51e77f979d6e7edaa3c6772e32dcf835c7ddfc7ce798f9eb8f99f8fdef71e5d51e33b1719663c1a0342742c324c7025078cec584198f0288d1998b88b31e0551c3231718663c1a0302442c204c7005078ce458659870688d19d8b8cb0160d5063391719661c1a004af12c324094a40084e05864802048000900b08100401
  | 1, 5 => 0x820800804208c005fffffeff7bfe7ffff7dffffef7fdffffefbffbf9cfb9fbf8d81a27610373907184af0ec324216a5c7ccec7ce798f0ee8f3bf8b8cb31f2fdde3bb7719773d1ee7ffff3f7bfcfdfdcfeefc7ef7f8f2f81c4d10b081b1c0353eb3f179d6e3c9ea7d7762e32fc783dc7cefc7ce7d8f0fb8fbbfcfdef73f7d
  | 1, 6 => 0xd3eb3b975b6efc1f07507524a651d00f09242211283b4055f0ef776b5dcf1ba820c6e804328e2451c1311c89433822bcf6a3e279b7bd2b41c4074063047042c2488880421ed005e4fcbb13df918dfa08b172031c230b1612404402504600a820808804208c005041000008401000a0000220108030000104044021046000
  | 1, 7 => 0x2c14c4e8a49943e0f8a502d251a20a70b04201a0824404806004030000880800c00806000110100582100d04122024030020180004404006000030000080802c10006820810120180000c00002020030000180000404010080004104000100c0080600011010000000000000000000000000000000000000000000000000
  | 1, 8 => 0x2010000400408f8a300da512e2261b14601b0a25c44c3e29c0b6946b8a9c7c53816d28d71538988300c8102e222030060190005c44006008032040080884040000000061001782bccda536246eab05311a082440d91e08c036944880987fda8769a4df35ac5c3108d149320349f14a05a4835c54a3e3b6ef4d6eca3fc
  | 1, 9 => 0x6100000040200008c28100000000000184000000000000000000000201000040040800000000000000000000000000000001e0940b4906882942c10806820910120782502d241a20a5030020180004404016084034104880903c12016920c10528180000c000020200b04a05a0834414a1809008490600214
  | 1, 10 => 0x6100080840200008c2810c0480424830010a00000000000000006052010820c61428b88702ca10ae2a31310e0590215c5462821808284230a0c73da8709a4de34ac87940201089c2911c14a0424835850a383b2ec4d6e72b7c40621980844e5488e0a40212518c28710108040001185020000000000030800
  | 1, 11 => 0xc01006408010110180200c80002020030040190000404006008032000080800c01006400010100f8a502d241ae2a51b14a05a0835c54a262140b0002b8a842c10806820971120180100c0002e220131080580011c54216084034104880900c00006000010100e0a40212418c28510108040001185021809008490630a14
  | 1, 12 => 0xc01806408110110582300d84122024030060190004404006008032040080883c13016d28c10538180200c810020220f04c05b4830414a06008032000080800c03016408410518582200d85102026131060190205c4442e2180b284238a8c3c11806d28910130f8eebbdb5b928ff03095639024050d43e2980b69460829c
  | 1, 13 => 0xc01806400171100180702c800ae2a10b04601b0825c4482620c032040b88885c43816508571518782300da512e2261f14e05b4835c54a0600c032000b88806c53816c28d71538f8a602da518e2a71310c0590211c54606008032040388884c43016400471508180200c8000e2200f04e05b4a34414e1608c03614488098
  | 1, 14 => 0x7c73996d29d71538f8af8ada53ae2ef1f14e15b6b37c56e2621c0b2042b8a8c2c11806c28971130782702da51ae2a7030060190205c4443629c0b6106b8a947c53816d20d71528988702c800ae2a1030060190005c4401e09c0b6906b8a942c11806c20971120180300c8002e220030060190005c4401e09c0b6906b8a94
  | 1, 15 => 0x7fdb876dacdf35bcffb706da51ae6a79ff6e1db6937cd6b07c4c132000b98827fdb816dacdf15b8fcb70adb59be2b79f74e1db6b35cd6e3f2dc0b6946f8a9e7dd3836d28d73538f8a70eda51ae6a79f1df77b6b77d5fe3e3becf694ebabbc7c7399edacdf55b8f8af8bdb59beaff1f1df55b6b75c5fe3e29c4f6946faa9c
  | 2, 0 => 0x7df3b37f39f73d3af8a712da51ae2a73ff7f9db6b7fcdff7e3bfff6d6ffbbfefc57e76d29f7377df8a746da51ee6a7af05799b4a6dccdd4600d132001b9882fc57e16d29f71779782bccda536246ea3015819024840d47e2be2b6946b8bbe7c57e76d29f73779f8a702da51ae2a79f14e8db4a7dcd4e3fffeff6d6efbbfe
  | 2, 1 => 0x8e08806042118105180001c0840382000820020108230007efbffbf9cfb9fbf7ffbbf7fbdff3dbefbefffff7bfefff5f7ceedfce7dcf4ebee9d1bf9c7b9e9d5de3bb7719773d1a1b0344ec206e7205f1cee5fce7dc74eaef19dbb8cb39e8d0c21387619210912fbe732fe71ae3a75478cec5c6598f06a0f10c8908230e05
  | 2, 2 => 0x8c2558e44b01c351180211c89403822230040191080604067244470210fe8824e4988e44a1fd110879413018c9da91109a86603193b52221240440210768000208000042069000000011008401800339260391287f445570e6274314ce1b2ae1880e86299c1255c3109d1cd33834ab87313a39a670f947044070210ce082
  | 2, 3 => 0xdfcb8be54a5ff51dfcb31ddad53fe26bf9ff77b7bf7f5ff6736ee72678fe9eade6b99e54b5fd51dfcbb99dad73fa6ebf96e37b7bb7f56f6724c472250fe88a8e0988e44a17d1159c9311c8843fa20a38260391087f4416724c032250bc88a8e098064421791059c9211c8941fa2223826239128670456620c472250be888
  | 2, 4 => 0xce4b89e44a5fd51c84941300849da813f96e07b5ab7f54f67f4dd7b2d9ffc8bffdfefedeffff7fdfcffffdbdfffeffbf977bbb5aeffcdd4704d132211bd8828c0568e44b21c351dcb311d8d53fa26b3937bb912cffcd56f24d572a59ff88affffdfedefdff7fdffb71fdbddbfeb7a3e260991085ec4167e4c772670ff8ca
  | 2, 5 => 0xffffffffffffffffbfd777eeb6fffa3e3e2689d948dee41c6109c7b2d90e48943ea1992524edc0bfcbfdfdad7ffeefbff6e3fb7bb7fd6f7f3feef6f7efebfefe5b89ed6adfd53dfcb702dad5af2a7b39262391287f4454704c032210bc882fc5389ed6ad7d5399c9311c8943fa22a3004239128070443f2dc4f6b56fea9c
  | 2, 6 => 0x44000000002400000000108000100804000208200008000000000000000000044000840002c040288010410004c0001100000000090000000000000000020100008a48000a0000888010800058000000002100002000000000000000000000000000000001fffffffef7fffeffffeeeffdeffff4ffffddffffffffedf
  | 2, 7 => 0x31b6771bb5e02eea636cee376bc05dd40691d84a5480ab080c01109081014010024701211200a420340202528001106f05799b6b6c48fd560a6234524881f230146609a5a022e0e7bd8e1349bc6dd88873102292600b918cb2384d260137470765d89adc846f840288911491085c0c0d9542697001ba100a220452400170
  | 2, 8 => 0x201012940008820044222420801814008040484000200800000090800040130164509a4c006e840288811490005c0c0480424830010a000000000000000020144408a48002e0602c821241800cd0001100000000090100b22845260037430120109a4c004a80004020108800910c6d1d86ed680ab890da3b0d5ad01571
  | 2, 9 => 0x2010121000080243642235698019544699dc4e5580bb280d33b894ab0176511a2331395602c8ae7f52e3769bc795d0fa8444a513872298d90b8dda60165571f65d9bbdc84efa83c4332528909914c6d9546ed7003ba80d108894a20064501a0101210000802030000252800110406080448410030280c0000908000401
  | 2, 10 => 0x2012102008020000402420401004c6d9546ed3003ba90db2a8d5a60077501a2111294400c8a43288835690015c406000048400020080d328894a2007652034541ab4800ae20048a02420001484c6c8446ed30032a80d108894a2006453192011b30c00c2a03000024200010040688444a51003229819088d98600615
  | 2, 11 => 0x24701295200ac2606ce23663c01cd40091c04844802909809108d987006150000201210200802004ce22422c01c9480d1c068c68029880d23b094a90156111a6731311602e4a6068ec36634054c5c1d9f66ef7a13be80123c490c9025293036751bb5e00eea0048e024224014840080c04840802008002300908100521
  | 2, 12 => 0x1a4761295202ac22344662622c05814c651986cc680a9898c9138dda7016550180221210202802436cea356bc01dd4c6d9c46ed7803ba80d338894ab0076501a4701211200a420344622528c01914060080484080200981b3a8ddaf007752034741ab5a00ae20048e024224014848051906ad2802b88000100908100401
  | 2, 13 => 0x1a6731295602eca4368ec356b4055c4c6d9cc6cc780b9a80d239090890152121b6771ab4e02eea6364663769c059540688cc4a5180b2280d01909081014013196671bb4e02eea4328cc35694055c4061188484080a9080c011094a1014413192231b30e02c2a030044242040500406088c484180b0290c8110d18501411
  | 2, 14 => 0x388a21210363806e7fcee376bdc7dd4cefbdc6ed7e0bbbb8fb7b8ddafb1f7533be771bb5e82eeee3ecee376bcc7dd4c6dbdc6ed7c0bbbb8fb3fcddef4377d31b67f9bbde06efae3ecff376bd0ddd4c6d9de6ed7a1bbab8fb3b8ddef0177d31b67f9bb5e86eeae3ecfe377bc05df4c6d9dc6ef780bbeb8fb3b8ddaf41775
  | 2, 15 => 0xfdf7ffffbdf96fff7b6feeff7be25ffef6dfddfed7c4bfbdecaf33f9cd895bb8d81a276103129077b6eeeff7bc25ff6f0d7d9fce6c4addc612b83b0c9085a9bdb6f77bb5f12fee7b6feeff7be25ff6c6d9dc6ed780bbb98dbbb8fdef0177d73feff9bbdfe7efee7fdee376bfc7ddccefbdc6ed7d8fbbb9ed538dda7f1e57
  | 3, 0 => 0xfdf7ff7fbdf73ffee7fffe3f7bfc7dfdc7ddfe7ef7b9fbeb8fbbf8fdef31f7d31b7771fb5e63eeaa3c6762e32cc7834060488584098e0098dbbf8fdef0177d51e77b1719663e5a004af02c324014a5c7d9fc6ed798fbaa8f19d8bceb31e4d41e2191294461c8ae3eeee3f7bcc7df4c6d9fc6ed780bbafffffbbfdeff9fff
  | 3, 1 => 0x83ac5c92d608cac60758fd25ae51d5850fa8664b593b722a1f50cc96b24664503a81892d608c88207100024a4011004008062494803200c1d63b496b947563ae1cc4e8e699c3e544388911cd1185ca887312239a630b9510e224473446172820c4480c608c2c5041000008401000a0011020108030900104004063046040
  | 3, 2 => 0xc3ec7e92df28ead7a7dcff27bed1ddbecef1fa6ffea3abdf9ff3fcdfbf4777783ac7e92d728eac70758f524a641d48e0ea0ea4b58a3a21c1c633496b14756383ac7612d720aac707104424a441500e0eb1e24b5ca32b0c1163e496b94656381a47e92d720eac30048f124b64194a60091e2494c83290c000100929104401
  | 3, 3 => 0xc3ed7e96df2efad7ffffffffffffffffffffffffffe7bffdfdeff7fffdcf5fb8f89a2765231a907184af1ecb64396a68ef1fa6bdea3ab9c7d6ff7b6f9cf5eb93ad7e97df28ead7e7fdff37fffdfdffcffbfe6fdffbfbbc1c45109291b5c03c3ecfe92d73efac7a7dcff27aeddfd9ecef3fa6fdee3ab9f9ff3fcdfff4777f
  | 3, 4 => 0x802578965b20ca5287d43325ac9db916feffffffffe7bfff9ff7fcdfbff7f77f3fe7f9bffe8eeff677cff37efd1dddecef9dc6fdf82bbbc1d63f496b947563838822125220a807636cff37efc1ddd60eb1fa4b5ca3ab1c0123c492990652133be7f9bf7e8eeeb075cff25aed1dd9c0ea8664b5923322d9df3bcdfbf47777
  | 3, 5 => 0x2c14c468a49103e0582988d1492207c0b04201a0824404806004030000880802c144468a48103e0582980d0412206c03011018000040d0100a2204524001702c108068a49101a00000000108000103ffffffffffffffff9ffbfcffff77f7ff3ffff9ffffefeffe7feff3fffddfdff4fbdfe5f7dbbfb7c1c4910b29135c03
  | 3, 6 => 0x3db6777bb5e12fea5869e0f4636216c43091c1c844842d098db3b8ddaf017752db2917ab4d10daa0344222528801915f15f15b6b35c5fe160ae236524b89f07c53816d28d71538180300c8002e2200b05511b2b2040fc3e2be0b6946b8bbc0c05406408010350c0ac8a11498c2dd1f14e05b6b35c56e2021008042230a44
  | 3, 7 => 0x7dd3817f38d71d3a1b0300ec202e3204368c45da7104366be39c8bf9c6b8e9d0c2110761801091283c42225288c39140688444a5118722a0e1008908230e050180001210061802034422252880191501884448411870280100809080004013db6f77bb5f12fea7b6deef76be25fd4b64289e8c2c4a4886c0513908189481
  | 3, 8 => 0xc25707619210b52184ae0ec22421684300481d860842448600903b081084817df6f77bb5f73feafbefaaff79ae3ff5b7db55ead35c7fab8fb3b8ddaf31f7531b6771bb5e63eea8384462420cc7814060088484098e0098db3b8ddaf017754066711211661e4a0048e02422401485f7ce45fef35c76e86d1c8bb4a2b8ec5
  | 3, 9 => 0x7dd3a37f38f73d3a1b0344ec206e7205f7ddddfef79cffebefbf8bfdefb8ffd4de771769d671fda7b6feeff7be25ff5f1dfd5fef7dc7fe961afa3f5ed885f93db7777fbde12ffa7b6eeeff6bc25fd4360489d86084a4486c0913b081094817c77f17f39f71f7a184be0ec226e3685f14e85fce3dc74e8600d03b081b8c81
  | 3, 10 => 0x42008000fbeffeff7bee7ff7f7dfddfef7dcfffbffffbbfdeff9fff7df7ffffbdff7ffafbefeeff7bee7ff4f6dfddfef7dcffebefbf9bf9cfb9fbd0da5f27619373b52fbefeeff6bee7fd5f7cecdfef3dcf6ea6f1d9bb4a3b9ec53db7f77fb5f73feafbafceff79ee7ff4b65799fad2dcef89edbfbbfdafb9ff5
  | 3, 11 => 0x820c4480c608c2c51c1101c18c338309cf6a1e279b7bd2b21e500c063276a4422188488e698c0a4e4fcbb13df918df109a866031923122110e22447344617002080080c608c080041001008401800008200003180202001040000210040000208000042008000000001018c0181000000020108030000000004021006000
  | 3, 12 => 0x221c4488e688c2e0041001018c118100887110239a020b80104000021004000020c4080c608c2c040288911cd0185c0001102010803090170c4074734ce0d00e0880e0c619c1805c3100d0c5230240382201810846040070400706304e0c02c1080e86291c120180001c084038200886002239a2302847066270630ce1e2
  | 3, 13 => 0xac10806862918121180100c0842302023011038108070d0560a20743140e1b08e0c44e0c609c3c51c1981c08433868ab05313a18a470d97e3b2ef4f7e4e3fc8c2458e04b01c351582889d1cd1387c23011038108070d0460000702100e0808c04406042018341180000c084030202300001810806040170e6274734ce1f0
  | 3, 14 => 0xae188468e69981a51c1100c08423020ab87113a39a270f8570e6074734ce1f08e0c40e0c609c3c11c1881c084038682382003831827060470400302100c080ac14c4e8e691c3e1582889d1cd0387c23011038108070d0560a22347340c1f08c00006042018101180881c18c038782b05303a18a470d8460260702108e1a0
  | 3, 15 => 0x8e0cc0e04211c3455c3989d1cd3387cab86203a39a6706947044070630ce0c28e0880e04211c1055c3988d1cd2307cab87311a39a460f9470660302108c1a28e088060c61181855c3100d0c523024a382201810846041470440302108c082ae188068629181251c1989c18c33878a382203810867041570e62343148c1b2
  | 4, 0 => 0xfe5ec5e9e6dfd7ed5f398dd1cd33c7cbb97313a39a7f4f95f0e6374f34cf1f2fe7edde9efd9c7fd5c79b9d1df3387ebb9fb77a39b671fb5f1f6af4f3ece3f6fe5ec5e9eed9c7fd5c79b9d1cf3387cbb97333a3ba670fd5f0e6274f7cce1fafe5ec5e9e6d9c7ed1c1981c18c33878ab87313a39a470f9570e60743148e1b2
  | 4, 1 => 0xbe1de66d6bb1a3751c1344c88463420ab87793b3bee70fd5e0af376b5d8f1ba8c0560e44b21c3517c39cdd3cf73c7caf87713b7ba670fd570e737473dcf1f2ae1dc4ecee99c3f5fffdbfd3dfbfeffbff7b1fa79b7fdfb57ce6374734ff9f2ffda8769e6dfb5ad1f1104c0842f620bbf7b17a39b7f5fb5fcf63f4f36cf3f6
  | 4, 2 => 0xee5dccecee9fd3f55c3b89d9cd3fa7cb39262391287f4454704c032210bc882ae1dccecee99c3f59c9b91c8943fa6aa3015239128070d4772e6674734fe9f2ce4988e4ce1fd194849011018c1da103b97713b3ba7f4fd570e6674734ce1f2ffdfe7edeffff7fdfcffffdbdff3cffaf8779bb7bee78fd570ef376735cf1f2
  | 4, 3 => 0xfffefffbf7ffffeffffdfff7fff3dffebef3fbebdee7af9d7ce737d7b5cf5f38facfef2d739ebc71f1144e4a463520eb8f3f3ebdee72f9c7d63f796b94f5e38c2478f25321cb435f79b9f5ed3397ce0eb1fa4b5ca3ab181d40c496b046441afbcf6faf7b9ebe7fcbbdddbdf7fe7ebff7f3fb7bb7fdff7f3feef6f7efebfe
  | 4, 4 => 0x8e088060421181055c3989d1cd3387caf05907a58b071da460220702100e1a0ae1ec5e8e6d9c7ec64340313cd9189500828060319231227ffeff7fffdffdfbeffdfefeffbffbf7fffffffffffffffffffffffffffffffe7f6ff7b6f9ffdeb8f89a2765237b907184af1ecb64396a50fa0624b583b620dfdeff7fffdcf5fb
  | 4, 5 => 0xe0980e4c61fd180fcb702dad5af2a7038260191085e440070480726704e0c87c5381ed6ad7d538180201c89403822109280603193b5220104004063076840424a01004246940804100000840d2000082002031823020202100c021236a04000000804200c0017c3d8bd3cdb38fdab87313a39a670f95f0d40b4b168c296
  | 4, 6 => 0x8c01806442179101180a81c8940386a23015039108070d0460080322500c0888c01006442018101fcbd8bd3cdbfafdbb97b17a39b7f5fb570e6274734fe9f2ce4a81604257950d1c1100c0842f220ab87313a39a670f9662320f02123eba48c0440e04201c340fcbf8bdbddbfaff1c97916279b3b5ba3f2dc0f6f76feadc
  | 4, 7 => 0xbe1fc56de6d797edfcb702dad5af2a7a38260191085e441772fe2f6776febfefe5fc1edeedfd7f99c9e83c99c9fafb2f87f17b7bb671ff570ee276774ce1faae1dc4ece699c3e51c1300c89423022a3826019108460417e2be2f6f76bebfcbc1745edeec1c7f9f8af83dad5afaef230170391085f4d07e29c0b6b56bca9c
  | 4, 8 => 0x1a21192d640cc8a00402124a4019007f97f37b7bb7f5ff7f2ff3f6f7fffbfeffdfc7edeedff7fdfcffbbdbdfbfaffbf97f17b7bb7f5ff570ee276774fe9fafe5fc1ed6ad7d77d1c1b81c8942fa6abb97f17b39b7f5fb7f2dc0f6f76feadece4b81e4c65fd58d7c3f8bdbcdbfafdab87713b39a7f4f97f2fe2b6f76bcbfe
  | 4, 9 => 0x8da651f2d641cfcb1848a1e4a4039684fefbdfefdfe7bfa99df3bcdfbf4777503882292d628e882677cee37efc15dd40e2088494882a00811638496b94656131b6779bf7e0eeea0048e124a6419484feea47efdb6736a81d508c96b24664503880092d608c88207542225ac8119140e2000494802200811408496b046441
  | 4, 10 => 0xbdb6f7fbf7f1efeb7b6ceff7efc3dfd636118bc94887ad0dedb3bbdfbf0d7f58d8022725221a903786de3f6e7e39ed63091c3c94c872d0c60230792910e5a18c24707253218b43180040e4a4431206fefb57efdb673fbd7df6afd7b6ce7f7af9cc4faf699cbe71f5522e5aca31b1e3e2201c94846241d71e6a7d7b4ce5f3
  | 4, 11 => 0xbfbef7fbf7f9efef1f5567e5acf3db1efe7b9fefdbe7bfbd7ce737d7b5cf5f3bfbef77bf7f1afef7f7deef7efe35fdefe6a8dedcbc6b4bc7c451392918d483afbef5faf7f9cfef7f7ceff7efd3dfd63eb9c7cb5da73f2df1f7afdfbfce7f7ae3cf4faf7b9cbe75c39c9f5ed7397ce38b3c1c94cc62d1c70450392918c483
  | 4, 12 => 0xfffef7fbf7ffffefffffabfffdbfbfffbffb57ebdb7f7fbbffffbfffffffffd73fe779bf7eefeeafff723fffdbfbb750fa8464b593b722dfdf7ffdfbfcf7f7bfbff7fffff9effffffdeff7efffffdffffbffefffe7bffdfdf7bfdfbfcf7f7afbcf6faf7b9ebe77f7deff7efe3dfde3eb3cbc94cc7ad1d7df7bfd7b7cf7f7
  | 4, 13 => 0x1252008803ffffeffffffffffefeffdfffdfffffbffeff3ffff7fffffaf9de6fef6bffbe7ffffeeffffef7ffefeffddffdfdeffbffedd1bfbd7bde9f8f89a2765237b9077f7feffffff3dffff9ffd7ffffff7ffd71efa7f7fdce5fbfdf7f7fffff7fffb7b6eefffffc3dff7f1dfc7fdefdf7dec612b87b2d90e5a9
  | 4, 14 => 0x406219925246dc0a00403124a40db00501080449491a7028000000929034c01002018925200c80200443324a48198140ea0624b5823220a1340c4929076c0141e219925246dc0ae0ecbb37ff919df4009162496c03294a0310cc96b246645002018925200c80200000124a40190040080404948022008000000929004401
  | 4, 15 => 0x43c80892520ed80287d43224a48d38150f28044b593a72281c4000929034c0103aa1992d648cc8a84d43325ac9db91408a0624b582322081140c492900640102080092d608c88204100024a40110050788664b591b72280d10cc96b20664501a018925200c80203442225ac81191406000049480220080100c496b006441
  | 5, 0 => 0x3aa1992d646dc8a87d43324a48db8140ea06249481b60081d508c96b276e4543ca0192d64edc8a07100125ac1db1040e200249481b600a1f508896b234e4503aa1112d6469c8a07502024a40d30040e20004b581a620a1e5008929234e05038800125206980207100024a40d30040e280449491a70281d40c496b076c41
  | 5, 1 => 0x63fa9d9af6dedcaee7f43f37ed9df955cfea666fdb7b72aa1f50fc96b277e4743ea9992d65edc8ea7d43727ac9df915cff9766fff3b7bea1f72cc96fa76f6d63fe5d9af6cedeeae7fcbb37ef9dbdd5cfe8666ffb3b72ea1f72ec96ba76f6543ea1992de4edc9aa7d43327be9db935cfe8766fdb3b72a81d40c496b076c41
  | 5, 2 => 0x53eb3b97df6efc9a87d6772dacddf9154facec5d6d9af0681c4910b29135c0143eb3996df6edc9aa3c6772eb6cdf8340084e2596c83204a9f51dc9ebb77e4553eb1997de4edc9a87d47725aeddf9150fac665b793b726b9ff6fcdffef7f7f73fa9f9bf6defcae87d53725acbdf91dcf6a1c6fdb7af2b81c44109290b5c03
  | 5, 3 => 0x43ee7f92d76efecbbfd777efbefffb3fffee7ffffb7ff6fffffeeffffefefffcfeb99f6de5fdd9f9fd733edacbfbb1f3f2623d9687f645c7c4c03b290bcc83cfeb19f6de4fdd9b9cd331ecb43fb22e308463d96807244e7f54cf96b2feec74feb99f6de5fdd9b87d43325ac9db91dcfeefe7ffffbf2fb9ffbfcffff77f7d
  | 5, 4 => 0x3032199b72c0cc2a00403124a40190058fe8666bdb3b72aeff7fffbefbfffefcfeffff6df7fffdfa7deff2fbeddfdbfcffbfe6fdffbfbbf9ff3fcdfff77f7fc3ee7f92d76efecf87d47725acddf91e0eb1fa4b5cbbeb1c1c4110929135c03c3ee7992d76edecb0758fd25ae51d58e0091e2494c83290e1f72ec96b276f67
  | 5, 5 => 0xc2118f65201c902180200ecb4031224300401d94806240bffd4cfdfb6feed56ffa99faf6dfddaa9fd533e5acbfbb14be6201e9ca5e64887c44039290bcc814fea19f2d64fdd8a586131f4e5239244308063c94807240b9fd0ccdfb676e5543ea1992d64edc8a67340236e58d38540e200049481a600a1f50cc96b276e45
  | 5, 6 => 0xf89807652179902dff733fdfdbfbb75ffec67fffb3f76ea7f58cfb6f27eecd4feb19f6d64fdd8a1f1200ecb40f32243e2401d9481e640bf3dccffff6feedd2e3998fefe99c9b2fbe733fffdafbb74f6cc67fffb0736ebe39ccffbd6bee9d0c2198f65217d902f8a702fef5af3a74300601d9485e64086108c7b2d00e489
  | 5, 7 => 0xfffb99fffedfddbefff777fffffffb75ffee7ffffb7ff6fbfffeeffffefeffd7ffb99fffedfddba9fd733edbcbfbb35ffee67fdeb5f74e87d4cc7b2d0bec896ffb99fef6dfddaafff733ffedbfbb553fae67db597f762bfedc0ffff6feedd2f9980fef69fd9a2fff722fffdaf3b74feee45ffdb5e76abfedc0bfbd6bce9d
  | 5, 8 => 0x1a03a925220e802636cee37efc15dd4060088494882a00b83b3ccdb9f36f35002478925320ca4200407124a44190040091c0494c82290800010092910440173fe5d9bf6cedeeac7fcbb35ed9dbdd50fa8664b593b72291ce220d7b434d71038800125206980287dcb325ac9dbd9480d1726bda032b880122c4929006521
  | 5, 9 => 0x33be779bf7eefeea4738cd35ed5df5c5cff9dc6fdf9afba99df3b8dfbf35f7573da231b72e6bc2a07104424a44d70058ff9f66bdfbb7bab9ff3ccdfbf76f7543ee7992d76edeca87d47325acddb9140eb1c0494c9a69081c4100929134c0133be7f9bf7e8eeea4478f935ef5195c5c7d9fe6fdf9bfba98db3fcdfbf07775
  | 5, 10 => 0x7c77f9ff7bf7df7a184af1ecb64396a5fffbffefdfffffabfffeeffff6feffd6ffeddfaf6dfdfebe7fcff37efddfdddcffdfe7fffbbfbeb9ff7fcdfbff7f7773fe7f9bffeefefae7fcff37efddfdd50fb9ee4b5dbbfb299df3fcdfbf37f7503ac7a925326fa42c7fcff35edddfdd5cfe8ee6fdbbbf2aa1f51dc96b377e45
  | 5, 11 => 0x8c2018f25201c903180881e4a4039686300001c94806240bffffffffffffffd7ffffffff7ffffeafff777fffdfffb753faeefdb59fff62bffffbbffffbdffd3fbff77ff7f7bfeaffb746fef5ef7a743e2689d948dee40bfffbffffff7fffd7ffff9ffffffdffa9fdef3edbedfbfb5f7dfffffffdfffe9edbbffffff0f7fd
  | 5, 12 => 0x8f88807252179907dffcbbf5ed9fbfd7bffb67ebdb7f7fae7f72cf96b27efe5cfea19f2d64fdd8b1f1881e4a40fb6863e2001c9481e640d7df6efd7b6ce7f7ee7eddfaf6dfdfef5c79b9f5ed3397ce38a263c94847241d70e627d7b4ce5f38e088072521189075b6cbbf5ed839fd7b1db67e9cb5f7dac6122c792900e5a1
  | 5, 13 => 0xeffefffaf7ffffefdfffbbfdfdbfbffffffb7fefdb7fffbffff6efdffefefffeffeddfaf6dfdfef9fddb3e5acbfbf9ebef373ebda7f6f9c7d66c79290beda3effeddfaf6dfdfefdff533f5edbfbb5f3faa67cb597f763d7df6afd7b6feff7efdec5faf6dfdfef5f3989f5ed3fb7cebefb55ebdb5e7fbf7ed40bd396bce97
  | 5, 14 => 0xffffddfffedfdfffdfffbbfdedbfbfdfffee67fffb7f76fe7f5ccfb6b2feec7ffdfc5fffedfdfff5f3b89fded3fb7cfff6e05fdeb5e74fc7c4c03b290bcc83efffddfefedfdfffffffb3fffdbfbff73fbd67db793f7f6ff3feeffff6fefffae3ddcfefe99cbf7f8efb3fef5afbef6309563d968072d4ffff6efdfb6feff7
  | 5, 15 => 0xfffffffffffffffffffdfff7efffffdfbffbffebdbffffbffff7ffdfbfffff7cfeabbf2d67ffd8f7f7deff7efffffdebe739bebdaffef9dfdf7bbdfbfbdff78f88a2725237b907dffdfbf5efffbfdffff9ffefdfbfffae7f73cf96bb7efe5bfbefffbf7f9efef5c79f9f5ef7397cef6d9ffefdf87bfac6123c792990e5a1
  | 6, 0 => 0x8c0560f65a21cb53180ac1eca4439686300483d94887240c612b83b2d90c5a98c25707653218b43184260eca4431206301581d948862d0c600903b2d10c4898c01207652218903180240eca4431206300481d94886240c612bc7b2990e5a18c0128f65a21c913184270ecb6431226301581d96c862d4c600903b2910c481
  | 6, 1 => 0x8c25f8f65b31cb57384af5eeb643d6a7f1ddf7ffffa73fee633bcfb6fb4e7edac357cfeffa9cbf3786efbffffc39ff7f1dde7fdef873dec612be7b6f94e5e9cc6578f65b29cb53b8cef3eeb6c39eb6f0d5f3fdee872dcc612bc7b2910e5a18c2578f65321cb43184271ecb44392263084e3d94887240c612b87b2990e5a1
  | 6, 2 => 0xdde33b775b67bd1b1b0244eca44f7207379de7d96d9f7d6ced3bdfbadb0f7addc6779f75b67df5b1b4af5ecb643d6a73195e3d96c9f6d4fe3bfffffffcf7ffbc35feff7bb1eb77184bf5ecb663d6aef05799fdeec6addc600d13b2918d483ac35fcfe7bb1cb77786afdfef743d6e6f0d7e3fdeec72dcc612bf7b2d90f5ab
  | 6, 3 => 0x8da57ef6df21ebd3bfdff7eeb6fffebff9f7fbfdeeffeddff3ffeffffffefffce6df8f65b3fdb571c5bf1ecb66fb6af3926a3d968ff645c704d03b291bcc83ce6d78f65b2fdb531c5bf1ecb67396af3197e3d96cdf6d4c716bc7b2d94e5abfdf7ffff7bf7ff7ffbeeffffffdffff7779defdd6d9ffd6c6d2bd7b2d93fda9
  | 6, 4 => 0xbc3779ff7be1cf7b184af1ecb64396a6f04c85fdcb8634ac600903b2910c4818c2779f65b61cf5b586af1fcf74396e73fb7fbdb7cffef5eff7bffbefb7ffefbfbdfeffffb9ebf7fffeffffffd3dffe3eb5fbdb7ca7af5c7d6bd7b2d90f5ab8fad7ef6d729ebc71f1244eca443520e3eb5e3db7ca72f4c716be7b6f94e5eb
  | 6, 5 => 0xfc77f17f7bf79f7b786fe2fee7ef3ed7f14e85fdebde74ec600d03b291bcc81ec77f9fe7bf7df7bf8eef3fef7cfbef7319de7d96d9f7d6c612bc7b2d93eda9cc43217652679d0b180240eca44f3206f0dfe7fdefc73ded61afc7f3dd8e5b98c25f8f65b31cb53582340fce5631246300681d948c6240c612bc7b2d90e5a9
  | 6, 6 => 0xac15647ef6a18be3180240eca44312063095e3db7c872f4ff3ffcffbdffefbffdf7fbff7bf7ff7bf8effffef7effefff1dff7ffffff7fefe3bfcffbdfbefbdcc67f9f65b77df5b586bf1fcf76fb6e6f0dfe7fdefdf7dec612fc7b2d9beda9fc73b9ff7af7dd3b98c773eca4efba17f15f87fdebdf7ded60af07f395bedb1
  | 6, 7 => 0x8da33bf6d661ed8b7b6eefffefc3dfd6b6559bfbda87af8dedbbbbffff0d7fdbdb7777ff7e1afeb7b2646fef5c35a76360489d94886a40d6dbbeff7ff0e7fdbdb779ffffe1cffb1b4ef3edbec39fb63695e3d96c872d4c6d198bb6b30c6c58d81207652218903786efbffffc39ff6b0d5f3fbfe872fcc612bc7b2d90e5a9
  | 6, 8 => 0xfdf77fffffe7fffbfbeff3ffffefbff7379de7db7d9f7f6dedbfffffff8f7fdfc77fdfffff7dffb586bf9fdff6397e6fefdffffffa7bfffefbbffffff3fffdbdb7fffffff1effffbeeffffffd3dff6f6ddffffff87bfec6d3bdfb6fb0f7edadb57efeffa1ebf37b6ef7fef7c3def63695ebd96c87ad4dedbbffffbf0f7f5
  | 6, 9 => 0xae19a07e7ab189371c1340eca463120eb8f5f3fbfea72fcd71efc7f7fdce5f98e2d78f6df29cbd31c5af1ecb64396a6382483db58a7260c704903b2910c481fdf7fffffff7fffb7b6fffffffeffff7f7dfeffdefdffdec6d2fd7b2d9bfda9fdf7f77ffff7bffb7b6feeffefef7fd7f74e8dfdebdef4ec6c0d13b291bdc81
  | 6, 10 => 0xbe3ffdfffff9cfff5f7bfdfdff73d7efb9f7f3fbfeff6fddf1eff7fffdcf5fbfe7ffdfffff9cfff5c7bf9fdff7397ee38b7e3db7ce72f5d71efe7f7fd8e5fbae3df8fe7bb1cb771c5bf1ecb66396aeb8f7f3fbdae72f9c714dc7b6b1ce4c3ae3df4fef7b9cbe75c3bc9fdfd7397eeb87793fbdae72f9d71efa3f7bd8c5f3
  | 6, 11 => 0xbfbff77ff7f1afef1f1344eca463520ebefff7fbffe73ffdfdfbffffff4f7fd8faf79f6df69cfdbfcfffbffffffbffeb8f7f3fbfeff6fdff3ffcffbdfbefbf8e2df8f65b37db57fcbfcbfffdffbffeb87793fbdaff6f9ff2dd0bfbd7bce9f8e09a07652379907dcfffbfdffffbffff9ffe7ffffff7fee737bcfb6fb7efed
  | 6, 12 => 0x8fad78f65b27db539fdef3edacdfbf973fbde7db5dbf7f2e7f59cfb6f37eecdcfeb39f6d66fdd8b1f1ac1edac5fb7863ebdc5db5d9e7f2e7e590bb2d33ce8d8f89207652279903fffffffffffffffefeffffffffe7bffd7deff7f7fdcf5fbbfbffffffff1efff1f5bf5ecb663d6aefeffdfffdfe7bfbd7cef37f7b5cf5f3
  | 6, 13 => 0xfffff9ff7bf7df7b1f5bf1ecb66fb6a7ffeee7fffbff76ee7f5dcfb6b3feec5ffdba17f7af79d3b1f1340eca46f3207bfffe7fbffff7feffffbcfffff7effdcfef7ff6df6fffdf9fdff3edbeffbfbf7fbdefdf7dbfff6ffffbefffff7effdcfef79f6df6fdfdb1f5af1edbe5fb7a63ebde7db7d9f7f6e7f7bcfb2db3efad
  | 6, 14 => 0xeffffdfef6ffdfef9fd773edacffbb1ebe7793fbdaff6f9c7c4d03b291bcc83fffffffffffffffbfffeffffffdffff73fbdefdb7dbfff6dfdfbffffff3fffd8fad7af65b27fb53fffeffffefdfffd73facefdb59bff62dfdfbbbffbf3dff58f8922765227b903dffefbfdffdfbff7ffffe7ffffff7fee7f7fcfb6fbfefed
  | 6, 15 => 0x9f89a2775b37b917ffb74effedff7b5f3f2e8ddb59fef63d7ccd33f7b5fdcd3bf9ba77ff6f7bdafffb746fee5ef7a5e3e2699db58fee61e7e4d13b291fdc83dfcba3775277bd0f7f334cfee56f724fffffffffffffffffffffeffffffefffeffffdfeffffdfff9fdff3edbeffbfbebef7f3fbfeff6fdc7d6fc7b2d9bedab
  | 7, 0 => 0xfffbbf7fffffbdbfbfd776eeb6ef7a3e3ea6e9d96cdee45e7f5ddbb293bde879fabb3775377bd0fbf9746eeb4ef7a3e3ea6e9d94cdee41e7e4d53b2d1bdc8bffdfe77fffffbfff7f3bccfef76f76ee3e3789d96cdeed5d7cef33f395bddb3bf9de67f73b7bb677f3344fef56f726e3e3799d94cdeed1c7c4d13b2d1bdc8b
  | 7, 1 => 0xfffffffff7ffffef1f5bfdedae7ff78e3eb7ebd94cdfed1c7d4dd7b6b1ffcc38f8de6f6d63ffbc71f5becedae6f778f7faeefdd6dfff47ffeef77fbddffdbbffdbaffffefffdbf9f9355ecb47ff22e3e26abd968dfe45e7e4d57b291ffc838f89a2f6523ff9079f9344ecb46f722e3e26abd948ffe41ffffffbfbdfbdfbf
  | 7, 2 => 0x8f89a2765a37b917dfb746fce5ef7a5fff6e8dfdcbdef4be7e5d1bb293bde878f89a2765237b9077f3746fee5ef7a5ebe6689f9cadee49c7c4d13b291bdc838f89a2765237b9077f3746fee5ef7a5e3e2689d948dee41c7c5d1bb293bde87af99a27e72b7b9279fdbfdedbe7ff7af7fbfffdf7dffff7dfdeff7fffdffdfb
  | 7, 3 => 0xafbff77ef6f7bfef7f7766ffedef7b5e3eaecddb59def63c7d4d93b291bdc83bf9fe77ff6f7bfef5f3bccfded6f77ce3e3789d948deed1c7c4d13b6b1bdcc3ffdbabff7afffd3ffff776fef7ef7a7fff7f9dfdefdefdfffedd3bfff7fdedfffdba37f7af7bd3f9f9746ecb4ef7a3ebe6689f9eadee4ddfcdd1bfbd7bde9f
  | 7, 4 => 0x8fadf2765b37bb57ffffeeffefef7fdfffeecdfffbdef6fe7f5d9bb6b3bdec7bfbff77ff7f7bfefffbfcefffdef7ffebe7799fbdadeef9dfdffffffbfffff7ffffff7ffff7bfff7f7feeffffef7fffffffddffdffeffbdfdffbbffbfbdff78faff376d777bfcf5f7becfdef6f77cefeffcdfdcfdefdbc7d6f93b299bdda3
  | 7, 5 => 0xafbdfefef7bffbe7dfbbddfdfd7ff7eefe779bfffeffefdffeff3fffb7ffff7af9de6fef6bffbe71f1bc5edac7ff78ebe779bfbdadfef9d7cef17f395bfdb38f8de2f65237fb475f3bcdfded7ff7cebe668bfbdaffe69c7c4d17b6b1ffcc38f89a2f65237f907ffffeeffffef7ffefeffddffffdeffffffff9bfbdfbdfbf
  | 7, 6 => 0xfffff7ffffffffff7f7fefffefffffdebef7dbfbdeffef9dfdffbfffbfbfff78fadf2f65337fb475f7feffdedffffdefeffdfffdfffffbc7d5d9fb6b3ffec7ffdfe7fffeffffff5f3bcdfdfd7ff7efff7f8ffdebdffdfc7c6f17b2d1bfdabefdfe7fef6ffffefffb747fffdfffb7f3f2e8fdb59fff63dfcff3fffb7ffff7
  | 7, 7 => 0xeffffffef6ffffeffff777fffdfffb7f3faeefdb79fff67fffdddffbd7bfe9f8fa9baf65a37f917dff777fdedfffb5fffeeefffdbfff6be7f7fffb6bbfffe7cfebbbf6de7ffd9fbfd777efbefffb3fffeeffffdbfff6be7f5ddfb6b3ffec78fa9baf6d63ff9871f5777edaceffb1f3faeefd949dff43c7d4dd7b291bfc83
  | 7, 8 => 0x8fadfef6df3ffbd79fdbf5ecb67ff6af7fbfefdd6ddffd7dfdeff7fbddbfdbb8fadfaf65b37fb57ffffffffefffffdffffffffffbffffff7ffffff7b7ffff7cfeffbf6d67fffcf5f7bfdfded7ff7ce3eb7ebd948dfed1fffffffffffffffffffffffff7ffffef9fdff7edaeffff9efeffffffdfdfffbc7d6fd7b299bfda3
  | 7, 9 => 0xeffffffeffffffffffffffffffffffffffffeffffffffffe7f7fdfb6fbfffefbfbffffffffffffffffffffffffffffebef7fbfbfeffefdc7d6fd7b6f9ffdebfffffffffff7ffff7f7fffffffeffffe3ebfefdb7ddfff7d7deff7f7fdbfdfbfffffbff7bf7ff7f9fdff7ecb6effebebef7ebf9eedfedddfdffdffbdfbffbf
  | _, _ => 0

private def cutLeft (i : Nat) : Nat :=
  ((cutLeftPages (i / 256) (i / 16 % 16)) >>>
    ((i % 16) * 63)) &&& 0x7fffffffffffffff

set_option maxRecDepth 10000 in
private def cutRightPages : Nat → Nat → Nat
  | 0, 0 => 0x202220010900010000b0031000120110016006200024022002c00c400048044000000080000000800b0031000120110000000000000000002c00c000048040000000000000000000000000000000026e1219d3cad8f11f611bc39a6b069b94bd919ba445fd69b1eb9af958d7a95dade9bd93efe89bdbbe7db4febcafdadd
  | 0, 1 => 0x607b298909498198c046500212810221808ca004250204420008400002040082022200109000100c0465002128102200000000000000002000840000204008247a6189090901a84844c00212000240908980042400048020020000000001024226001090001204844c002120002400000000000000000000000000000000
  | 0, 2 => 0x58118a04094288000020040800840000004008100108000000801020021000000100204004200000020040800840181eca6042526064323db4c084a4c0d8405909880049809880b2130000930121000420000102004202c84c00024c048005801800009008080b21300009301200000000000000003211b40084a04098
  | 0, 3 => 0x458518a040942a80800a004080084400160462810250a2323dbcc586a4e1dc2422700b0d0043284844e0061a0086400000402810010820200280502002114647b6989094981b8c846d00212810261016426200126026022c20c400048054242260090900012880b2330408938521808ce00c35030c41211380186802190
  | 0, 4 => 0x4860082800804000000000000000040000010c000800323dbcc586a4e1dc647b798b0d49c3b8c8f6f3161a938771908de02c35030ce323dbcc586a4e1dc642378030d40c33088b2b3140893857191ede62c35270ee323dbcc586a4e1dc4059198a0449c298800230040881842091e9c62c34250ea323dbcc586a4e1dc
  | 0, 5 => 0x10d8018c300b2488210000086004480042000010c0089000040000000010200108000043002240021000008600448000000000000000000000000000000000747fff8fbfc9ebbc684dcc0b7700524841721e32ca24a23080243025940140210048604b280280400090c010500100840121812ca00a010800000218001000
  | 0, 6 => 0x30486008280080406090c010500100843600610c07c920082e43c2594e9442647b798b0d5dc3b880b2130000bb0120016006200074022002c00c0000e8040000000000014000000b00300003a0100016006000074020002c00c0000e8040000000000000000021090c0965045809d3ede63cf52f9ee385194029ca15288
  | 0, 7 => 0x74fb698d395fa5b821b00318603e491042000010c058900006c00c4000f824400580188001d0088210000186004481000000020000000201ae43c0414e844213848604b2822c0426090c09650050099dfffe2e3f272ef01824b0143402502035c87888289088c06090c01050010080c1218020a002010180000000000000
  | 0, 8 => 0x13d8018c301f248887b2331408bf8d300f600620007c12201c00000000b020013dc878cb29f2c8c27b90f19653e59181d735e2a1a752ab01ae43c4414e8446030486008294080406b00310003a01104f721e32ca7cb231bd37b07dfc137961384860cb2822c0c27090c09650458080e00002000081020182430441400406
  | 0, 9 => 0x302220053900210000000000000000000000000000000003bffffc7dfeff7de13dc978eb69f6e8ca7bb1f1965bf5939cffebe36ef7eb671bff73c6ddcf96d613dc878cb29f2c8c27b90f19653e59184f721e32ca7cb2309c24306594b160613dc878cb29f2c8c27090c09652c58080f721e220a7c32309ee43c6594f9646
  | 0, 10 => 0xcffa9e36ee7cb63185110029c8112803026a605bb802904e8f6f31e7a93c771c08ca014e5028441a1130029c80109030222005390021002000000860004000808880042400040181110029c801080
  | 0, 11 => 0x90048604b2a02845c8ffff171fd397fa0012580a1a8129152137300c5d004b28004860082a0084500090c010540108a00000000008001040024300415004228004860082a008446044400a720042004f721e32ca7cb23002c00c0000e804010048604b2802804c8f6f3161a9387710164260001260241211300084800090
  | 0, 12 => 0xa42260410920016108098c81054010c8d3e98734e47c96a3a3db4e69ca4d0dc3422604539002120200000886000400090898104240004802002020000000103422604539002120080080900000005000000100000000002002020000000108004860082a00845604d4c0b7740528a4f721e32cafcb334182430041500422
  | 0, 13 => 0xb422604539202161c846f0861ac186e29089810424800584000002000100020b426e645bba02965684dcc8b774052ca1d731f220af423b422e6be54354a5768404c64082a0086500090c810540108a1001010000800185a137322ddd014b2b7a6e64dbba22d6d684dec9f7f40d6dad09b9916ee80a594802432259501422
  | 0, 14 => 0xb726e645bba0296568fdcf8b777a53cad29b9916ee88b597a3fffe7dff4f5feb426f647bfa06b65e8ffdf8b77d353ebd09fb916ef82a5d5a3f73e6ddd494f6b426e645bba02965684dcc8b774052ca50131912ca80a195a137322ddd014b2b426e645bba0296520090c896540508a909b99062e802595a137322ddd014b2
  | 0, 15 => 0x702328353940b110a7bb1f7965bf7939016426c001764242840841a18215a08647b79bb0d49d3b880b2136000932121808ca0c42502444200084180020480800000030000010008002106000812021000420c0010240420008418002048080000000000000001efffff9f7fffdffadffb9f36eefcb7b49c24322595b1622
  | 1, 0 => 0xb426e645bba0296500090c0105401088c0888014e40084009ee43c6594f96460304860082800804210000086004480191ede62c35270ee000008010200210060232801094081100000000000000000000000000000000000000000000000000000000000000000000000000000003d09fb9d6ef82e5d2000841800204808
  | 1, 1 => 0x74fb69cd394ba5ba6944c09a72044a54d2898114e40894888400026180112051480404c3002242a210000886004480492898124240814a92113024848000952422604109000122000000800000000412010120000810a985110029c811281008000080002040a0100000000040804000000000000000a000841800204808
  | 1, 2 => 0x74a368753942b532e946d0fa72856a75c3eca6f4e57ed66ba7db4de9ca5dadd70a328353942b5122100006860046805808ca0c42502444a040841800214a09b4a6e64dbba22d6f694dcc9b77445adcd2898134e40894a9bff73e6ddcf96d737a6e64dbb822d2e69f4c39a723e4b55d3ede73cf52f9ee9a5138279e813395
  | 1, 3 => 0x70a328353942b512e146506a72856a250f6426e0017e526a06c8cdd0225eb4d40810830004294120100006000042805000420c00102404b851941a9ca15a89b4a6e645bba22d666944c09a72044a54ce9a9836ee08b439a5138079e81339530a220053902250221000008600448048088800424000408040000000010201
  | 1, 4 => 0x70a338373d42f712e1f6536a72976b25d28da0d4e50ad4cb87d94de9ca5dacd70a328353942b512e146506a72856a25420420d0c10ad049851101a9c811a8170a328353942b5122100006860046805828ca0c4250a544b851941a9ca15a8970a328353942b512c846f0661a81a665808ca0c425024448000001800000801
  | 1, 5 => 0x1efffdffb77ff7bffd3fffffeffafffffa53f73addf15ebb90848674b2a23c47c846d0e212c122e5d28da1f4e50ad4ef853d71addf15eab70a328353942b512efffff7f7fbfff7dcffebef6ef7ef6789c2431a594b1e0373a7ae35bbc2bd16e1f6536a72bf6b25c29eb8d6ef0af45ba7dbcdf9ea5fbdd
  | 1, 6 => 0x70a328353942b5120000000000000001000420c001024045a137322ddd014b28004860082a0084400000000000000004f721e32ca7cb23018243004140040200580180001d0080c8f6f3161a938770000040081001080202c84c00024c048000000000000000000000000000000000000000000000000000000000000000
  | 1, 7 => 0xc5851ca441d42a8d8f6d39292bb037031610721007402a06002020200a0010085801c8401d00881800809080280050200001010050000062c20e4200e80540c004048400000281800808080000040200001010000000062c20e4200e805408580180401d008010b00310803a01102000000100500000400000020000000
  | 1, 8 => 0x8d80188401f048af8f6d3eaf2bb6361316527e1017642e2c6c84de382fda4c6c7b69b9495d91b890b2136080bb2120200000c100504002400841820204808485909b0405d909178fdcf9bf77a53da31731f230af423b1e3d30e6bc8e90d41fdcc7ccf29f2cac1eb98f91853a115873610731c07c92a363dbce5a6aee1dc
  | 1, 9 => 0x8d801b8401f148a11000070802c2814220000c10058500a42c84dc202ec84d488108384042941a9002106080812024200000c100004009e7d30e6bc8f92d51cd841cc701f24aa7944c09af22c4a5462000111c058900963d30e4a48e80d53ca2604d7902252a5844c0829200024433610721007c12a9e7d30e6bc8f92d5
  | 1, 10 => 0x1880007470163402d9f6d3f292bf2b75f28da1f5e50ad4eb611b438a4a048994cd949f8405f94baf1f6536af2bf6b25236426e1017e526bc7d94debcafdacd5bdd8fbcf2dfbc9e97b2137080bf2935636426f1c17ed26b67dbcdda6afebdd48d919ba445fd69ad9f6d37292bf2b75236426e1017e526a4408418202b4a09
  | 1, 11 => 0x6c23687149409132900210e080812024300101c1000040896113038a48008910800007040001002f9f6d3faf2bf6b75336527e1017e52ea46c84fc202fca4d0cd841f8401f14aa110000e0802c2805336527e1017e52ea62ca4fc202ec85d4c01487040409032f9f6d3faf2bf6b75636427f1c17ed269e51303ebc8b1a95
  | 1, 12 => 0x6c2368714954913218b083f0803a2154200001c10050400b63db4fca4aec8dd7ca3687d7942b53af946d0eaf2856a64f28981f5e408d4a8c40003a38011a016ca368794942953ad846d0f292812275b1eda7c5257646cbe51b43abca15a997c2368757940b132d8f6f3f69a93a775b08de1cd35034ccb63db4fca4a4c8dd
  | 1, 13 => 0x3ca2607579163522310000f8e02c6814720101f1c058d0aac6c84fa382fda4978a328757956b5127944c0eaf22c6a44636007f1c07cd228c40003a380b1a016cfb69f9495f95baf9f6d3faf2bf6b75b3eda7e5257e56eb651b438a4ab4a9948d909f8405f949a110000e0802c2805f3eda7f5e57ed6eb63db4fca4aec8dd
  | 1, 14 => 0x7cfb69fd795fb5baf9f6d3faf2bf6b75f3eda7f5e57ed6ebe7db4febcafdadd7cfb69fd795fb5baf946d0faf2ad6a75f28da1d5e55ad4cae6ca4fe382fda5d7cfb69fd795fb5bab1b213f8e0bf6935620421d1c15ad049e7d30febc8f9ad51cd841fc701f34aa390080e8e02c6844636007f1c07cd229e51303ebc8b1a95
  | 1, 15 => 0x7fffeffdfbdfbdbeffffdffbf7bf7b7c6f721ff3ca7cf238dc2433a794b1e037ffb69fd795fb5baffffdffbf7bf7b7dffffbff7ef7ef6fbe7db4febcafdadd7cfb69fd795fb5baf9ffdffbf7bf7b7df3ede7fdf57fdeebe7dbcffbeaffbdd7cfb79ff7d5ff7baf9f6f3fefabfef75f3ede7fdf57fdeebe7db4febcafdadd
  | 2, 0 => 0x7cfb69fd795fb5baf9f6d3faf2bf6b77ffffbff7effef7ffe7ffffffffffffffcffeffdfbffbdfff9ffdffbf7ff7bfef29b99d7eed8f59cc42433a795b1e23fcfb69fd797fb5fbf84fdcebf7c172efb08da1c5258245cfe7ff7fefdffdefffcffeffdfbffbdfef9f6d3faf2bf6b75f3eda7f5e57ed6ebfffffffffefffdf
  | 2, 1 => 0x80000004014000010000000800000002160060100740207e7ff7fefdffdeff7fffeffdfbdfbdbef9f6f3fefabfef75f3eda7f5e57ed6ebe7db4febcafdadd78a328757956b512310000e8e02c6805f3eda7f5e57ed6ebe51b43abca15a996c23687149409132f9f6d3faf2bf6b75e3eca6f5e57ed66a46c84dc202fca4d
  | 2, 2 => 0x6c2378334d40d3309002106080812020200000c10000400242c84d8202ec848485909b0405d909097b2137080bf2931216466e911774a6242c84d8202ec84808000030401410009002106080812021216426c10176424462e63e0615e84720c5841c8401d00a816b90f11853a11183161462910750aa042c00c0200e8040
  | 2, 3 => 0x58d909b4705fb490b0bb1f69e5bb7129b1ede6ed35774ee242c8cd9222ee948687b29b1495d9190d8f6d36292bb2361216426e10176426242c84d8202ec848480108304054901090b2136080bb2120216006c10074420242c84d8202ec848080000304014100090b2136080bb2121216426c10176424242c84d8202ec848
  | 2, 4 => 0x48d909b8405f949a91b2137080bf2935f3eda7f5e57ed6ea42c84d8202ec848ffffeffdfbffbdfdf8fffffffffbf7fbf1ffbfd7eff6e7d4c02433a795a1c22ec2368714960917098b293f080bb217321763ec30bf66353c3d94dabcaed8c87fffffbfffdfffbcb7bb1f79e5bf79386e1218d3ca58f0125aec7d8616ecc4a
  | 2, 5 => 0x7cfb79bf7d5ff7baf1f6536af2bf6b24620000d1c058d00b4119418a4a0488948d909b0405f9493f9ffdffbf7ff7bfdffffbff7ef7ef6fbe7dbcffbeaffbdd7cfb69fd795fb5baf9f6d3faf2bf6b75636427d1c17ed248c40003a380b1a017cfb69fd795fb5bad8f6d3e292bb2365b08da1c5250244cbe7db4febcafdadd
  | 2, 6 => 0x8704d64286a04a6506092c950d40949a1c1319220a8021b41824320415004228700504a042042690800a094084084d210014108108109840000020001000200700504a0400422906092c050d4094880c004028100108201800000000000000000100204004201f9ffdfebf7ff7bedf3eda7f5e57ed6ebdffd7defdefdecf
  | 2, 7 => 0x9384960eb6a26e4d4e4dec171f4096da0c12580a1a81291418243004150042280001002042042400600200408008402dc9bd93efe81adb43826b2543502536b726f64fbfa06b6d2fb9af9d6d7eddda1d735f2a1af52bb4bc26b275b513736e77fffcb8fe9cbfd0eb9af950d5295da9c9bd92e3e812db43826b2543502536
  | 2, 8 => 0x300100a0400420a0100201408048c140000400810010808000000000000001b7a6f64fbfa26f6f2f09ac9d6d44dcdede9b9936ee88b5bc9c2432259511623a726f64b8fa04b6f6944e09e7a44ced69089c10c34810d8c3c26b254351273737a2704f3d02672a0700201408048c16dc9bd91efe81ad943826b2543502536
  | 2, 9 => 0x242270430d0043220f00a09408048c56ce9ad81efe89bd1c1c24b054351272733a2300f3d02670a27b92f1d6d3edd1c0f604628107d1a289c24b075b41370767fb798b0d4bc7ba87b2331408978d349e89c02c34091ca81c008050201230503801002040246020700201408048c140e000020000810281c0000000010201
  | 2, 10 => 0xa4226041092001630000008000400086de9bd93efe89bdbc3c26b25435127378384964a86a24e4f0f09ac950d449cde0e1219020a88311c3c02825021123358704d64a86a04a6f0800a084084084c4de89c13cf4099ca89c008271a01330537a2604d3902252a27000088600448049e89c12c34091ca9a5138279e813395
  | 2, 11 => 0xa722704b0d20436b6944e09e7a44ced6d289c11cf4899d8da5130269c9112b590800044302224434944e0961a448ed69089c12c34810dad3937b21c7d025b3b4a270473d226763684dec8f7f40d6cf91ede72c35a70fef211bc2186b061b9a422704b0d20436b4844e0861a4086c6000041081081090c200282102102131
  | 2, 12 => 0x93849646b6a26e47674d4c8b77445a8ede9b9916ee88b59c9c243265951162793848644b2a22c474f4dec971f449edede89c13cf4899dad3d13825869123b5a7a270430d2247630700209408448c960e0001000088110dbd37b27dfd137b7a726f64b8fa04b6f4e4dec871f4096ce1c13592a1a8129bc182432041500423
  | 2, 13 => 0xb7a6f64fbfa26f6f6f4dec9f7f44dedede9bd93efe89bdbdbd37b23dfd137b39784d64eb6a26e6f6f4dec9f7f44dede4e12593ada89b93c9c24b235b513723b7a6f64fbfa26f6f2f09ac9d6d44dcde5e13591ada89b99c9c24b275b513727b7a6e64dbba22d6f6f4dcc8b77445ace4e121932ca88b13cbc2632659511637
  | 2, 14 => 0x93848644b2b62c476ffdef9f7f7edfdedffbdf3efefdbfbdbff7be7dfdfb7f7b7a6f64fbfa26f6f6f4dec9f7f44dedede9bd93efe89bdbfbffffe7dff5f7fff7a7fe4fbfe2ef7fefffff9f7fd7dffedffbdf3efeadbfbfbffffe7dff5f7ffb7a6f64fbfa26f6fef4ffc9f7fc5defede9bd93efe89bdbdbff7be7dfd5b7f7
  | 2, 15 => 0xf7ffffcfbfebefff6f4dec9f7f44dedede9bd93efe89bdbdbd37322ddd116b393848644b2a22c476f4dec9f7f44deded09bd91efe81ad9d2113821869021b1b7a6f64fbfa26f6f6f4dec9f7f44dedede9bd93efe89bdbdbd37b27dfd137b7f7ffffcfbfffefff6ffdef9f7f7edfdede9bd93efed9bdbc9ee43e6595f9667
  | 3, 0 => 0xf7a7fe7fbfe2ff7fefffffff7fffffffdffffffeffafffffbd3ff3fdff17fbfb7a6f67fbfa27f6fe74f5ceb77c57aae4e1219d2ca88f11fbd3ff3fdff17fbff4a378773d62f773c846f0e61ac1a6e7de9ff9feff8bfdfb9d19c1f9ea17b8d4381183a0442d61bef4ffcff7fc5fefede9bd93efe89bdbdbff7be7dfdfb7f7
  | 3, 1 => 0x8304960286a04a4506092c050d4094880f604628107d1a221ac8cc50224e14c0300100204004200060000000000000000004008100108041824b01435025228704d64286a04a650e09ac950d4094da0d725e2a1af52b343ae6bc54354a5768304960286a04a4506090c010540108a0000400810810900180080102002100
  | 3, 2 => 0xc35d9f8286e9cad5c64f7c071fc196aa9c9bd80e3e812d941ae4bc54354a5668304960286a04a4506092c050d40948a0c12580a1a8129141824b01435025228304960286a04a4506090c010540108a0c004008108109041824b01435025228304960286a04a45c846f0061ac186e20000400810810904000000000100020
  | 3, 3 => 0xc3059e3286e0da556ffdef9f7f7edfdbddffff3effa7aff5b937b23dfd035b293048644b2a028454844e0861a4086c21c13592a1a8129b41824b0143502522b326b607bfa06b45efffff1f7fffdffa4f725e3adafdbb349c24302595b1622835c978286bd4ac527092c0d6d44dc8a4c12581ada81a9173bfffc5c7f4e5fe
  | 3, 4 => 0xe02338330d60d352870230640885ac26de9bd93efe89bdbdbff7be7dfdfb7f7f7ffffcfbfebefff6f4dec9f7f44dedede9bd93efe89bdbc9c24b235b51372393848644b2a22c476f4dec9f7f44dede9c9bd90e3e812d9d2113821869021b1b7a6f64fbfa26f6f07092c150d449c9c0e0040281009182dbd37b27dfd137b7
  | 3, 5 => 0x8f5cd7cac6bd4aed1e09ac958d6894da3d731f230af423b45824320615a04228f04d64ac6a04a6d18b0a394887a85d230014109108109847ae6be5635ea5760f5851ca441d42a816b02314883a8513de9ff9deff8bfddfbd3ff3fdff17fbff3ffbfbfbfffffdfefffff7f7fd7ffffce9ef8deff8bfd5c9c2431a59511e23
  | 3, 6 => 0xbfa6f64fffa26f6f58f4e3969a7a87d6b089c10d34810d8dfff7be7ffdfb7f70fd851ca441f46aa17b02314883e8d17fffffffffffffffcfc26b3f7b5b3f37ffffeffdfbffbdff37090ce9e56c788fbc9ff9ef3f836dffe7dbcffbebffbfdec2378734d60d3739fbbbff58dffbdfdffede7fdf57fdeea5ec8cdd222feb4d
  | 3, 7 => 0x7ffb69fd795fb5ba370000e8e02c6805be8de1ed350b5cebe7dbcffbeaffbdd6c2378734d40d33297b2337488bfad342e0040e91059582a5ec84dc202fca4d0b80003040161402970230748885ac35236466e9117f5a6a4008c1922206909bffef7cfffbf6fef7f4dec9fff6cdede7f731f33cafcb3bcdc24322795b1623
  | 3, 8 => 0xec2378734d60d3735844e0e69a40a6c7b08da1c5258245cc400003820100821ffffffffffffffffffffffffffffffff3f777feb1bff7bfffffffffffffffffbfa6f67fffb67f6fb7bb1ff9e5ff79be6e1219d3cad8f11ffd3ff3ffff17fbfecfb79fb4d7fd7fbd846f0e69ac1a6e5ffede7fdf57fdee8dc0083f3a0b3b05
  | 3, 9 => 0xffffeffdfbffbdff37090ce9e56c788fffffffffffffffffffdbcffbebffbfdeffb79fb4d7fd7fbffffffffffffffffffffffffffffffff7bffffde7feedffffa7fe7fffe2ff7f7f4decffff44fedffe9fb9d7ef8af5dcdc2433a79511e23fcfb79ff7d7ff7fb7944e0eefa6ceec7f3eda7f5e5fed7ecc40003a381b1a21
  | 3, 10 => 0x800000040000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe9ff9ffffdbfdfffffffffffffffffffa7fe77fff6ff77fffffffffffffffffffffffffffffffedeecfff7b7fff6fbffef7ffffbf7feffffffffffffffffe7f735ffbdafdfbbdfd37b3fffdb3fb7
  | 3, 11 => 0x8b5c978ac6bd4acc16b02314883a85106f725e3bda7dba305ec08c5220fa3440b5c978ac69d4a8cdef6f3169abb87712d64662911770a607ac28c5220ea1540b58118a441d428816002004882884002c004029105108205ac00c4200e80440b0000004014000016002014880084102160462910750a20400080122002100
  | 3, 12 => 0x8f5cd7cac6bd4aed16b92f958d7a959a3c13592b1ad129b45824320615a04228f5851ca443d42e91e09ac958d4094da30014109108109807ac28e5220ea1540b5811ca441d42881eb08390803a01502c000101005000007ac28e5220ea1540c5851ca441d42a81800a084880084403d61472910750aa45ae4bc1635ea562
  | 3, 13 => 0x8c5841c8403d00e910000080806800823161472910f50ba46002825221021348f04d642c6a04a6518b0a384887a85c23013590b1a81299763dbce5a6b4e1fcec2378434d60c37118b0a394885285d230014109108109844000821221021208c0050424420426118008080804000c220000101008001047ae6be5635ea576
  | 3, 14 => 0x8b5c87c8c2bd08cd16090c818568108a3d735f2b1af52bb47ac28e5221ea1748f5851ca443d42e91e00a084886884c22d60472910f50b245800020201a00208f5cd7cac6bd4aed1e09ac958d4094da3c13590b1a8129947826b25635025368b048640c2a008451e00a094884084d23161472910f50ba46002821221a2130
  | 3, 15 => 0x8f04d642c6b44a651eb9af958d7a95da3d735f2b1af52bb45ae4be5635ea5668b049642c6b44a451eb9af958d7a95da3c13592b1ad129b47826b21635a25328b04964ac6b44a4d1eb98f91857a11da3c1319030ad021945ae43e4615e84668f04c648c2b4086d16092c858d68948a2d721f030af423147826320615a0432
  | 4, 0 => 0x9fdcd7cef6bf6eed1eb9af958d7a95da3d735f2b1af52bb4fae6be77b5eb576ef7fffcbcffdcbfddeffff979ffb97fb3d777f2b1bf72bf57bf7be5e7dea5f6ef7fffcbcffdcbfd1eb9af958d7a95db3d777f2b1bf72bf57bf7be5e7dea5f68f5cd7cac6bd4aed1eb9af958d7a95da3c13592b1ad129b47ae6be5635ea576
  | 4, 1 => 0xbf26e645fbb4296536090c89e568508abdfbdf2f3ef52fb5e137b23ffd035b2ac2270434d2043617efdef9fff7ad7dafdfbdf3ffef5afb47ae6be5635ea5768f5cd7cac6bd4aedffffff9fffffdffa7f735f3bdafdbbb4fee6be77b5fb7769bdc87ccf2bf2ccd37090c89e56c588a3f735f2b1afd3bb4fee6be77b5fb776
  | 4, 2 => 0xcf5ddffac6fddafd1eb9aff58d7ab5db2d763fc30bf663545824338615a0c22cf5ddffac6fddafd98b2b3e488fba5e3300561c9118349c67aeeffd637eed7e4b5919ba445dd29896b2337488bba5333d777feb1bf76bf47ae6be5635ea576bffef7cfffbf6fedfeffff9ffffbd7fafdfbdf3ffef5afb4fae6be77b5eb576
  | 4, 3 => 0x9fdcd7cef6bf6eeddeffff979ffb97fa3d735f2b1af52bb47ae6be5635ea5768b049642c6b44a4516090c818568108a3d735f2b1af52bb47826b21635025328c005042442042611eb9af958d7a95da2d725e2b1af52b305ac08c5220ea1448f5cd7cac6bd4aedfefffffffffbf7fb7f777ffbdbfffbf77bffffde7feedfe
  | 4, 4 => 0x9b848644f2b62c475efdef979f7a97def289c13df4899dad6113821a69021b18fdcd7cac6bf4eee7ff4e39efa3ecf542f604629107d1a2ffbffffbfffefdfacf5ddffac6fddafdb7bb3f7dedfffdbbbdfffeef3ff76ff65aecfd9637eed6a8b048630c2b418459002306488c1a4a12d6466c911774a45fbf7be7ffdeb5f6
  | 4, 5 => 0x1bd811fe741f768afff6d3faf2bf6b746e0001d1c058d00b7bdbcfda6aee9dd7cfb79ff7d5ff7bad846f0e69a81a6652f6466e9117f5a685ec08dd220fab454bd909b8405f949a17000060802c28052d6466e911774a6a46c8cdd222feb4d480118324440d2137ffdef9fff7edfde7f735f3bdafdbbbdfd37326fddb16b7
  | 4, 6 => 0x9880007470363443d846f0e69ac1a6e6300141c91081498f611b438a4b048b98800007040201043ffffffffffffffff3f777feb1bff7bfc7ee6bfd635faf77cbdd8ff8c2ff9cdf17090ce1856c388f3d777feb1bf76bfe66cacfd223feb7dcc0158724460d273fffffffffffffffffffffffffffffffbffdbcffbeaffbdd
  | 4, 7 => 0xbfa6f67fffb67f6fffffdffbf7ff7bfe6e1219d3cad8f11f7fffffde7ffeffffffb79ff7d7ff7fbdff6f3f69affaff7ffffffffffffffff7bffffde7feedff8f5cd7fac6bd5aefde4fdce397e932ee2c1219c30ad0611ffffffffffffffffffa7fe7fffe2ff7ff9f6f3fefaffeff6720141d9d0d9d98fe7db4febcbfdafd
  | 4, 8 => 0xb80100a4402460a1000200488008407ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4ffcefffedfeef7f777ffbdbfffbfffffffffffffffffdbdd9ffef6fffedf7ffdefffff7effde7f735ffbdafdfbbffffffffffffffff
  | 4, 9 => 0x8f80504a4422466b1800a084884084c6fffbdf3ffefdbfbdfff7be7ffdfb7f79bdc97cef6bf6ecf7f4dec9fff6cdede6e121913cad8b11d7bd38e5a69ea1f5bfa6f64fffa26f6f5844e0869a4086c4ffe9c73df47d9ea85ec08c5220fa3450bd8118a441f468a17002014882c8c142e000001005810085ac08c5220ea145
  | 4, 10 => 0xbffef7cfffbf6fef7f4dec9fff44dede7e13591bda89b99dfd37b27ffd137b79b848644f2a22c4779f4e39efa7ecfd6b089c10d34810d8c600282122102131ac2270434d2043631000008080400086fffbdf3ffefdbfbc7ee6be5635fa7778fdcd7cac6bf4eef17092c958d6c9c9e2e1219030ad8311c7ae6be5635ea577
  | 4, 11 => 0xbffef7cfffbf6fef37b92f9ded7edd9efffbdf3ffefdbfbcfee6be77b5fb777bffef7cfffbf6fef7f4dec9fff6cdedefffb9f37eefcb7bcdc24322795b1623affef7cbcfbf4fef7ffdef9fff7edfdebfe9c72d34fd1fadfff7be7ffdfb7f7af7ef7cbcfbd4bef1eb9af958d7a95debc9bd90f3ed12d9c5824320615a0423
  | 4, 12 => 0xffffffffffffffffffffffffffffffff3f777feb1bff7bffffffffffffffffffffffffffffffffefff6f3fefabfef752f6466e9117f5a6dfff7be7ffdfb7f7bffef7cfffbf6fef7ffdef9fff7edfdfffffff3fffffbffdfff7be7ffdfb7f7bffef7cfffbf6fef7f4dec9fff6cdedefe9bd91ffed9bd9cfee6be77b5fb777
  | 4, 13 => 0x800003040001003fffffffffffffffefffbdffffefdffbffffffffffffffff9fdcd7fef6bf7eeffffffffffffffffefe9bd9fffed9fdbfffff7fefdffdeff9b848674f2b63c47ffffffffffffffffffffffffffffffff7bffffde7feedffffffffffffffffffff4ffcffffc5fefff3ede7fdf5ffdfef611bc39a6b069b9
  | 4, 14 => 0x48d919ba445fd69a9102306488adac25236426e1017e52684400018200b0a01485919ba445dd29a910230748885ac352c0460c91103484a42c8cd9222ee949488118324442d612d8f6f3769a93a775b08de0cd35034cca42c8cdd2224e94d480118324440d212100020648800a404200040c91001480a400841820204809
  | 4, 15 => 0x4bd909b0405f94929702106080ad28242f6006e1007c52285c00018200b0a014bd919ba445fd69a97b2337488bfad352d6466e911774a6a5808c19222a69090b5811ba441d528a16000060802820052f6466e9117f5a6a5c08c1d22216b0d4b8118324442d612170020748804ac142e0000c10008500a5808c1d2220690d
  | 5, 0 => 0x4b81183a4456d61a97b2337488bfad352e0460c9115b58485ec08dd220fab454bd919ba445fd69a17b02374883ead142e0040c91059580a5ec8cdd222feb4d0b80103a4416560a17002064882cac042e0040e91059582a5ec84dc202fca4d4b8108304056941217b00370803e29142e0000e1005850285c00819220b2b01
  | 5, 1 => 0x4bdd9fbac6dfde9eb7bb3f7dedbffd3d6f6466f9d17fda6a5eecfdd636fef4f4bd919ba445fd69ab7b2337ce8bfed35bfede6ed357f5eeb7fdbcdda6afebdd4fd959ba445fd6badff6f3769abfaf75bfede6ed357f5eea5ec8cdd222feb4d4bd919ba445fd69ad7f673769abfaf352f6466e9117f5a6a5ec8cdd222feb4d
  | 5, 2 => 0x7bfb39bf7d5ff79ab7b2337ce8bfed35ee8ca0d5e55ad448dc0001a380b1a016bfb39bb4d5fd79af146706efa85ee25a08ce0cd35034c4bdfd9cdfbeaffbcd7bfb39bf7d5ff79a97b2337488bfad352f6466e9117f5a6bfffffdfffefffdf5bdd9fbef6dffe9eb7bb3f7dedbffd3c6f721ef3ca7cf238dc2431a794b1e03
  | 5, 3 => 0xcbdd9fbac6ffdedef7f6737efabfef356f767efbdb7ffa7b7fdbcdda6afebdd4bd919ba445fd69a97b2337488bfad352f6426c1017e52485c00018200b0a014bd919ba445fd69a90b2336488bba525200460c91103484a5ec8cdd222feb4d4bd919ba445fd69a97b2337488bfad35effefeffff7ffe7bffdbcdfbeaffbdd
  | 5, 4 => 0x7ca3787f7d42f73ad846f0e69a81a6653f6567e9117f5aefdffdfdbffffffebcbdd9fbac6ffdedff7ff7f7fffffffbf6f767efbdbfffb7f7ffffdde7ffefffcbdd9fbac6ffdedf97bb3f758dffbdbe2e1258cb1ad9791c5c24318615b0e23cbd919ba447fd6db960b3c658dc1b4af200460c91183494e5eecfdd637fef6f
  | 5, 5 => 0x480118724440d212d846d0e292812264200001c10000400bffdbcffbeaffbdd4fd959fa445fd6ba97b233f488bfad343f6107e1007c52a85c00038200b0a014fd959fa445fd6ba98b2b3f488bba575300561c9110348cbffdbcffbeaffbdd5bd919fe745ff69a7f44c0faf22c6a546e0001d1c058d00b7fdbcfda6afebdd
  | 5, 6 => 0x1b80007470163402dff6f3f69abfaf75ffede7fdf57fdeeb7fdbcfda6afebdd4bd919fa445fd69adf46d0e292ad2a642e0001c10058500bffdbcffbeaffbdd6f7b79fb4d5dd3bafff6f3fefabfef75fe8de1fdf50bdcebe7dbcffbeaffbdd588118767456f612f9f6d3faf2bf6b74620001d1c058d00b611bc39a6a06999
  | 5, 7 => 0x7ffb79ff7d5ff7bafff6f3fefabfef75ffffffffff7ffefbffdbcffbeaffbdd7ffb79ff7d5ff7bafff6f3fefabfef75ffede7fdf57fdeebfd1bc3bbeab7b995fd959fe745ff6bafff6f3fefabfef756f6467f9d17fda6bffdbcffbeaffbdd1fd851fe741f76aafff6f3fefabfef74fe89c1fdf459dcabffdb4febcafdadd
  | 5, 8 => 0xdb859e76f6e2fe577f4decffff44fede6e1219d3ca88f11fe7dbcffbebffbfdec2378734d60d373900230e488c1a4a6b089c1cd34814d8c400003820100821ffffffffffffffff9fbbbff58dffbdff2f767feb1bff7b7c7c26b3d635b2f378b848670c2b61c479fb2b3f488ffadf73c1779eb1b8369fe600ac3922306939
  | 5, 9 => 0xbffef7ffffbf7fef3fb9affded7efddffffffffffffffffdfd37b3fffdb3fb7ffffeffdfbffbdff37090ce9e56c788fbfffffef3fff7fffffdbcffbebffbfdeffb79fb4d7fd7fb97b233f488ffadb6be89c1cd34d95d8c5c00038201b0a21ffffffffffffffffdefffff79ffbb7fffffffffffffffffffd3ff3ffff17fbf
  | 5, 10 => 0xfcfb79ff7d7ff7fbd846f0e69ac1a6e7fffffffffffffffffffffffffffffffcfdddffac6ffdeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd3ff3ffffb7fbfffa7fe77fff6ff77bfbbbffdedfffdfffffffffffffffffedeecfff7b7fff6f
  | 5, 11 => 0xc80118724460d2531800a0e48840a4c6200001c10080410ffffffffffffffffffffffffffffffffffffffffffffffff6f767ffbdbfffb7ffffffffffffffffbfa6f67fffb67f6fffffdffbf7ff7bfe6e1219d3cad8f11fffffffffffffffffffb79ff7d7ff7fbdff6f3f69affaff7fffffffffffffffffd3ff3ffff17fbf
  | 5, 12 => 0x8b848670c2b61c479fbbbff58dffbdff3f6567e911ff5bee7ecacfd223feb7dcbd919fa447fd6db1f00a0e4886cacc62e0001c100d8510e7eeeffd637fef7fcfdddffac6ffdeff9ebbbff58dfbb5ff2c1679cb1bd3695c7ae6bfd635ead778b048670c2b418479f0bbcf58dc5bcff336567e911ff5bee600ac3922306939
  | 5, 13 => 0xcfdddffac6ffdeff9fbbbff58dffbdff7f777ffbdbfffbff7fffffde7ffefffcfdddffac6ffdeff9fbbbff58dffbdff3f777feb1bff7bfe7c2ef39637b6f3bcfdddffac6ffdeff9fbbbff58dffbdff2f767feb1bff7b7c7ee6bfd635faf77cfdddffac6ffdeff1fb9aff58d7ebdde3e1359eb1ad979be7eee7fc617fce7f
  | 5, 14 => 0xffffffffffffffffbfbbbffdedfffdfffffffffffffffffedeecfff7b7fff6fffffffffffffffff3fb9affded7efddfffffbff7effef7fcdc2433a795b1e23effffffbcfffdffffff6f3fefaffeff7bfede7ed35ff5feffffffffffffffffef7ffffbcffddbfff9f6f3fefaffeff7b08de1cd35834dcffffffffffffffff
  | 5, 15 => 0xffffffffffffffffffffffffffffffff7f777ffbdbfffbfffffffffffffffffdbdd9ffef6fffedf7ffdefffff7effde7f735ffbdafdfbbdfd37b3fffdb3fb79b848674f2b63c47dffffff79fffbfffffffffffffffffff7fdbcfda6bfebfdffffffffffffffffdefffff79ffbb7fffe9ff9ffff8bfdff611bc39a6b069b9
  | 6, 0 => 0xec2378734d60d3731800a0e48840a4c6200041c91081490f611bc39a6b069b9ac2270734d205363100020e48840a486300141c91081498f611b438a4b048b9c801087040609053180080e0804020c6b08981c52480458c400083922102921c801087040609053d04650e292c122a6b08981c52480458c400003820100821
  | 6, 1 => 0xec2378734d60d373f846f0eefac1e6e7b1ede7ed35a74fef63dbcfda6b4e9fdec7b79fb4d69d3fbd846f0f69ac1a6f7b1ede7ed35a74fef611bc39a6b069b9ec7b79f34d69d3f3d846f0e69ac1a6e7b08de1cd35834dce600ac3922306939ec2378734d60d373d846f0e69ac1a6e7200461c91183494d6113839a69029b1
  | 6, 2 => 0xf8a328757962b553310000e8e0446887b28de1cd358b5dcfe51bc3bbeb17bb9fca378777d62f773d846f0e69ac1a6e7b08de1cd35834dcfe3ffffffff4fdfffc27fe77ffe0fb77f84ffcefffc1f6eef09b99d7ee80e59cc02433a79501c23ec27fe73cfe0db77f84ffcefffc1f6eff08de1ddf583cdcf613ff39e7f06dbb
  | 6, 3 => 0xef27fe73cfe0db77f9f6f3eefaffefe7f1ffffdffff7efdf63dbcfda6bee9fdec7b79f34d7dd3f3d846f0e69ae9a6e7216427c101f6434c4000038201a0821ec7b79f34d7dd3f3d8f6f3e69afba7e7b1ede7cd35f74fcf611bc39a6b069b9fca7fe77ffe2ff77f9f6f3fefad7eff7f28de1ddf58bddcfe51bc3bbeb17bb9
  | 6, 4 => 0xfca3787f7d62f77bf946f0eefac5eee6f28981f5e488d5acc40003a38111a21eca3787b4d62d77bd846f0f69ac1a6f7bdffffcf3ff76fdffd3ff3bfff17fbbff27fe77ffe0fb77defffff79fd3b7ffbc9ff9cf3f836ddf793ff39e7f06dbb8b049672c6a05a4716090ce18540308fbc8de1cd35834dcf793ff39e7f06dbb
  | 6, 5 => 0xfcfb79ff7d7ff7fb7944e0fefa6ceed7f3eda7f5e5fed7ecc40003a381b1a21ecfb79fb4d7fd7fbf9f6f3fefaffeff7b3ede7ed35ff5fef651bc39a6bb6bb9c8d909f8407f94db110000e0806c2887f3ede7fdf5ffdfef63dbcfda6bee9fdec2378734d74d37318b083f0807a21d6200001c100d0410f63dbcfda6bee9fd
  | 6, 6 => 0x8f04d67ac6a05a6f16090ce18540308fbc8de1ed35834defe7dbcffbebffbfdfcfb79ff7d7ff7fbf9fffffffffffffff3ede7fdf5ffdfefe7dbcffbebffbfdfcfb79ff7d7ff7fbf9f6f3fefaffeff7f28de1fdf5dbddefe51bc3bbebb7bb9fcfb79ff7d7ff7fbb1b233fce8ffedb7f3ede7fdf5ffdfece6c28ff3a1fbb75
  | 6, 7 => 0xdb859e7ef6e2fe5f7f4decffff44fede7e1359fbda89f9bffd3ff3ffff17fbfbfa6f67fffa27f6fff4fdcfbf7c57afe6e1219d3ca88f11f7d3ff3de7f16fbfffa3787f7d62f77bdf46f0f69ac5aef7be8de1cd358b5dcc5c0083d22112b258b80007040221443ff4ffcffffc5feffbc9ff9ef3f836dff793ff39e7f06dbb
  | 6, 8 => 0xfffffffffffffffffff6f3fefaffeff7bfede7ed35ff5feffffffffffffffffffffffffffffffffdefffff79ffbb7fffe9ff9ffff8bfdfffd3ff3ffff17fbfffa7fe7fffe2ff7fffffffffffd7fffffe9ff9ffff8bfdfffd3ff3ffff17fbfffa7fe7fffe2ff7fff4ffcffffc5fefffe9ff9dfff8bfddffd3ff3ffff17fbf
  | 6, 9 => 0xef7feff9cbfd99ff16090ce18568308fbdffffef3ff76fff7bdbcfda6bee9fdef7b79fb4d7dd3fbde46f0e69ae9a6e62d6047e910f54b2c5800038201a0821ffffffffffffffffff4ffcffffedfefffffffffffffffffffd3ff3bfffb7fbbffffffffffffffff7f4decffff6cfedfffffbff7effef7fcdc2433a795b1e23
  | 6, 10 => 0xffffffffffffffffdefffff79ffbb7ffbdffffef3ff76ffffbffffffffefdffef7ffffbcffddbffdefffff79ffbb7ffbdffffef3ff76fff793ff3de7fa6dbfef7ffffbcffddbffde4ffce79fe9b6ef3d777feb1bf76bfe5aecffd637eed6faf7ef7fbcfbd5befdefffff79ffbb7fe3d735feb1af56bbd7937b3de7da2db7
  | 6, 11 => 0xbfa6f67fffb67f6f37090ce9e56c788fbfffffef3fff7ffffffffffffffffffeffb79fb4d7fd7fbfffffffffffffffffffffffffffffffffffffffffffffffffa7fe77fff6ff77fffffffffffffffe7f735ffbdafdfbbfffff7fefdffdeff9b848674f2b63c47dffffff79fffbfffffede7fdf5ffdfef7fdbcfda6bfebfd
  | 6, 12 => 0xefa378734d76d7739fb2b3f488ffadf7bfede7ed35ff5fef7fdbcfda6bfebfdcbd919fa447fd6db1fb0a3f4887eadd6be89c1ed34d95daf7fdb4fca4bfcafd8b80007040361443fffffffffffffffffffffffffffffffffffffffffffffffffa7fe7ffff6ff7fff4ffcefffedfeeefffbdffffefdffbcfee6bff7b5fbf77
  | 6, 13 => 0xfffb79ff7d7ff7fbff46f0eefaedeee7ffede7fdf5ffdfeedec8cff3a3ffb6dfffb69fd797fb5fb370000e8e06c6887bfede7ed35ff5fefffdbcffbebffbfdeffffffbcfffdfffdff6f3f69affaff7ffede7fdf5ffdfef7fdbcfda6bfebfdeffb79fb4d7fd7fbdff6f3f69affaff7be8de1ed35db5def7fdbcfda6bfebfd
  | 6, 14 => 0xcfdddffac6ffdeff97bb3ff58dffbdbe3f735feb1afd7bbc5c24338615b0e23fffffffffffffffffffffffffffffffffffffffffffffffffd3ff3ffffb7fbfffa7fe77fff6ff77ffffffffffffffff6f767ffbdbfffb7dfd37b3fffdb3fb79b848674f2b63c47dffffff79fffbfffffede7fdf5ffdfefffdbcffbebffbfd
  | 6, 15 => 0xbba6a675fbb63d4737b90ff9e57e799e6f721ff3cafcf33cdee43fe795f9e679b84867cf2b63c4f37b90ff9e57e799e6e1219d3cad8f11cdee43fa795f9e639b848674f2b63c4737090ce9e56c788ffffffffffffffffffffffffffffffffeffffffbcfffdfffdffffff79fffbfffbfffffef3fff7fff7d3ff39e7fb6fbb
  | 7, 0 => 0xfbffaffdfbffbddff74f5cebf7ed7aafee9eb9d7efdaf55edc2c73a797b5e2bbba6a675fbb63d47f74f5cebf7ed7aae6e1219d3cad8f11edc2c73a797b5e2bbffee7fdfbbf3def7f4dccebf76c7acefe9b99d7eed8f59cfc2633a795b1e33bfa6e675fbb63d677f4dccebf76c7ace6e1219d3cad8f11cdc2433a795b1e23
  | 7, 1 => 0x9bdc97fef6bf7ecf37092ceded6cfc8e6e1259dbdad9f91cdc24b3b7b5b3f239b849676f6b67e4737092ceded6cfc8feffebfd7effef75fffff7fafdffdefbdbdd8ffcf2ffbcdfb7bb1fe9e5ff79af6e1639d3cbdaf15edeec7fa797fde6b9bdc87f4f2bf3cc7b7bb1fe9e5ff79ae6e1219d3cad8f11ffd3f73afdfb5ebb
  | 7, 2 => 0xffa7ee75fbf6bd77bfbb9ff9e5ff79ffffffbff7effef7fedeec7fe797fde6fdb858e74f2f6bc577ffdcffbf77e7bde7f731ff3cafcf3bcfc2633a795b1e339bdc87fcf2bf3ccf7f4dccfbf76c7adefe9b99d7eed8f59cdc2433e795b1e279f84c67cf2b63c6fb7bb3fededfffdafee9ef9dfffdbfd5dfd37b3bffdb3fb3
  | 7, 3 => 0x9f84d67ef6b67e6f7f4decffff6cfede6e1259fbdad9f93cdc24b3b7b5b3f23bfa6f67fffb67f6f3f09acfded6cfcde7e1359dbdad9f99cdc24b3f7b5b3f27ffffeffdfbffbdffffffdffbf7ff7bffffffbff7effef7ffffff7fefdffdeffffffeffdfbffbdffffffdffbf7ff7bffffffbff7effef7fffd3f73efdfb5ebf
  | 7, 4 => 0xffa7fe77fff6ff77fffffffffffffffffffffffffffffffedeecfff7b7fff6fbffef7ffffbf7feffffffffffffffffe7f735ffbdafdfbbdfd37b3fffdb3fb7ffa7fe7ffff6ff7f7f4decffff6cfedefffbdffffefdffbdfd37b3fffdb3fb7bfa6f67fffb67f6f7f4decffff6cfedefe9bd9fffed9fdbdfd37b3bffdb3fb3
  | 7, 5 => 0x9fdcd7fef6bf7eefbfbbbffdedfffdfefffbdffffefdffbcfee6bff7b5fbf779fdcd7fef6bf7eef3fb9affded7efdde7e1359fbdad9f9bcfee6bff7b5fbf779f84d676f6b67e673fb9affded7efdde7f735ffbdafdfbbcdee4bff7b5fbf679b849676f6b67e47fffffffffffffffffe9ff9ffffdbfdfffffffffffffffff
  | 7, 6 => 0xffffffffffffffff7ffdefffff7effdefffbdffffefdffbdfd37b3fffdb3fb7bfa6f677ffb67f673fb9affded7efddefffbdffffefdffbcdee4bff7b5fbf67fffffffffffffffffffffffffffffffffffffffffffffffffd3ff3bfffb7fbbdfdddffef6fffeffffffffffffffffff6f767ffbdbfffb7dfff7bffffdfbff7
  | 7, 7 => 0xdfdddffef6fffefffffffffffffffffffffffffffffffffffffffffffffffffffa7fe77fff6ff77bfbbbffdedfffdfffffffffffffffffedeecfff7b7fff6fdbdd9ffef6fffedff7ff7fffffffffbf6f767ffbdbfffb7edeecfff7b7fff6fdbdd9ffef6fffedfb70b3cfdededfcbf6f767ffbdbfffb7edc2cf3b7b7b7f2b
  | 7, 8 => 0xffa7fe77fff6ff77ffffffefffffffeffe9ff9dfffdbfddffd3ff3bfffb7fbbffa7fe77fff6ff77fffffffffffffffffffffffffffffffefeeefff7b7fff7fdfdddffef6fffeffbfbbbffdedfffdff7e1779dbdbdbf9dfffffffffffffffffffffffffffffffffffffffffffffffffe9ff9ffffdbfdfffd3ff3bfffb7fbb
  | 7, 9 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4ffcffffedfefffe9ff9ffffdbfdfffd3ff3ffffb7fbffffffffffffffffffffffffffffffffffffffffffffffffffd3ff3ffffb7fbf
  | _, _ => 0

private def cutRight (i : Nat) : Nat :=
  ((cutRightPages (i / 256) (i / 16 % 16)) >>>
    ((i % 16) * 63)) &&& 0x7fffffffffffffff


private def frontierCount : Nat := 5634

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

private def frontierIds (i : Nat) : List Nat :=
  let code := cutCode i
  ((List.range 6).filter (fun j => code.testBit j)) ++
    ((List.range 3).filterMap fun j =>
      let w := (code >>> (6 + 11 * j)) &&& 0x7ff
      if w == 0 then none else some (w-1))

private def frontierState (i : Nat) : List Nat := (frontierIds i).map cutWire

private def wireCount : Nat := 1952

private def memoWire (i : Nat) : Nat × Nat × Nat :=
  (cutWire i, cutLeft i, cutRight i)

private def projectionBad (i : Nat) : Bool :=
  !(memoWire i == decorated testPairs (cutWire i))

private def cachedWire (i : Nat) : Nat × Nat × Nat :=
  if i < wireCount then memoWire i else decorated testPairs (cutWire i)

private def frontierDecor (i : Nat) : List (Nat × Nat × Nat) :=
  (frontierIds i).map cachedWire


private def lookup (ws : List Nat) : Bool :=
  let h := stateHash ws
  let bucket := h >>> 24
  let i := hashSearch h 7 (cutStart bucket) (cutStart (bucket+1))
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

private def cutLeaf (dws : List (Nat × Nat × Nat)) : Bool :=
  coversD (maskP testPairs.length) 6 dws && !(lookup (dws.map Prod.fst))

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
private theorem projectionChunk0 : ∀ i, 0 ≤ i → i < 64 → projectionBad i = false :=
  checkRange 0 64 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem projectionChunk1 : ∀ i, 64 ≤ i → i < 128 → projectionBad i = false :=
  checkRange 64 128 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem projectionChunk2 : ∀ i, 128 ≤ i → i < 192 → projectionBad i = false :=
  checkRange 128 192 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem projectionChunk3 : ∀ i, 192 ≤ i → i < 256 → projectionBad i = false :=
  checkRange 192 256 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem projectionChunk4 : ∀ i, 256 ≤ i → i < 320 → projectionBad i = false :=
  checkRange 256 320 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem projectionChunk5 : ∀ i, 320 ≤ i → i < 384 → projectionBad i = false :=
  checkRange 320 384 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem projectionChunk6 : ∀ i, 384 ≤ i → i < 448 → projectionBad i = false :=
  checkRange 384 448 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem projectionChunk7 : ∀ i, 448 ≤ i → i < 512 → projectionBad i = false :=
  checkRange 448 512 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem projectionChunk8 : ∀ i, 512 ≤ i → i < 576 → projectionBad i = false :=
  checkRange 512 576 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem projectionChunk9 : ∀ i, 576 ≤ i → i < 640 → projectionBad i = false :=
  checkRange 576 640 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem projectionChunk10 : ∀ i, 640 ≤ i → i < 704 → projectionBad i = false :=
  checkRange 640 704 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem projectionChunk11 : ∀ i, 704 ≤ i → i < 768 → projectionBad i = false :=
  checkRange 704 768 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem projectionChunk12 : ∀ i, 768 ≤ i → i < 832 → projectionBad i = false :=
  checkRange 768 832 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem projectionChunk13 : ∀ i, 832 ≤ i → i < 896 → projectionBad i = false :=
  checkRange 832 896 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem projectionChunk14 : ∀ i, 896 ≤ i → i < 960 → projectionBad i = false :=
  checkRange 896 960 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem projectionChunk15 : ∀ i, 960 ≤ i → i < 1024 → projectionBad i = false :=
  checkRange 960 1024 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem projectionChunk16 : ∀ i, 1024 ≤ i → i < 1088 → projectionBad i = false :=
  checkRange 1024 1088 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem projectionChunk17 : ∀ i, 1088 ≤ i → i < 1152 → projectionBad i = false :=
  checkRange 1088 1152 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem projectionChunk18 : ∀ i, 1152 ≤ i → i < 1216 → projectionBad i = false :=
  checkRange 1152 1216 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem projectionChunk19 : ∀ i, 1216 ≤ i → i < 1280 → projectionBad i = false :=
  checkRange 1216 1280 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem projectionChunk20 : ∀ i, 1280 ≤ i → i < 1344 → projectionBad i = false :=
  checkRange 1280 1344 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem projectionChunk21 : ∀ i, 1344 ≤ i → i < 1408 → projectionBad i = false :=
  checkRange 1344 1408 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem projectionChunk22 : ∀ i, 1408 ≤ i → i < 1472 → projectionBad i = false :=
  checkRange 1408 1472 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem projectionChunk23 : ∀ i, 1472 ≤ i → i < 1536 → projectionBad i = false :=
  checkRange 1472 1536 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem projectionChunk24 : ∀ i, 1536 ≤ i → i < 1600 → projectionBad i = false :=
  checkRange 1536 1600 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem projectionChunk25 : ∀ i, 1600 ≤ i → i < 1664 → projectionBad i = false :=
  checkRange 1600 1664 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem projectionChunk26 : ∀ i, 1664 ≤ i → i < 1728 → projectionBad i = false :=
  checkRange 1664 1728 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem projectionChunk27 : ∀ i, 1728 ≤ i → i < 1792 → projectionBad i = false :=
  checkRange 1728 1792 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem projectionChunk28 : ∀ i, 1792 ≤ i → i < 1856 → projectionBad i = false :=
  checkRange 1792 1856 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem projectionChunk29 : ∀ i, 1856 ≤ i → i < 1920 → projectionBad i = false :=
  checkRange 1856 1920 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem projectionChunk30 : ∀ i, 1920 ≤ i → i < 1952 → projectionBad i = false :=
  checkRange 1920 1952 (by decide +kernel)

private theorem projectionOK : ∀ i < wireCount, projectionBad i = false := by
  intro i hi
  exact (joinRange (joinRange (joinRange (joinRange projectionChunk0 (joinRange projectionChunk1 projectionChunk2)) (joinRange (joinRange projectionChunk3 projectionChunk4) (joinRange projectionChunk5 projectionChunk6))) (joinRange (joinRange (joinRange projectionChunk7 projectionChunk8) (joinRange projectionChunk9 projectionChunk10)) (joinRange (joinRange projectionChunk11 projectionChunk12) (joinRange projectionChunk13 projectionChunk14)))) (joinRange (joinRange (joinRange (joinRange projectionChunk15 projectionChunk16) (joinRange projectionChunk17 projectionChunk18)) (joinRange (joinRange projectionChunk19 projectionChunk20) (joinRange projectionChunk21 projectionChunk22))) (joinRange (joinRange (joinRange projectionChunk23 projectionChunk24) (joinRange projectionChunk25 projectionChunk26)) (joinRange (joinRange projectionChunk27 projectionChunk28) (joinRange projectionChunk29 projectionChunk30))))) i (Nat.zero_le _) hi

private theorem cachedWire_eq (i : Nat) :
    cachedWire i = decorated testPairs (cutWire i) := by
  unfold cachedWire
  split
  · rename_i hi
    apply beq_iff_eq.mp
    exact Bool.eq_true_of_not_eq_false' (projectionOK i hi)
  · rfl

private theorem frontierDecor_eq (i : Nat) :
    frontierDecor i = (frontierState i).map (decorated testPairs) := by
  simp [frontierDecor, frontierState, List.map_map, Function.comp_def, cachedWire_eq]

private noncomputable def certify (i : Nat) : Bool :=
  fastLive dom_63 (targetTable &&& dom_63) (maskP testPairs.length) 6
    (frontierDecor i)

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
  have ht : lookup ws = true := Bool.eq_true_of_not_eq_false h
  obtain ⟨i, hi, perm⟩ := lookup_sound ws ht
  have actual := liveSearch_complete (by decide +kernel) testPairs pairCorrect 6 (frontierState i) (Run.perm perm run)
  have eq : fastLive dom_63 (targetTable &&& dom_63) (maskP testPairs.length) 6 (frontierDecor i) =
      liveSearch dom_63 (targetTable &&& dom_63) (maskP testPairs.length) 6
        ((frontierState i).map (decorated testPairs)) :=
    (fastLive_eq _ _ _ _ _).trans (congrArg _ (frontierDecor_eq i))
  have htrue : certify i = true := eq.trans actual
  exact Bool.false_ne_true ((hcert i hi).symm.trans htrue)

private theorem prefixNoRun (hcert : ∀ i < frontierCount, certify i = false)
    (search : prefixSearch dom_63 (maskP testPairs.length) 6 cutLeaf 3
      (inputWires.map (decorated testPairs)) = false) :
    ¬ RunD dom_63 (targetTable &&& dom_63) 9 inputWires := by
  intro run
  have ht := prefixComplete (by decide +kernel) testPairs pairCorrect cutLeaf (cutLeafSound hcert)
    3 inputWires run
  exact Bool.false_ne_true (search.symm.trans ht)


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
  ⟨.and, [0, 2]⟩,
  ⟨.or, [6, 4]⟩,
  ⟨.and, [0, 4]⟩,
  ⟨.or, [8, 5]⟩,
  ⟨.and, [1, 2]⟩,
  ⟨.or, [0, 10]⟩,
  ⟨.and, [1, 9]⟩,
  ⟨.and, [3, 7]⟩,
  ⟨.or, [12, 13]⟩,
  ⟨.and, [11, 14]⟩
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
private theorem certChunk176 : ∀ j, 5632 ≤ j → j < 5634 → certify j = false :=
  checkRange 5632 5634 (by decide +kernel)

private theorem frontierOK : ∀ i < frontierCount, certify i = false := by
  intro i hi
  exact (joinRange (joinRange (joinRange (joinRange (joinRange (joinRange (joinRange certChunk0 certChunk1) (joinRange certChunk2 (joinRange certChunk3 certChunk4))) (joinRange (joinRange certChunk5 (joinRange certChunk6 certChunk7)) (joinRange certChunk8 (joinRange certChunk9 certChunk10)))) (joinRange (joinRange (joinRange certChunk11 certChunk12) (joinRange certChunk13 (joinRange certChunk14 certChunk15))) (joinRange (joinRange certChunk16 (joinRange certChunk17 certChunk18)) (joinRange certChunk19 (joinRange certChunk20 certChunk21))))) (joinRange (joinRange (joinRange (joinRange certChunk22 certChunk23) (joinRange certChunk24 (joinRange certChunk25 certChunk26))) (joinRange (joinRange certChunk27 (joinRange certChunk28 certChunk29)) (joinRange certChunk30 (joinRange certChunk31 certChunk32)))) (joinRange (joinRange (joinRange certChunk33 certChunk34) (joinRange certChunk35 (joinRange certChunk36 certChunk37))) (joinRange (joinRange certChunk38 (joinRange certChunk39 certChunk40)) (joinRange certChunk41 (joinRange certChunk42 certChunk43)))))) (joinRange (joinRange (joinRange (joinRange (joinRange certChunk44 certChunk45) (joinRange certChunk46 (joinRange certChunk47 certChunk48))) (joinRange (joinRange certChunk49 (joinRange certChunk50 certChunk51)) (joinRange certChunk52 (joinRange certChunk53 certChunk54)))) (joinRange (joinRange (joinRange certChunk55 certChunk56) (joinRange certChunk57 (joinRange certChunk58 certChunk59))) (joinRange (joinRange certChunk60 (joinRange certChunk61 certChunk62)) (joinRange certChunk63 (joinRange certChunk64 certChunk65))))) (joinRange (joinRange (joinRange (joinRange certChunk66 certChunk67) (joinRange certChunk68 (joinRange certChunk69 certChunk70))) (joinRange (joinRange certChunk71 (joinRange certChunk72 certChunk73)) (joinRange certChunk74 (joinRange certChunk75 certChunk76)))) (joinRange (joinRange (joinRange certChunk77 certChunk78) (joinRange certChunk79 (joinRange certChunk80 certChunk81))) (joinRange (joinRange certChunk82 (joinRange certChunk83 certChunk84)) (joinRange certChunk85 (joinRange certChunk86 certChunk87))))))) (joinRange (joinRange (joinRange (joinRange (joinRange (joinRange certChunk88 certChunk89) (joinRange certChunk90 (joinRange certChunk91 certChunk92))) (joinRange (joinRange certChunk93 (joinRange certChunk94 certChunk95)) (joinRange certChunk96 (joinRange certChunk97 certChunk98)))) (joinRange (joinRange (joinRange certChunk99 certChunk100) (joinRange certChunk101 (joinRange certChunk102 certChunk103))) (joinRange (joinRange certChunk104 (joinRange certChunk105 certChunk106)) (joinRange certChunk107 (joinRange certChunk108 certChunk109))))) (joinRange (joinRange (joinRange (joinRange certChunk110 certChunk111) (joinRange certChunk112 (joinRange certChunk113 certChunk114))) (joinRange (joinRange certChunk115 (joinRange certChunk116 certChunk117)) (joinRange certChunk118 (joinRange certChunk119 certChunk120)))) (joinRange (joinRange (joinRange certChunk121 certChunk122) (joinRange certChunk123 (joinRange certChunk124 certChunk125))) (joinRange (joinRange certChunk126 (joinRange certChunk127 certChunk128)) (joinRange certChunk129 (joinRange certChunk130 certChunk131)))))) (joinRange (joinRange (joinRange (joinRange (joinRange certChunk132 certChunk133) (joinRange certChunk134 (joinRange certChunk135 certChunk136))) (joinRange (joinRange certChunk137 (joinRange certChunk138 certChunk139)) (joinRange certChunk140 (joinRange certChunk141 certChunk142)))) (joinRange (joinRange (joinRange certChunk143 certChunk144) (joinRange certChunk145 (joinRange certChunk146 certChunk147))) (joinRange (joinRange certChunk148 (joinRange certChunk149 certChunk150)) (joinRange certChunk151 (joinRange certChunk152 certChunk153))))) (joinRange (joinRange (joinRange (joinRange certChunk154 certChunk155) (joinRange certChunk156 (joinRange certChunk157 certChunk158))) (joinRange (joinRange certChunk159 (joinRange certChunk160 certChunk161)) (joinRange certChunk162 (joinRange certChunk163 certChunk164)))) (joinRange (joinRange (joinRange certChunk165 (joinRange certChunk166 certChunk167)) (joinRange certChunk168 (joinRange certChunk169 certChunk170))) (joinRange (joinRange certChunk171 (joinRange certChunk172 certChunk173)) (joinRange certChunk174 (joinRange certChunk175 certChunk176)))))))) i (Nat.zero_le _) hi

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


end PEqualNP.Outside.V_meta_77248__k10

theorem PEqualNP.Outside.V_meta_77248__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16918027949843193856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16918027949843193856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_77248__k10.upper, PEqualNP.Outside.V_meta_77248__k10.lower⟩
