import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_78049__k11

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

def dom_63 : Nat := 0xffffffff
def goal_63 : Nat := 17215267689919457920
def roots_63 : List Nat :=
  [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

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

def pairs : List (Nat × Nat) := [(8, 9), (5, 7), (17, 21), (3, 11), (3, 19), (14, 7), (26, 30), (20, 21),
  (17, 25), (14, 30), (18, 19), (5, 9), (28, 22), (28, 9), (5, 21), (3, 7),
  (17, 19), (14, 15), (26, 9), (14, 22), (14, 9), (28, 30), (5, 13), (18, 22),
  (24, 25), (3, 9), (6, 7), (6, 22), (10, 9), (12, 9), (17, 9), (20, 22),
  (24, 9), (26, 19), (26, 22)]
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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem no7 :
    liveSearch dom_63 target (maskP pairs.length) 7 inputDecor = false := by rw [← fastLive_eq]; decide +kernel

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

def clipMask : Nat := 0x7fffffffffffffff
def rawRoots : List Nat :=
  [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0,
   xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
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

def testPairs : List (Nat × Nat) := [(6, 38), (14, 46), (26, 58), (56, 57), (5, 7), (49, 53), (3, 11), (42, 58),
  (6, 7), (60, 22), (42, 46), (5, 21), (60, 9), (49, 51), (37, 45), (50, 51),
  (50, 58), (35, 38), (44, 46), (26, 22), (42, 43), (20, 21), (6, 22), (17, 9),
  (37, 38), (3, 7), (3, 19), (14, 9), (20, 22), (44, 45), (60, 58), (26, 19),
  (18, 22), (60, 38), (26, 11), (17, 25), (5, 9), (60, 53), (8, 9), (50, 38),
  (17, 19), (35, 41), (37, 53), (26, 25), (36, 38), (14, 22), (28, 25), (28, 30),
  (60, 45), (2, 22), (34, 38), (52, 38), (2, 7), (2, 19), (18, 19), (17, 21),
  (0, 9), (50, 22), (5, 23), (17, 23)]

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

namespace Projected1

def dom_63 : Nat := 0x7fffffff00000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def pairs : List (Nat × Nat) := [(56, 57), (52, 54), (35, 39), (35, 43), (37, 53), (42, 43), (60, 38), (42, 38),
  (49, 51), (50, 58), (60, 45), (37, 45), (49, 53), (44, 46), (52, 53), (42, 58),
  (50, 54), (37, 38), (49, 41), (44, 41), (56, 58), (50, 51), (35, 41), (37, 39),
  (42, 46), (44, 45), (49, 57), (35, 38), (35, 51), (37, 41), (42, 41), (50, 38),
  (52, 38), (60, 53), (60, 58)]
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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem no7 :
    liveSearch dom_63 target (maskP pairs.length) 7 inputDecor = false := by rw [← fastLive_eq]; decide +kernel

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
end Projected1

namespace Projected2

def dom_63 : Nat := 0xff00ff00ff00ff
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def pairs : List (Nat × Nat) := [(50, 51), (20, 22), (35, 39), (37, 53), (6, 38), (17, 21), (37, 39), (3, 19),
  (18, 22), (20, 21), (49, 19), (52, 38), (35, 7), (6, 7), (50, 38), (6, 22),
  (52, 21), (5, 7), (35, 19), (49, 51), (18, 19), (49, 53), (5, 21), (34, 38),
  (35, 38), (36, 38), (37, 7), (37, 38), (50, 22), (3, 7), (17, 19), (35, 51),
  (37, 21), (50, 19), (52, 22), (52, 53)]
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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem no7 :
    liveSearch dom_63 target (maskP pairs.length) 7 inputDecor = false := by rw [← fastLive_eq]; decide +kernel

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
end Projected2

namespace Projected3

def dom_63 : Nat := 0x4ccccccccccccccc
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def pairs : List (Nat × Nat) := [(42, 43), (35, 39), (50, 58), (6, 22), (26, 58), (18, 19), (42, 38), (35, 19),
  (26, 30), (14, 7), (3, 11), (6, 38), (42, 58), (50, 22), (14, 11), (50, 51),
  (14, 38), (3, 7), (3, 19), (6, 7), (14, 22), (35, 38), (26, 11), (34, 38),
  (35, 11), (42, 11), (14, 15), (14, 30), (14, 46), (26, 19), (26, 22), (26, 27),
  (35, 7), (35, 43), (35, 51), (42, 46), (50, 19), (50, 38), (50, 54)]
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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem no7 :
    liveSearch dom_63 target (maskP pairs.length) 7 inputDecor = false := by rw [← fastLive_eq]; decide +kernel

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
end Projected3

private theorem available_cost {d w : Nat} {old : List Nat} (h : Avail d old w) :
    skipCost d old w = 1 := by
  simp only [skipCost, (availB_iff _ _ _).mpr h, ite_true]

private theorem constant_unary_available {d dm a : Nat} {rest : List Nat}
    (hm : d &&& mask256 = d) (hd : d &&& dm = d) (h : IsConst d a) :
    Avail d (a :: rest) (negD dm a) := by
  apply avail_of_eq (v := negD d a)
  · rw [negD_and_sub hm hd]
    simp [negD]
  · exact Or.inl (negD_const hm h)

private theorem constant_binary_available {d dm a b : Nat} {rest : List Nat} (c : Bool)
    (hd : d &&& dm = d) (h : IsConst d a ∨ IsConst d b) :
    Avail d (a :: b :: rest) (if c then andD dm a b else orD dm a b) := by
  have hproj : (if c then andD dm a b else orD dm a b) &&& d =
      binD d (!c) a b &&& d := by
    cases c
    · simpa [binD, orD, Nat.and_assoc, Nat.and_self] using orD_and_sub hd a b
    · simpa [binD, andD, Nat.and_assoc, Nat.and_self] using andD_and_sub hd a b
  apply avail_of_eq hproj.symm
  rcases h with ha | hb
  · rcases binD_const_left (!c) ha with h0 | h1 | he
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr h1)
    · exact Or.inr ⟨b, by simp, he.symm⟩
  · rw [binD_comm]
    rcases binD_const_left (!c) hb with h0 | h1 | he
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr h1)
    · exact Or.inr ⟨a, by simp, he.symm⟩

theorem ProjectionRun.constant_forces_skip {d dm target k skips ws}
    (run : ProjectionRun d dm target k skips ws)
    (hm : d &&& mask256 = d) (hd : d &&& dm = d) (ht : ¬ IsConst d target) :
    ∀ w ∈ ws, IsConst d w → 0 < skips := by
  induction run with
  | done =>
      intro w hw hc
      rw [List.mem_singleton.mp hw] at hc
      exact (ht hc).elim
  | perm hp _ ih =>
      intro w hw hc
      exact ih w (hp.mem_iff.mpr hw) hc
  | @one k skips a rest save _ _ _ _ ih =>
      intro w hw hc
      by_cases hcost : skipCost d (a :: rest) (negD dm a) = 0
      · rcases List.mem_cons.mp hw with rfl | hw
        · have := available_cost (constant_unary_available (rest := rest) hm hd hc)
          omega
        · have contains : w ∈ negD dm a :: kept save a rest :=
            List.mem_cons_of_mem _ ((mem_kept save a w rest).mpr (Or.inr hw))
          have := ih w contains hc
          omega
      · omega
  | @two k skips a b rest c ka kb _ _ _ _ ih =>
      intro w hw hc
      let z := if c then andD dm a b else orD dm a b
      by_cases hcost : skipCost d (a :: b :: rest) z = 0
      · rcases List.mem_cons.mp hw with rfl | hw
        · have := available_cost (constant_binary_available (b := b) (rest := rest) c hd (.inl hc))
          change skipCost d (w :: b :: rest) z = 1 at this
          omega
        · rcases List.mem_cons.mp hw with rfl | hw
          · have := available_cost (constant_binary_available (a := a) (rest := rest) c hd (.inr hc))
            change skipCost d (a :: w :: rest) z = 1 at this
            omega
          · have contains : w ∈ z :: kept ka a (kept kb b rest) :=
              List.mem_cons_of_mem _ ((mem_kept ka a w _).mpr
                (Or.inr ((mem_kept kb b w rest).mpr (Or.inr hw))))
            have := ih w contains hc
            change 0 < skips + skipCost d (a :: b :: rest) z
            omega
      · change 0 < skips + skipCost d (a :: b :: rest) z
        omega

private abbrev SkipFour := Nat × Nat × Nat × Nat

private def quadAdd (a b : SkipFour) : SkipFour :=
  (a.1+b.1,a.2.1+b.2.1,a.2.2.1+b.2.2.1,a.2.2.2+b.2.2.2)
private def quadSub (a b : SkipFour) : SkipFour :=
  (a.1-b.1,a.2.1-b.2.1,a.2.2.1-b.2.2.1,a.2.2.2-b.2.2.2)
private abbrev quadLE (a b : SkipFour) : Prop :=
  a.1 ≤ b.1 ∧ a.2.1 ≤ b.2.1 ∧ a.2.2.1 ≤ b.2.2.1 ∧ a.2.2.2 ≤ b.2.2.2
private def quadCost (d e f g : Nat) (bank : List Nat) (wire : Nat) : SkipFour :=
  (skipCost d bank wire,skipCost e bank wire,skipCost f bank wire,skipCost g bank wire)

private theorem quadCost_perm {d e f g : Nat} {x y : List Nat} (p : x.Perm y) (wire : Nat) :
    quadCost d e f g x wire = quadCost d e f g y wire := by
  unfold quadCost
  simp only [skipCost_perm p wire]

private theorem quadLE_step {cost sum budget : SkipFour} (h : quadLE (quadAdd sum cost) budget) :
    quadLE cost budget ∧ quadLE sum (quadSub budget cost) := by
  simp only [quadLE, quadAdd, quadSub] at h ⊢
  omega

private inductive QuadRun (d e f g dm target : Nat) : Nat → SkipFour → List Nat → Prop where
  | done : QuadRun d e f g dm target 0 (0,0,0,0) [target]
  | perm {s skips ws zs} (p : ws.Perm zs) : QuadRun d e f g dm target s skips ws → QuadRun d e f g dm target s skips zs
  | one {s skips a r} (save : Bool)
      (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hm : negD dm a ∉ a :: r) :
      QuadRun d e f g dm target s skips (negD dm a :: kept save a r) →
      QuadRun d e f g dm target (s+1) (quadAdd skips (quadCost d e f g (a :: r) (negD dm a))) (a :: r)
  | two {s skips a b r} (conj ka kb : Bool)
      (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
      (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
      (hm : (if conj then andD dm a b else orD dm a b) ∉ a :: b :: r) :
      QuadRun d e f g dm target s skips ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b r)) →
      QuadRun d e f g dm target (s+1) (quadAdd skips (quadCost d e f g (a :: b :: r)
        (if conj then andD dm a b else orD dm a b))) (a :: b :: r)

private theorem QuadRun.left {d e f g dm target s skips ws} (run : QuadRun d e f g dm target s skips ws) :
    ProjectionRun d dm target s skips.1 ws := by
  induction run with
  | done => exact .done
  | perm p _ ih => exact ih.perm p
  | one save h0 hd hm _ ih => exact ih.one save h0 hd hm
  | two conj ka kb h0 hd hm _ ih => exact ih.two conj ka kb h0 hd hm

private theorem QuadRun.right {d e f g dm target s skips ws} (run : QuadRun d e f g dm target s skips ws) :
    ProjectionRun e dm target s skips.2.1 ws := by
  induction run with
  | done => exact .done
  | perm p _ ih => exact ih.perm p
  | one save h0 hd hm _ ih => exact ih.one save h0 hd hm
  | two conj ka kb h0 hd hm _ ih => exact ih.two conj ka kb h0 hd hm

private theorem QuadRun.third {d e f g dm target s skips ws} (run : QuadRun d e f g dm target s skips ws) :
    ProjectionRun f dm target s skips.2.2.1 ws := by
  induction run with
  | done => exact .done
  | perm p _ ih => exact ih.perm p
  | one save h0 hd hm _ ih => exact ih.one save h0 hd hm
  | two conj ka kb h0 hd hm _ ih => exact ih.two conj ka kb h0 hd hm

private theorem QuadRun.fourth {d e f g dm target s skips ws} (run : QuadRun d e f g dm target s skips ws) :
    ProjectionRun g dm target s skips.2.2.2 ws := by
  induction run with
  | done => exact .done
  | perm p _ ih => exact ih.perm p
  | one save h0 hd hm _ ih => exact ih.one save h0 hd hm
  | two conj ka kb h0 hd hm _ ih => exact ih.two conj ka kb h0 hd hm

private theorem Run.countFour {dm target s ws} (run : RunD dm target s ws) (d e f g : Nat) :
    ∃ skips, QuadRun d e f g dm target s skips ws := by
  induction run using Run.fold with
  | done => exact ⟨_, .done⟩
  | perm p _ ih => obtain ⟨_,h⟩ := ih; exact ⟨_,h.perm p⟩
  | one save h0 hd hm _ ih => obtain ⟨_,h⟩ := ih; exact ⟨_,h.one save h0 hd hm⟩
  | two conj ka kb h0 hd hm _ ih => obtain ⟨_,h⟩ := ih; exact ⟨_,h.two conj ka kb h0 hd hm⟩

def quadSearch (guard : Nat → SkipFour → List Nat → Bool) (d e f g dm target mp : Nat) : Nat → SkipFour → List (Nat × Nat × Nat) → Bool
  | 0, _, ws => ws.any fun w => w.1 == target
  | s + 1, budget, ws =>
      guard (s + 1) budget (ws.map (·.1)) && decide (ws.length ≤ s + 2) && coversD mp (s + 1) ws &&
        nextD_decor dm mp (s + 2 - ws.length) ws fun next =>
          let skips := quadCost d e f g (ws.map (·.1)) (next.headD (0, 0, 0)).1
          decide (quadLE skips budget) && quadSearch guard d e f g dm target mp s (quadSub budget skips) next

private theorem quadSearchStep {d e f g dm target s : Nat} {budget : SkipFour} {wires : List Nat}
    (hd : dm &&& mask256 = dm) (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(target &&& dm).testBit p.1 && (target &&& dm).testBit p.2) = true)
    (run : RunD dm (target &&& dm) (s + 1) wires)
    (guard : Nat → SkipFour → List Nat → Bool)
    (valid : guard (s + 1) budget wires = true)
    (nextTrue : nextD dm (s + 2 - wires.length) wires (fun next =>
      let cost := quadCost d e f g wires (next.headD 0)
      decide (quadLE cost budget) &&
        quadSearch guard d e f g dm (target &&& dm) (maskP pairs.length) s (quadSub budget cost)
          (next.map (decorated pairs))) = true) :
    quadSearch guard d e f g dm (target &&& dm) (maskP pairs.length) (s + 1) budget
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
  simp only [quadSearch, List.length_map, bank, Bool.and_eq_true]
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

def fastQuadTail (guard : Nat → SkipFour → List Nat → Bool) (d e f g dm target mp : Nat) : Nat → SkipFour → List (Nat × Nat × Nat) → Bool
  | 0, budget, ws =>
      nextD_decor dm mp (2 - ws.length) ws fun next =>
        let skips := quadCost d e f g (ws.map Prod.fst) (next.headD (0, 0, 0)).1
        decide (quadLE skips budget) && next.any (fun w => w.1 == target)
  | s + 1, budget, ws =>
      nextD_cov dm mp (s + 1) (s + 3 - ws.length) ws fun next =>
        let skips := quadCost d e f g (ws.map Prod.fst) (next.headD (0, 0, 0)).1
        decide (quadLE skips budget) && decide (next.length ≤ s + 2) &&
                guard (s + 1) (quadSub budget skips) (next.map Prod.fst) &&
          fastQuadTail guard d e f g dm target mp s (quadSub budget skips) next

def fastQuadSearch (guard : Nat → SkipFour → List Nat → Bool) (d e f g dm target mp : Nat) : Nat → SkipFour → List (Nat × Nat × Nat) → Bool
  | 0, _, ws => ws.any fun w => w.1 == target
  | s + 1, budget, ws =>
      guard (s + 1) budget (ws.map Prod.fst) && decide (ws.length ≤ s + 2) && coversD mp (s + 1) ws &&
        fastQuadTail guard d e f g dm target mp s budget ws

theorem fastQuadSearch_eq (guard : Nat → SkipFour → List Nat → Bool) (d e f g dm target mp s : Nat) (budget : SkipFour) (ws : List (Nat × Nat × Nat)) :
    fastQuadSearch guard d e f g dm target mp s budget ws = quadSearch guard d e f g dm target mp s budget ws := by
  induction s generalizing budget ws with
  | zero => rfl
  | succ s ih =>
      cases s with
      | zero => rfl
      | succ s =>
          change (guard (s + 2) budget (ws.map Prod.fst) && decide (ws.length ≤ s + 3) && coversD mp (s + 2) ws &&
            nextD_cov dm mp (s + 1) (s + 3 - ws.length) ws (fun zs =>
              let skips := quadCost d e f g (ws.map Prod.fst) (zs.headD (0, 0, 0)).1
              decide (quadLE skips budget) && decide (zs.length ≤ s + 2) &&
                guard (s + 1) (quadSub budget skips) (zs.map Prod.fst) &&
                fastQuadTail guard d e f g dm target mp s (quadSub budget skips) zs)) =
            (guard (s + 2) budget (ws.map Prod.fst) && decide (ws.length ≤ s + 3) && coversD mp (s + 2) ws &&
              nextD_decor dm mp (s + 3 - ws.length) ws (fun zs =>
                let skips := quadCost d e f g (ws.map Prod.fst) (zs.headD (0, 0, 0)).1
                decide (quadLE skips budget) && quadSearch guard d e f g dm target mp (s + 1) (quadSub budget skips) zs))
          rw [nextD_cov_eq]
          congr 2
          funext zs
          dsimp only
          rw [← ih]
          simp only [fastQuadSearch, Bool.and_assoc, Bool.and_left_comm]

private theorem quadSearch_complete {d e f g dm target : Nat}
    (hd : dm &&& mask256 = dm) (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(target &&& dm).testBit p.1 && (target &&& dm).testBit p.2) = true)
    (guard : Nat → SkipFour → List Nat → Bool)
    (guardGood : ∀ {s skips budget ws},
      QuadRun d e f g dm (target &&& dm) s skips ws → quadLE skips budget → guard s budget ws = true)
    {s skips ws} (h : QuadRun d e f g dm (target &&& dm) s skips ws) :
    ∀ {ys budget}, ws.Perm ys → quadLE skips budget →
      quadSearch guard d e f g dm (target &&& dm) (maskP pairs.length) s budget
        (ys.map (decorated pairs)) = true := by
  induction h with
  | done =>
    intro ys budget p _
    rw [List.perm_singleton.mp p.symm]
    simp [quadSearch, decorated]
  | perm p _ ih => exact fun q hb => ih (p.trans q) hb
  | @one s skips a r save h0 hdm hm tail ih =>
    intro ys budget p fits
    obtain ⟨next, hperm, head, hnext⟩ := unaryMove p h0 hdm hm tail.left.toRun
    have step := quadLE_step fits
    rw [quadCost_perm p] at step
    have recur := ih hperm step.2
    have current := QuadRun.perm p (QuadRun.one save h0 hdm hm tail)
    apply quadSearchStep hd pairs hpairs current.left.toRun guard (guardGood current fits)
    apply hnext
    change (decide (quadLE (quadCost d e f g ys (next.headD 0)) budget) && _) = true
    rw [head]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨step.1,recur⟩
  | @two s skips a b r conj ka kb h0 hdm hm tail ih =>
    intro ys budget p fits
    obtain ⟨next, hperm, head, hnext⟩ := binaryMove p h0 hdm hm tail.left.toRun
    have step := quadLE_step fits
    rw [quadCost_perm p] at step
    have recur := ih hperm step.2
    have current := QuadRun.perm p (QuadRun.two conj ka kb h0 hdm hm tail)
    apply quadSearchStep hd pairs hpairs current.left.toRun guard (guardGood current fits)
    apply hnext
    change (decide (quadLE (quadCost d e f g ys (next.headD 0)) budget) && _) = true
    rw [head]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨step.1,recur⟩

private theorem projectedBinConst {d dm a b : Nat} (conj : Bool) (sub : d &&& dm = d)
    (ha : IsConst d a) (hb : IsConst d b) :
    IsConst d (if conj then andD dm a b else orD dm a b) := by
  have project : (if conj then andD dm a b else orD dm a b) &&& d = binD d (!conj) a b &&& d := by
    cases conj
    · simpa [binD,orD,Nat.and_assoc,Nat.and_self] using orD_and_sub sub a b
    · simpa [binD,andD,Nat.and_assoc,Nat.and_self] using andD_and_sub sub a b
  unfold IsConst
  rw [project]
  rcases binD_const_left (!conj) ha with hh | hh | hh
  · exact Or.inl hh
  · exact Or.inr hh
  · rw [hh]
    exact hb

private theorem ProjectionRun.constCount_le {d dm target k skips ws}
    (run : ProjectionRun d dm target k skips ws)
    (masked : d &&& mask256 = d) (sub : d &&& dm = d) (hnc : ¬ IsConst d target) :
    ws.countP (isConstB d) ≤ skips := by
  induction run with
  | done =>
    have hfalse : isConstB d target = false := by
      cases h : isConstB d target
      · rfl
      · exact (hnc ((isConstB_iff _ _).mp h)).elim
    simp [hfalse]
  | perm p _ ih => rwa [← p.countP_eq]
  | @one k skips a r save _ _ _ _ ih =>
    by_cases ha : isConstB d a = true
    · have hc := available_cost (constant_unary_available (rest := r) masked sub ((isConstB_iff _ _).mp ha))
      cases save <;> simp [kept,List.countP_cons,ha,hc] at ih ⊢ <;> omega
    · have hfalse := Bool.eq_false_iff.mpr ha
      cases save <;> simp [kept,List.countP_cons,hfalse] at ih ⊢ <;> omega
  | @two k skips a b r conj ka kb _ _ _ _ ih =>
    let z := if conj then andD dm a b else orD dm a b
    have costA (h : isConstB d a = true) : skipCost d (a :: b :: r) z = 1 :=
      available_cost (constant_binary_available (b:=b) (rest:=r) conj sub (.inl ((isConstB_iff _ _).mp h)))
    have costB (h : isConstB d b = true) : skipCost d (a :: b :: r) z = 1 :=
      available_cost (constant_binary_available (a:=a) (rest:=r) conj sub (.inr ((isConstB_iff _ _).mp h)))
    have hz (ha : isConstB d a = true) (hb : isConstB d b = true) : isConstB d z = true :=
      (isConstB_iff _ _).mpr (projectedBinConst conj sub ((isConstB_iff _ _).mp ha) ((isConstB_iff _ _).mp hb))
    change List.countP (isConstB d) (a :: b :: r) ≤ skips + skipCost d (a :: b :: r) z
    change List.countP (isConstB d) (z :: kept ka a (kept kb b r)) ≤ skips at ih
    cases ha : isConstB d a <;> cases hb : isConstB d b
    · cases ka <;> cases kb <;> simp [kept,List.countP_cons,ha,hb] at ih ⊢ <;> omega
    · have cost := costB hb
      cases ka <;> cases kb <;> simp [kept,List.countP_cons,ha,hb,cost] at ih ⊢ <;> omega
    · have cost := costA ha
      cases ka <;> cases kb <;> simp [kept,List.countP_cons,ha,hb,cost] at ih ⊢ <;> omega
    · have cost := costA ha
      have result := hz ha hb
      cases ka <;> cases kb <;> simp [kept,List.countP_cons,ha,hb,cost,result] at ih ⊢ <;> omega

private theorem projectionBound1 : Lower Projected1.dom_63 Projected1.roots_63
    (goal_63 &&& clipMask) 8 := by
  intro p bank reach available
  exact Projected1.noCircuit p bank reach (avail_of_eq (by decide) available)

private theorem projectionInputs1 : ∀ w ∈ clipRoots,
    Avail Projected1.dom_63 Projected1.roots_63 w := by
  have checks : clipRoots.all (fun w => availB Projected1.dom_63
      Projected1.roots_63 w) = true := by decide +kernel
  intro w hw
  exact (availB_iff _ _ _).mp (List.all_eq_true.mp checks w hw)

private theorem projectionBound2 : Lower Projected2.dom_63 Projected2.roots_63
    (goal_63 &&& clipMask) 8 := by
  intro p bank reach available
  exact Projected2.noCircuit p bank reach (avail_of_eq (by decide) available)

private theorem projectionInputs2 : ∀ w ∈ clipRoots,
    Avail Projected2.dom_63 Projected2.roots_63 w := by
  have checks : clipRoots.all (fun w => availB Projected2.dom_63
      Projected2.roots_63 w) = true := by decide +kernel
  intro w hw
  exact (availB_iff _ _ _).mp (List.all_eq_true.mp checks w hw)

private theorem projectionBound3 : Lower Projected3.dom_63 Projected3.roots_63
    (goal_63 &&& clipMask) 8 := by
  intro p bank reach available
  exact Projected3.noCircuit p bank reach (avail_of_eq (by decide) available)

private theorem projectionInputs3 : ∀ w ∈ clipRoots,
    Avail Projected3.dom_63 Projected3.roots_63 w := by
  have checks : clipRoots.all (fun w => availB Projected3.dom_63
      Projected3.roots_63 w) = true := by decide +kernel
  intro w hw
  exact (availB_iff _ _ _).mp (List.all_eq_true.mp checks w hw)

private def countGuard (_ : Nat) (budget : SkipFour) (ws : List Nat) : Bool :=
  decide (ws.countP (isConstB dom_63) ≤ budget.1) &&
    decide (ws.countP (isConstB Projected1.dom_63) ≤ budget.2.1) &&
    decide (ws.countP (isConstB Projected2.dom_63) ≤ budget.2.2.1) &&
    decide (ws.countP (isConstB Projected3.dom_63) ≤ budget.2.2.2)

private theorem countGuard_ok {s skips budget ws}
    (run : QuadRun dom_63 Projected1.dom_63 Projected2.dom_63 Projected3.dom_63 clipMask (goal_63 &&& clipMask) s skips ws)
    (fits : quadLE skips budget) : countGuard s budget ws = true := by
  have h0 := run.left.constCount_le (by decide) (by decide) (by unfold IsConst; decide)
  have h1 := run.right.constCount_le (by decide) (by decide) (by unfold IsConst; decide)
  have h2 := run.third.constCount_le (by decide) (by decide) (by unfold IsConst; decide)
  have h3 := run.fourth.constCount_le (by decide) (by decide) (by unfold IsConst; decide)
  simp only [countGuard, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨h0.trans fits.1, h1.trans fits.2.1⟩, h2.trans fits.2.2.1⟩, h3.trans fits.2.2.2⟩

theorem weightedLowerBound
    (replayGuard : Nat → SkipFour → List Nat → Bool)
    (replayGuard_ok : ∀ {s skips budget ws},
      QuadRun dom_63 Projected1.dom_63 Projected2.dom_63 Projected3.dom_63 clipMask (goal_63 &&& clipMask) s skips ws →
      quadLE skips budget → replayGuard s budget ws = true)
    (exhausted : ∀ k, 8 ≤ k → k ≤ 10 →
      quadSearch replayGuard dom_63 Projected1.dom_63 Projected2.dom_63 Projected3.dom_63 clipMask (goal_63 &&& clipMask)
        (maskP testPairs.length) k (k - 8, k - 8, k - 8, k - 8) searchRoots = false) :
    Lower clipMask rawRoots goal_63 11 := by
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
    obtain ⟨skips, projected⟩ := Run.countFour run' dom_63 Projected1.dom_63 Projected2.dom_63 Projected3.dom_63
    have first := projected.left.skipBound (by decide) (by decide) clippedCofactor clipRootsAvailable
    have second := projected.right.skipBound (by decide) (by decide) projectionBound1 projectionInputs1
    have third := projected.third.skipBound (by decide) (by decide) projectionBound2 projectionInputs2
    have fourth := projected.fourth.skipBound (by decide) (by decide) projectionBound3 projectionInputs3
    have fits : quadLE skips (k - 8, k - 8, k - 8, k - 8) := by
      change skips.1 ≤ k - 8 ∧ skips.2.1 ≤ k - 8 ∧ skips.2.2.1 ≤ k - 8 ∧ skips.2.2.2 ≤ k - 8
      omega
    have actual := quadSearch_complete (by decide) testPairs clipPairCorrect replayGuard
      (@replayGuard_ok) projected (List.Perm.refl _) fits
    change quadSearch replayGuard dom_63 Projected1.dom_63 Projected2.dom_63 Projected3.dom_63 clipMask (goal_63 &&& clipMask)
      (maskP testPairs.length) k (k - 8, k - 8, k - 8, k - 8) searchRoots = true at actual
    rw [exhausted k (by omega) (by omega)] at actual
    exact nomatch actual
  · have actual := unorientedCov_ok (by decide) testPairs clipPairCorrect run'
    rw [clipProperExcluded zs (List.mem_sublists.mpr sub) full] at actual
    exact nomatch actual
private def witness : Circuit := ⟨[
  ⟨.and, [2, 4]⟩,
  ⟨.or, [3, 6]⟩,
  ⟨.and, [0, 7]⟩,
  ⟨.or, [2, 4]⟩,
  ⟨.and, [1, 9]⟩,
  ⟨.or, [2, 3]⟩,
  ⟨.and, [5, 11]⟩,
  ⟨.or, [6, 12]⟩,
  ⟨.or, [0, 13]⟩,
  ⟨.or, [8, 10]⟩,
  ⟨.and, [14, 15]⟩
], 16⟩

set_option maxHeartbeats 5000000 in
theorem upper : HasCircuitSize 6 targetFunction 11 :=
  ⟨witness, by simp [FanInTwo, witness], by decide, by decide +kernel⟩

theorem lowerFromReplay
    (replayGuard : Nat → SkipFour → List Nat → Bool)
    (replayGuard_ok : ∀ {s skips budget ws},
      QuadRun dom_63 Projected1.dom_63 Projected2.dom_63 Projected3.dom_63 clipMask (goal_63 &&& clipMask) s skips ws →
      quadLE skips budget → replayGuard s budget ws = true)

    (exhausted : ∀ k, 8 ≤ k → k ≤ 10 →
      quadSearch replayGuard dom_63 Projected1.dom_63 Projected2.dom_63 Projected3.dom_63 clipMask (goal_63 &&& clipMask)
        (maskP testPairs.length) k (k - 8, k - 8, k - 8, k - 8) searchRoots = false) :
    ∀ t, HasCircuitSize 6 targetFunction t → 11 ≤ t :=
  lower_to_circuit6 targetFunction goal_63 11 clipTableCorrect
    (by unfold IsConst; decide) (weightedLowerBound replayGuard replayGuard_ok exhausted)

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

set_option maxRecDepth 10000 in
private def quadWirePages : Nat → Nat → Nat
  | 0, 0 => 0x1fe000001fe000003c0000003c0000006600000066000000c0000000c00000015400000154000002800000028000000440000004400000055000000550000001e0000001e00000003fffffffffffffff800000007fff0000ffff0000fe01fe01fe01fe01c3c3c3c3c3c3c3c26666666666666662aaaaaaaaaaaaaaa
  | 0, 1 => 0x1555400015554000282800002828000044440000444400008080000080800000eeee0000eeee00017d7c00017d7c0002aaa80002aaa8000505000005050000088880000888800010100000101000001f9f80001f9f80000f0f00000f0f000018180000181800002828000028280000404000004040000050500000505
  | 0, 2 => 0x1ffffe001ffffe003c03fc003c03fc007800780078007800f0000000f0000001800180018001800280028002800280028002800280028000ffff0000ffff0001ffe00001ffe00003fea80003fea80007d7d00007d7d0000f0f00000f0f00001dddc0001555400033331111333300006666000066660000c0c00000c0c0
  | 0, 3 => 0x1540154015401540202020202020200040400040404000008000008080000000ee00ee00ee00ee01c3c3c001c3c3c002f802f802f802f8055ffff0055ffff00aa01fe00aa01fe015401540154015402a8000002a80000050005000500050008800880088008800fc00fd55fd55fc01f801f801f801f803300ff003300ff
  | 0, 4 => 0xa0bfffe0a0bfffe1417fffc0002aaa8282ffff8000000005055555050555550a0aaaaa0000000014143c3c14143c3c28282828282828285050000050500000809999800000000101111100000000020202020202020203030f0f03030f0f01fe01fe01fe01fe03fc02a803fc02a807f8000007f800000f000f000f000f0
  | 0, 5 => 0x14140000141400002223fffe2223fffc44466664444666608888888888888881111111101000000222220022222200044440404444404008880000888800001101110111011100220000022200000040404040404040408080000080800000e0ffffe000000001c1ddddc000000003838383838383838700ff000700ff00
  | 0, 6 => 0x1e0154001e0154003c01fc003c01fc007077777050555550c8ccccc88888888191999980000000032323232323232306067fff800000000c0ccccc0c0ccccc181999981011111030333330000000006062626000000000c0c0c0c4c4c4c4c181818181818181830300000303000005055555050555550a0a0a0a0a0a0a0a
  | 0, 7 => 0x1e1efefe000000003c3d7d7c3c3d7d7c787afaf850505050f0f5f5f000000001e1e1ffe1e1e1ffe3c3c3c3c3c3c3c3c7878780078787800f0f0a0a0f0f0a0a1e1e00001e1e00003c283c283c283c287807ff8000000000f00ffc00f00ffc01e01fe011e01fe003c03fc003c03fc007807f80050055000f00af000f00af00
  | 0, 8 => 0x2222aaaa2222aaaa44444445555555547c7ffffc44444440f8fffff000000001f1f1f1f1f1f1f1e3dfc00003dfc00007afffff800000000f5f0f5f0f5f0f5f1e1ffffe1e1ffffe3c3ffffc282aaaa8787ffff850500000f0fffff080888881e1ffffe000141403c3ffffc00000000787f878000000000f0fcfcf00000000
  | 0, 9 => 0x5401555554015554a2a28282a2a28281454000054540000222aaaaa222aaaaa44455554444555548283fffe8283fffd05078785050787820a0aaaaa0a0aaaa4141414141414140828280028282800105040405050404020a00000a0a000003e3ebebe000000005457fffc00000000a8aaaaa800000001515151515151515
  | 0, 10 => 0x5555010155550100aaa8a8aaaaa8a8a95550505555505052aaa0000aaaa00005551554155515540aa82aa82aa82aa815505500555055002aa00000aaa000005511540155115400aa02aa02aa02aa015155555551555552a2aaaaa2a2aaaaa5455545554555454a8a8aaa8a8a8aaa95151515151515152a0aaa0aaa0aaa0a
  | 0, 11 => 0x5555dddd5555dddcaaababaaaaababa95556666555566662aaabbbbaaaaffff55555f5f55555f5eaaaaabfeaaaaabfd555557d5555557d2aaaaaeeaaaaaaee5555557f5555557eaaaaaabeaaaaaabd5555557555555572aaaaaa0aaaaaaa05555550155555500aaaaa82aaaaaa8295555500555555002aaaa0a0aaaaa0a0
  | 0, 12 => 0x5d5d5d5d5d5d5d5cb803b802b803b8017005700570057002e00aa00ae00aa005959595959595958aeaeaeaebebebebd57fd555557fd5552afaaafaaafaaafa557755ff557755feaaeeaaeeabfeabfd557d557d557d557aaabaaafaaabaaaf5555ffff5555fffeaaabfd56aaabfd555557f8055557f802aaafafaaaaafafa
  | 0, 13 => 0x5f5fffff41414140bebffffe828000017d7ffff800000002fafafafafafafaf5f5f55555f5f5554bebc3c3ebebc3c3d7d7800057d780002fa0ff00afa0ff005f415e015f415e00be02be02be02be017807f8057807f802f00ff00aa00aa005e015e015e015e00bc02a802bc02a8017577777555555552eaeeeee00000000
  | 0, 14 => 0x667e667e667e667ecccffffccccffffd999bbbb9999bbbbb3333f3f33333f3f666667fe666667fecccccccddddddddd99999999b9bbbbbb33333333333333366660000eeee0000c1c3c3c0c1c3c3c18187878383878783030f0f03030f0f060606060e0e0e0e0bebffffebebffffd7d7ffffd55555552fafffffaaaa0000
  | 0, 15 => 0x7e0154017e015400fc01fc00fc01fc01f801f805f801f803f003f007f007f007e007e007e007e00fc00a800fc00a801dddffffddddffffbbbbbbbbbbbbbbbb77775555ffff5554eaeaeaebebebebe9b9bffff8000000037377777000000006e6e6e6e6e6e6e6edc03fc00dc03fc01b801f801b801f803377337733773377
  | 1, 0 => 0x7f017f017f017f00fdfc0000fdfc0001f9fffff9f9fffffbf3fffff303000007e7ffffe54555554fcfffffc00000001f9fbfbf800000003f3f3f3f3f3f3f3f7e7e0000fefe0000fcfc0000fcfc0001f987f801f987f803f303f003f303f007e01ff807e01ff80fc03fc02fc03fc01f807f801f807f803f00bf00bf00bf00
  | 1, 1 => 0x8181ffff8181ffff030333330303333206060606262626240c0c0c0c0c0c0c08181818181810101030303020202020206060006060600040c08080c0c080808180000181800001020302030203020204000006040000040404040404040408080000080800000fefffffeaaaaaaa9fdfffff800000003fbfbfbfbfbfbfbf
  | 1, 2 => 0x889889988898899911311131113111322262226000000004444ffff000000008889dddc0001555511133331111333322226666000044444444cccc00000000888898980000000111111330000000022222222222222224444444440400000888888880000000111110100000000022220000222200004440444000000000
  | 1, 3 => 0x9191918191919181232322232323222246460606464606048c88888c8c88888919000019190000123032303230323023e3e3e3e3e3e3e3c5c5c5c5000000008989999800000001131313131313131226262624040404044c4c4c40000000089898180000000011311111303000002262222200000000444ccccc444ccccc
  | 1, 4 => 0x988999980000000131133113311331126226622440044004c44cc4400000000988198800000000130333330000000026066606660666064c00cccccc00cccc980199991001111130033330000000026006660000000004c00cc44000000009801980198899889232333332323333246464646464646448c8c8c888888888
  | 1, 5 => 0x99800001998000013223fffc000000026446666444444444c88cccc00000000991199119911991132233003322330026440000664400004c80cc80cc80cc80989999999899999931333331313333326266666000000004c4ccc4c00000000989899989898999931313131313131326262626040404044c4c4c4c00000000
  | 1, 6 => 0x999181819991818133230300000000026644444666444444cc80000ccc8000099899988000000013303fffc000000026606666000000004cc0ccc0ccc0ccc0998199818180000133033302220222026606660444000004cc0ccc080808080998199800000000133033003330330026606060666060604cc0c0c000000000
  | 1, 7 => 0x999818199998181933300003333111126660000666600004ccc0000c8c80000999800011110000133300002020000026646666666466664cc8ccc8ccc8ccc8999199919191919133233322222222226646664000000004cc8ccc0ccc8ccc0999199811110000133233300000000026646644666466444cc8c8c8ccc8c8c8
  | 1, 8 => 0x999981811111010133330302222000026666060404040404cccc0c000000000999981019999810133323233333232326664444666644444ccc8880cccc8880999910019999100133320203333202026662aaa800000004ccc4c4c00000000999888899998888933311112222000026662222000000004ccc404000000000
  | 1, 9 => 0x999995959999959533332323333323226666464666644444cccc8c8c8c8c8c8999991911111111133332320000000026666460666664604cccc5c5ccccc5c5999989899999898933331310000000026666067e6666067ccccc0c4ccccc0c4999981819999818133330303333202026666060646460604cccc0c0c0c00000
  | 1, 10 => 0x999999980000011133333330000000326666666000000004cccccc8ccccccc8999999919999111133333322222222226666664000000004cccccc4ccccccc4999999819999998133333303333222026666660444444404cccccc000000000999999119999991133333203333332026666622000000004ccccc00cccccc00
  | 1, 11 => 0x999999990101000133333332020000026666666202000004ccccccc08088888999999981010101133333330202000026666666002200004ccccccc000c000c999999980018000133333330002000226666666000200024ccccccc00008888999999980001010133333330000030326666666000004044ccccccc00000404
  | 1, 12 => 0x999999998100000133333332223222326666666444446464ccccccc88888888999999991111110133333332222220026666666444440404ccccccc88880808999999991110000133333332220222026666666444044004ccccccc88800000999999991011101133333332200222226666666404044444ccccccc80808080
  | 1, 13 => 0x999999dc000001553333333f3333333e666666780000007ccccccceccccccce9999999b9999999b33333333333332226666666666664644ccccccccccc8888999999999999010133333333332333226666666646464644cccccccc8c8c0c0999999999191111133333333232000026666666606040404cccccccc0c00000
  | 1, 14 => 0x999b999f999b999f3337333733373336666e66680028002cccdcccccccdcccc9999e1e0000000013333bbb80002aaaa6667676000050504ccccfcfcccccfcf99999f9f11111f1f33333f3c00003c3e66667e7666667e74ccccfc0cccccfc099999d9d99999d9d33333b380000282a66666e6e66666e6cccccdcd00000505
  | 1, 15 => 0x9c9c9c9c1414141537373f3f37373f3e6e6e6e7e6e6e6e7cdcdcdcdcdcdcdcd9b9b9b999b9b9b9937373333373733326e6e46466e6e4644dcdc5c5cdcdc5c59b9b81819b9b8181372337233723372266ee666002a80004ccfcccf888f888f999f999e001e001f333f3330003c00026676667000500054ccdcfcfcccdcfcf
  | 2, 0 => 0xa0e0a0e0a0e0a0e14143c3c14143c3c28282878282828785050505050505050a0a00000a0a000013f3fffff030000027e7e060000000004fcf0f0fcfcf0f0f9f9b9f9b9f9b9f9b3f333f3f3f333f3e7e07fe067e07fe04fc0ff00cfc0ff009e9e9e9e000000013b3bbbb8282aaaaa7676767050505054ececccc0a0a0000
  | 2, 1 => 0xaaaaaaaa000000015555554000000002aaaaa802aaaaa805555505055555050aaaaa0a0000000015555010000000002aaa80552aaa80555555000055550000aaa1ffe0000000015541554155415542aa82aa8000000005540554000000000aa00aaaa000000015151414000000002a2a222228280000507050f0507050f0
  | 2, 2 => 0xaaabe1e0000000015557777400000002aaabfbf8000000055555f5f55555f5faaaabebe00001e1f55557d7c0000282aaaaafaf80000000555555ff555555ffaaaaabfe00000155555557fc00000002aaaaaaf800000005555555555555555aaaaaaaaa0a000015555555501000002aaaaaaa80028002d555555500000505
  | 2, 3 => 0xaafe0000aafe000155dd57fc00000002aafffff80000000555f55ff00000000aabeaabeaabeaabf557d557c003c003eaafaaaf80050005555f555f00000000aabe0000aabe00015557fffd5557fffeaaaffffa82800005555ffff0000aaaaaaabfffe000141415557fffc00022222aaaffff800000005555f5f500000000
  | 2, 4 => 0xbbbaaaaa000000017757775400000002eaeaeae800000005cdccccc50500000b9b8a0a0000000015d5d7d7c00000002affaaaa8000000055f555f500000000ababfffe000000015757575757575756aeaeaeac040404055d5d5d500000000abab8180000000015755555703000002aeaaaaa80000000557f557f00000000
  | 2, 5 => 0xbebebebe141400017d7d7d7c20202022fafafaf800000005f5f555500000000bebea0a0000000017d7c00017d7c0002fa87f802fa87f805f505f5000000000be01fe00be01fe017777fffe22222222eeeffffc44400005ddddddd88888888bbbbbaaa000000017777575400000002eeeaaaaeeeeaaaadddd555588880000
  | 2, 6 => 0xc1c1c1c14141414183828283838282830700000707000005fdfdfdf88888888bfbfbfbf010101017f7d7d7c00000002fafffffafafffffdf5fffff50500000bebffffe141555557d7ffffc28280002fafffff800050505f5fffff00000000bebebffe000000017d7d7d7d7d7d7d7efafafafa82800005f5f5f5f0a0a0a0a
  | 2, 7 => 0xd5d5d5d555555555ababab03ababab035757555757575556aeaea00eaeaea00d5d58181d5d58181abaaaaababaaaaab5755555555555556aea0000eaea0000d5c1d5c1d5c1d5c1ab83ab03ab83ab035706060757060606ac0eac0eac0eac0c9c9c9c941414141939393900000000307070707070707060e0e0e0e0e0a0a0
  | 2, 8 => 0xd9d9d9d941414141b3b3b333b3b3b3336767666505050006cececa0ecececa0d9d9c1c1d9d9c1c1b3b38382828282836767070000000006cecccccececccccd9d9999941400001b3b30303b3b303036765050767650506ceca000ececa000d9d8000141400001b383b382828282835757575757575756aeaeaeaeaeaaaaa
  | 2, 9 => 0xdd55dddd55555555baabbbb8000000037445500774455006e44ee44aa00aa00dc01fe015401fe01b803bbbaa802aaab7007700750055006e00ee00aa00aa00dc01d401dc01d401b803a802a802a8037005700770057006e00aa00ee00aa00dc01540154015401b3b3bbba8282aaab6767676707050506cecececa8a8a0a0
  | 2, 10 => 0xddd5ddd400000001bbab3303bbab33037756660555500006eeaccc000000000ddd55555ddd55555bba80003bba800037707770555055506ee0ee00aaa0aa00ddc1998155400001bb82aa83bb82aa837705500777055006eceeeceaa0aaa0add99dddd54015555bb33bb3bbb33bb3b7607560776075606ec0aa00eec0aa00
  | 2, 11 => 0xdddd5555dddd5555bbbaa803bbbaa8037772222555500006eee444400000000dddc0001dddc0001bbb80003aba800037770000555500006eeceeecaaa0aaa0ddd9dd99ddd9dd99bbb3bb32aa82a8037766666777666666eecccccaaa00000ddd95541ddd95541bbb2a803bbb2a8037757775777577756eeaeeeaaaaaaaaa
  | 2, 12 => 0xddddddc155555541bbbbbb32aaaaa8037777755777777556eeeececaaaaa0a0ddddd5d5ddddd5d5bbbbabaaaaaaaaab7777575000000006eeee0e0aaaaa0a0ddddc1c000000001bbbb3b3aaaa8282b7776666757500006eeeccccaaaa8080dddd999955540001bbbb0303bbbb03037776060555500006eeec0c000000000
  | 2, 13 => 0xe001e1e1e001e1e1bfbfbfbebebebebf7e077e077e077e06f00ef00af00af00de015e01de015e01bbbfbbbeaabeaabf77777f7d55557d7eeeeeeeeeeeeaaaaddddddddd5d5d5d5bbbbbbbbabaaaaab7777777555755576eeeeeeeaaaaaeaedddddddd55555555bbbbbbb2aaaaaa837777775555555556eeeeeea00000000
  | 2, 14 => 0xe1e01e1fe1e01e1fc3c00003c3c0000387078707870787070e0f0e0f0a0f0a0e181e181e181e181c303c3028202820386078007860780070a0f0a0f0a0f0a0e141e001e141e001c2800003c28000038407840784078407070f0f0f070f0f0e0e1e1e0e0e1e1e1c1c1c3c1c1c1c3c38383838383838387050f050f050f050
  | 2, 15 => 0xe1e1e3e3e1e1ebebc3c3c3ffc3c3c3ff87878787878505070f0f0f0a0a0a0a0e1e1e1c1e1e1e141c3c3c303c3c3c30387878607878784070f0f0a0f0f0f0a0e1e1e001e1e1e001c3c38383c3c3838387870707878505070f0c0c0f0f0c0c0e1e18181e1e10101c3c28283c3c2828387840407878404070f05050f0f05050
  | 3, 0 => 0xe9e9e9e800000001d3d3c3c000000003a7a22227878000074f4444400000000e7e7ffffe7e7ffffcfcfcfcfcfcfcfcf9f9800079f9800071f1f5f5f1f1f5f5e3e3e3e3ebebebebc3f3c3f3c3f3c3f387af87af87af87af0f0fffff0f0ffffe1e1f9f9e1e1f9f9c3c3ebebc3c3ebeb8787afaf8787afaf0f0f3f3f0f0f7f7
  | 3, 1 => 0xebebebeb41400001d7d7d7d602020203afafafa8000000075f5f5f000000000ebebeaaa00000001d7d7c3c3d7d7c3c3afaf8785050505075f5f0f000000000ebeaaaabebeaaaabd7d55557c3c00003afaaaaad050000075f5555500000000ebea0001ebea0001d3d3f3f000000003a7a7a7a7a7a7a7a74f4f4f4a0a0a0a0
  | 3, 2 => 0xeeee0000eeee0001ddc1ddc000000003b807f807b807f807700ff007700ff00ee00fe00ee00fe01d7d7ffffd7d7ffffafafffff878000075f5ffffa0a0aaaaebebffff41414141d7d7fffe82800003afaffff8000000075f5f5ff00000000ebebebebebebebebd7d7d7d7c3c28283afafafaf878000075f5f5f5a0a0a0a0
  | 3, 3 => 0xefeeeeee00000001ddfdddfc00000003bbf80003bbf80007777ffff7777ffffeeeffffe44455555dddffffc88880003bbbffff800044447777ffff00000000eeeefefe00000001dddddffc00000003bbbbbbbbbbbbbbbf777777770700000eeeeeeee44440001dddddddc80808083bbbbbbb800000007777707000000000
  | 3, 4 => 0xf4a1f4a1f4a1f4a1e3e3e3e3e3e3e3e3c7c7c787c7c7c7878f8f0f0f8f8f0f0f1f11111f1f11111e3e20203e3e20203c7c00007c7c000078f0f8f0f8f0f8f0efeffffe00000001dfdfdfdfdfdfdfdfbfbfbfbd151515177f7f7f7a0a0a0a0efefefef01010101dfdfdfdc00000003bfbf8780000000077f77777f0f00000
  | 3, 5 => 0xf5f5f5f5f5f5f5f5ebebebc3ebebebc3d7d7d557d7d7d557afafa00fafafa00f5f5e1e1f5f5e1e1ebebababebeaaaabd7d55557d7d55557afaa0a0fafaa0a0f5f40001f5f40001ebe3ebc3ebe3ebc3d787d787d787d787af0fa00faf0fa00f5e1e1e1f5e1e1e1ebabebabeaabeaabd647d007d647d007ac0fac0fac0fac0
  | 3, 6 => 0xf9f80001f9f80001f3f00003e3e00003e7c7e7c7e7c7e7c7cf8fcf8a8a8a8a8f9f1f9f000000001f3e3f3c000000003e7c78787e7c78787cf8f0f000000000f9f00001f9f00001f3d3f3d000000003e787e7e000000007cf0fcf000000000f9e19981e1e00001f3b33333c2800003d7d7ffffd7d7ffffafafafffafafaff
  | 3, 7 => 0xf9f9e1e181800001f3f3c3c2a2a28283e7e7878545400007cfcf0f0a0a0a0a0f9f9e1e111100001f3f3c3c000000003e7e78007e7e78007cfcececf8f8a8a8f9f9d9d9e1e14141f3f33333e3e22223e7e66667c7c00007cfcccccf0f08080f9f99999e1e00001f3f30303f3f30303e7e6060787800007cfcc0c000000000
  | 3, 8 => 0xfc015401fc015401f7f7f7f622222223efefafa800000007cfcfcfcf8f8f8f8f9f9f9f9f1f1e1e1f3f3f3e000000003e7e7e787e7e7e787cfcfcf0a8a8a8a0f9f9f9e000000001f3f3e3e3f3f3e3e3e7e7c7c545454547cfcf8f800000000f9f9e9e800000001f3f3c3c3f3f3c3c3e7e78787c7c78787cfcf0f0f0f00000
  | 3, 9 => 0xfdfdf5f555555555fbfbebe800000003f7f7878555500007efef0f000000000fdfdddddf5f55555fbfb3333ebea2223f7f66667d7d00007efe0000fefe0000fdfc0001f5f40001fbebfbeaaaaaaaabf7877007d7855007ef0aa00fef0aa00fc01fc01f401f401f803e803f803e803f007d00550055007e00ee00fa00aa00
  | 3, 10 => 0xfe01d40154015401fc02fc03fc02fc03f805d807f805d807f00af05ff00af05fe015e01fe015e01fc02b803fc02b803f8055007f8055007f007f00ff007f00fe00fe00fe00fe01fc00fc03fc00fc03f8015007f8015007efefefefafafafafdfdfdfd55555555fbfbfbeaaaaaaaabf7f7f7d000000007efefafafefefafa
  | 3, 11 => 0xfe01fe1ffe01fe1ffc03fc1ffc03fc1ff807f82ffaaffaaff00ff05ff00ff05fe01fe09fe01fe09fc03fc01fc03fc03f807f007f807d007f00fa50ff00fa50fe01f401fe01f401fc03e803fc02a803f807d007d007d007f00fa00aa00aa00fe01e1e000000001fc03b913fc03b913f8077007f8055007f00ea00ff00ea00
  | 3, 12 => 0xfe01ff81fe01ff81fc03ff0000000003f807fd57f807fd57f00ff80ff00ff80fe01feee00000001fc03fd7c00000003f807faaff807faaff00ff55aa00aa00fe01feaa00000001fc03fd43fc03fd43f807fa8000000007f00ff44ff00ff44fe01fe8800000001fc03fd03fc03fd03f807f8aff807f8aff00ff11ff00ff55
  | 3, 13 => 0xfe03fe03fe0bfe0bfc03fffffc03fffff807ffff80000007f00ffffaa00aaaafe01ffff54000001fc03fffe80028283f807fffc40044447f00ffff0000aaaafe01fffe00000001fc03ffe800000003f807ff87f807ff87f00fff0aa00aaa0fe01ffe000000001fc03ff33fc03ff33f807fe6550055447f00ffcc00000000
  | 3, 14 => 0xfe1fffff54155555fc3ffffc00000003f87ffaf800000007f0fff0fff5fff5ffe1ffe1ffe1ffe1ffc3ffc03fc3ffc03f8780007f8780007f0cffcc00000000fe19fe19fe19fe19fc2bfc2bfc2bfc2bf847f807f847f807f05ffff00000000fe0bfeaa00000001fc17fc17fd57fd57f82ff82ff82ff82ff01ff05ff01ff05
  | 3, 15 => 0xfe7ffffe00000001fcfffcfffcfffcfff99ffffff99ffffff33ffffaa22aaaafe67fffe00000001fccffddc00000003f987ff8000000007f11ff55ff11ff55fe23feaa00000001fc47fc57fc47fc57f88ff88ffaaffaaff11ff00ff55ff00fe21fea1fe21fea1fc43fc43fd43fd43f87ffffff87ffffff0ffffff0000000
  | 4, 0 => 0xfea1fea1fea1fea1fd43fd42a802a803fa87fa8000000007f50ff00ff50ff00fea1f4a1fea1f4a1fd42a803fd42a803fa67fa6000000007f44ffcc00000000fe89fe89fe89fe89fd13fd12a802a803fa27fa2000000007f40ffc0ff40ffc0fe81fe81fe81fe81fd03fd0000000003fa07f807fa07f807f407f407f407f40
  | 4, 1 => 0xfeabfffe00000001fd57fd7c00000003faaffaaffaaffaaff55ff55f0500000feabfeab54015401fd57fd56a8000003faaffaad00050007f55ff5588008800feabfeaa00000001fd57fd4000000003faaff807faaff807f55f05000000000feaa0001feaa0001fd47fd47fd47fd47fa87ff8000000007f50ff55ff50ff55
  | 4, 2 => 0xfefe0001fefe0001fdfc0001fdfc0003fbbffff800000007f77ff77ff77ff77feeffeef54455445fddffdde20022003fb87fb8000000007f70ff00ff70ff00febffffe00000001fd7ffd7ffd7ffd7ffafffafd50555057f5fff5fa000a000febffebe00000001fd57fffffd57fffffaaffffd50055557f55ffffaa000000
  | 4, 3 => 0xff11ff11ff11ff11fe23fe03fe23fe03fc47f807fc47f807f88aa00ff88aa00ff100001ff100001fe03ff03fe03ff03fc07fc07fc07fc07f80ff00ff80ff00ff015501ff015501fdfffffc00000003fbfffbf800000007f7f7f7f7f7f7f7ffefefefe54545455fdfdfdfc80808083fbfbfbf840404047f7f7f7f00000000
  | 4, 4 => 0xff55ff41ff55ff41feabfc03feabfc03fd578507fd578507faa0000ffaa0000ff51fe01ff51fe01fe83fffe82828283fd07fff800000007fa0fff000000000ff41ff41ff41ff41fe83fe03fe83fe03fd07f807fd07f807fa0aa00ffa0aa00ff400001ff400001fe23fffe22222223fc47fff800000007f88ffcc00000000
  | 4, 5 => 0xff80000155000001feeffffeaaaaaaabfddffff800000007fafffffaaaaaaaaff5ffffe00000001febffebffebffebffd57fffffd57fffffaaffffaaaaaaaaff55ffff55540001feabfffc00000003fd57ffd555555557faafffa00000000ff55ffdd55555555feabffb800000003fd57fd7ffd57fd7ffaaffaaffaaffaa
  | 4, 6 => 0xff81ff8141014101ff03ff0202020203fe07fe0000000007fc0ff80ffc0ff80ff81fe81ff81fe81ff03fc03ff03fc03fe07f807fc07f807fc0fac0ffc0fac0ff81e18000000001ff03ab03ff03ab03fe07560000000007fc0c0c000000000ff815501ff815501ff02a803ff02a803fe01f807fe01f807fc00000ffc00000
  | 4, 7 => 0xff91ff81ff91ff81ff23ff0000000003fe47f807fe47f807fc4ffc400000000ff81fffe00000001ff03ff57ff03ff57fe07fe6000000007fc0ffc4ffc0ffc4ff81ff81ff81ff81ff03ff03ff03fc03fe07fe07fc07fc07fc0ffc0ff80ff00ff81ff81e1800001ff03ff0303000003fe07fe0554055407fc0ffc0aa800000
  | 4, 8 => 0xffbbfeaa00000001ff57ff57ff57ff57feaffea800000007fd0ffd0ffd0ffd0ffa1fea1ffa1fea1ff33ff33ff23fe23fe67fe67fc47fc47fccffc800000000ff99ff81ff99ff81ff33ff02aa22aa03fe67fe0000000007fccff88ffccff88ff99fe8800000001ff33fc03ff33fc03fe47fe47fe47fe47fc8ffc8aa88aa88
  | 4, 9 => 0xffd5ffd5ffd5ffd5ffabffaaaaaaaaabff57ff5000000007feaffc0aaaa0000ffd5ff8000000001ffab0303ffab0303ff56060000000007fea0000ffea0000ffc1ffc1ff41ff41ff83ff8282828283ff07ff0000000007fe0ffc0ffe0ffc0ffc1ff81ff41fe01ff83fc03ff83fc03ff07f807fd07f807fddffdd88888888
  | 4, 10 => 0xffe1e1e000000001ffc30303ffc30303ff86060000000007ff0af00fff0af00ffe15541ffe15541ffc2a803ffc2a803ff82aa8000000007ff03f00fff03f00ffe00001ffe00001ffc00002aa800003ff77ff77fd57fd57feeffeeaaaaaaaaffddffd555555555ffbbffa800000003ff77fd57ff77fd57fee0000ffee0000
  | 4, 11 => 0xffe1ff81ffe1ff81ffc3ff03ffc3fe03ff87fe0787800007ff0ffc000000000ffe1ff41ffe1ff41ffc3fe03ffc3fe03ff87faafff87faafff0ff50fff0ff50ffe1fea000000001ffc3fd03ffc3fd03ff87f807ff87f807ff0ff00ffa0ff00ffe1fe0155415401ffc3ebc2aa82aa83ff87d007ff87d007ff0f0f0aaa0a0a0
  | 4, 12 => 0xffe1ffe1e1e00001ffc3ffc303000003ff87ff8555055507ff0fff0aaa0aa00ffe1ffe155414141ffc3ffc2aa800003ff87ff8505050507ff0fff0a0a00000ffe1ffe111011101ffc3ffc222000003ff87ff8404040407ff0fff033303330ffe1ffe014001401ffc3ffc00002aa83ff87ff8000007807ff0fff000000000
  | 4, 13 => 0xffe7ffe600000001ffc3ffffffc3ffffff87ffff87800007ff0ffffaaa0aaaaffe1fffe00001e1fffc3fffc0000003fff87fff800000007ff0fffc00000000ffe1fff400015555ffc3ffe800000003ff87ffa800000007ff0fff0fff0fff0ffe1ffe1f5e1f5e1ffc3ffc3ebc2aa83ff87ff87d7800007ff0fff0f0f0a0a0
  | 4, 14 => 0xfff1e1e000000001ffe00003ffe00003ffbfffb800000007ff5ffff00000000ffebffebffebffebffd7ffd6aa82aa83ffafffad05050507ff5fff500050005ffebffea00000001ffd7ffc000000003ffaffaaf87800007ff5ff5500000000ffebe1e000000001ffd5555400000003ffa7ffa000000007ff3ffff00000000
  | 4, 15 => 0xfff5e1e1fff5e1e1ffebc3c2aaaa8283ffd7878000000007ffaaaaafffaaaaafff55401fff55401ffe80003ffe80003ffd00007d7d00007ffa0000aaaa0000fff1fff1fff1fff1ffe3ffe2aaa2aaa3ffc7ffc444444447ff8fff800000000fff1ffe111100001ffe3ffc000000003ffc7f807ffc7f807ff8f0f0fff8f0f0
  | 5, 0 => 0xfff5fff555415541ffebffea82828283ffd7ffd444444447ffafffa0a0a0a0afff5fff400140015ffebffe800000003ffd7ff87ffd7ff87ffafff0fafa0000fff5ffe155555541ffebffc2aaaa8283ffd7ff8555500007ffafff000000000fff5ff55fff5ff55ffebfc03ffebfc03ffd7d7d555555557ffafafa00000000
  | 5, 1 => 0xfff9fff000000001fff3ffc3fff3ffc3ffe7ff8555455507ffcfff000000000fff9fe01fff9fe01fff00003fff00003ffe00007ffc00007ffafffffffafffffff5ffff55555555ffebfffc00000003ffd7ffd7ffd7ffd7ffafffafafaaaaafff5fff5f5f40001ffebffebc3c00003ffd7ffd555555557ffafffaaaaa0000
  | 5, 2 => 0xfffe0607fffe0e0ffffc0407fffc1417fff80787fff80787fff00aaffff00aafffe00abfffe00abfffc0057fffc0057fff8007ffff8007ffff0007ffff0007fffe000bfffe000bfffc0013fffc0013fff7ffd7fff7ffd7ffefffaaaaaaaaafffdfff400000001fff80003ffe80003ffe7ffe7ffc7ffc7ffcfffc000c000c
  | 5, 3 => 0xfffea0a155540001fffd414000000003fffa626000000007fff4444ffff4444fffe888955540001fffd111000000003fffa020000000007fff3f3fffff3f3ffffe6667fffe6667fffc5457fffc5457fff888affff888affff0f0fffff0f0ffffe1819fffe1819fffc282bfffc282bfff8282ffff8282ffff0307ffff0307
  | 5, 4 => 0xfffebebffffebebffffd7d7fc3c00003fffafafd55505057fff5f5faaaa0000fffebebf41400001fffd7d7c00000003fffaaaf800000007fff5555ffff5555fffeaaabf5f40001fffd5557c3c00003fffaaaad55500007fff5555a0a00000fffeaaab11100001fffd555400000003fffaaa8000000007fff5050ffff5050
  | 5, 5 => 0xffff4141ffff4141fffe8203fffe8203fffd0007fffd0007fff8888ffff8888ffff1111ffff0101fffe2223fffc0003fffc4407fffc4407fff8800ffff8800ffff0101ffff0101fffdfdfc00000003fffbbbbffffbbbbffff7777aaaa2222fffeeeef55540001fffdddde22200003fffbbbb800000007fff707000000000
  | 5, 6 => 0xffff898800000001ffff0303ffff0303fffe0607fffc0407fffc0c0ffff0000ffff8181e1e00001ffff030303000003fffe060555540407fffc0c0aaaa0000ffff818141410101ffff030202020203fffe060000000007fffafafffffafafffff5555ffff5555fffeaa83fffeaa83fffd5407fffd5407fffaa00ffffaa00
  | 5, 7 => 0xffffc1c1ffff4141ffff838282828283ffff070000000007fffdddd88888888ffffabaa00000001ffff3333fffe2223fffe6667fffc0407fffccc800000000ffff9981ffff9981ffff3302aaaa2203fffe660000000007fffcc88ffffcc88ffff988800000001ffff2323ffff2323fffe464555544447fffc8c800000000
  | 5, 8 => 0xffffe1e101010101ffffc3c0ccccc0c3ffff878050500007ffff0f0000f0000ffffe1e000014141ffffc3c000000003ffff8507ffff8507ffff05000000000ffffddddffff5555ffffbbbaaaaaaaabffff775555555557fffeeea00000000ffffd9d9ffff4141ffffababffffababffff575555555557fffeaea00000000
  | 5, 9 => 0xffffe1fe0000001fffffc3d400000003ffff8787ffff8787ffff0f0fafaa0a0ffffe1e1f5f40001ffffc3c3c3c28283ffff878787800007ffff0f0c0c00000ffffe1e155554141ffffc3c2aaaa8003ffff878555500007ffff0f0aaa0a0a0ffffe1e141414141ffffc3c282800003ffff878444440407ffff0f088880000
  | 5, 10 => 0xfffff5e155415541ffffebc000000003ffffc7c7ffffc7c7ffff8f8aaaaa8a8fffff1f111111111ffffe3e000000003ffffbfb800000007ffff5f5fffff5f5ffffebeb55554141ffffd7d6aaa80003ffffafad05050507ffff5f500000505ffffebea00000001ffffd3d000000003ffff9f9800000007ffff0ff000f000f
  | 5, 11 => 0xfffff5f5ffff5555ffffebebebeaaaabffffd7d7d7d00007ffffafaf0f0a0a0fffff5f5e1e00001ffffebeaaaaaaaabffffd7d555550507ffffafaaaaa0000fffff5f541414141ffffebea22222223ffffd7d050505057ffffafa0000aaaafffff5f400001415ffffebe800000003ffffd78555555507ffffaf0aaaaaa00
  | 5, 12 => 0xffffff55ffffff55fffffe83fffffe83fffffc47fffffc47fffff7700000000fffffebe00000001fffffd57fffffd57fffffaad55555007fffff55aaaa0000fffffeaa00000001fffffd4000000003fffffa2000000007fffff0fffffff0ffffffe01fffffe01fffff3f000003033ffffe7c000000007ffffafafffffafa
  | 5, 13 => 0xffffffe155415541ffffffc282828283ffffff8444444407ffffff0000f0000ffffffe000001e01ffffffc000000003ffffff57ffffff57fffffeaaaaaaaaaffffffd400000001ffffff33fffffe23fffffe4000000007fffffc0ffffffc0ffffff81ffff5501ffffff02aaaaaa03fffffe0000000007fffffafffffffaf
  | 5, 14 => 0xfffffff5fffffff5ffffffebfffeaaabffffffd555555557ffffffa00000000fffffff1fffffff1ffffffe222222223ffffffc000000007ffffff5fffffff5ffffffea00000001ffffffc3ffffffc3ffffff87fffd5507ffffff0f0f00000ffffffe155555541ffffffc2aaaaa803ffffff8555550507ffffff0aaaa0000
  | 5, 15 => 0xfffffffe00001e1ffffffffc00003c2bfffffff800006067fffffff00000a0afffffffe00001011fffffffc00001c1ffffffff80000282ffffffff00000404fffffffe00000155fffffffc00000283fffffff800000447fffffff0000003ffffffffe0000001ffffffffc00000033fffffff800000057fffffff00000005
  | 6, 0 => 0xfffffffe000a000bfffffffc00140003fffffff800200027fffffff0003000ffffffffe00017777fffffffc0002bebffffffff800055557fffffff0000aaa0fffffffe00014141fffffffc00022223fffffff800040407fffffff00003f3ffffffffe00006e6ffffffffc0000ccfffffffff800015157fffffff00001515
  | 6, 1 => 0xfffffffe0066007ffffffffc00a800abfffffff801100557fffffff00150015fffffffe001e001ffffffffc003c002bfffffff800780007fffffff000c0000fffffffe00155555fffffffc002802abfffffff800500057fffffff000a0000fffffffe00100011fffffffc001c001ffffffff80028787ffffffff0005000f
  | 6, 2 => 0xfffffffe01e00001fffffffc03300003fffffff805d805dffffffff00af00affffffffe01540155fffffffc02a80003fffffff805000507fffffff00880088fffffffe00ee0001fffffffc017c0003fffffff802a80007fffffff00500000fffffffe00880001fffffffc00fc00fffffffff801f80007fffffff00370037
  | 6, 3 => 0xfffffffe14141415fffffffc28282803fffffff850500007fffffff08088888fffffffe10101011fffffffc20200003fffffff81838183ffffffff03030f0ffffffffe06060e0ffffffffc0c0c0c3ffffffff810105057fffffff01010505fffffffe01fe0155fffffffc03fc00cffffffff807f8007ffffffff00ff0000
  | 6, 4 => 0xfffffffe66666e6ffffffffcccccccfffffffff951555557fffffff2a2a2a2afffffffe54540001fffffffc88a888abfffffff911155557fffffff22222a2afffffffe44444555fffffffc80828283fffffff888a888affffffff11111515fffffffe16161617fffffffc282aaaabfffffff85050787ffffffff0a0a0aaa
  | 6, 5 => 0xffffffff01010101fffffffe02020003fffffffc04000007fffffff70700000fffffffea0a00001fffffffd01000003fffffff9d9d9d9dffffffff3a3a3a3afffffffe67fe6667fffffffcceecceeffffffff99bb80007fffffff333f0000fffffffe666e666ffffffffcccceeeeffffffff9999d5557fffffff33333f3f
  | 6, 6 => 0xffffffff11191119fffffffe22223e3ffffffffc44446467fffffff88888888ffffffff11111101fffffffe22222003fffffffc44440407fffffff88880808ffffffff11100001fffffffe22022203fffffffc44044007fffffff88800000ffffffff10111011fffffffe20022223fffffffc04055557fffffff80808888
  | 6, 7 => 0xffffffff45455555fffffffe8a8a8a8bfffffffd057d057ffffffffa0a0afafffffffff41415555fffffffe8282a2a3fffffffd05050557fffffffa0a0a0a0ffffffff41414001fffffffe82820203fffffffd05000007fffffffa080a080ffffffff41014001fffffffe80028283fffffffc54505057fffffff888f888f
  | 6, 8 => 0xffffffff55000001fffffffea8aaa8abfffffffd51155557fffffffaa22aa22ffffffff54155555fffffffea82aa82bfffffffd50555007fffffffaa0a0000ffffffff54115411fffffffea802aaabfffffffd50055507fffffffaa00aa88ffffffff54015415fffffffea2a2a283fffffffd45450507fffffffa8a80000
  | 6, 9 => 0xffffffff55544445fffffffeaaa83c3ffffffffd55505057fffffffaaaa0808ffffffff55540015fffffffeaaa80003fffffffd55455507fffffffaaa0aaaaffffffff55415541fffffffeaa82a803fffffffd55050507fffffffaaa00000ffffffff55115501fffffffeaa22a803fffffffd54055407fffffffaa80aa00
  | 6, 10 => 0xffffffff555e0001fffffffeaabaaabbfffffffd5555fdfffffffffaaaaafafffffffff55555d5dfffffffeaaaaaabffffffffd55555557fffffffaaaaaaa0ffffffff55555501fffffffeaaaaa82bfffffffd55555007fffffffaaaaa0a0ffffffff55554001fffffffeaaaa2203fffffffd55540407fffffffaaaa2a2a
  | 6, 11 => 0xffffffff81810101ffffffff03000003fffffffe04000007fffffffbbbfbbbfffffffff77777f7ffffffffeeeeeeeeffffffffdddd9999ffffffffbbbb0000ffffffff67676767fffffffec2c2c2c3fffffffd5d5d7d7ffffffffaaffaaaaffffffff557f557ffffffffeaabeaabffffffffd557d5557fffffffaaaf000f
  | 6, 12 => 0xffffffffe1e14001ffffffffc3c20203ffffffff87818187ffffffff0f00f0fffffffffe1e00001ffffffffc3000003ffffffff85050507ffffffff0a00000ffffffffe1000001ffffffffc1400003ffffffff57555557fffffffeaea0000ffffffffc1c14141ffffffff83800003fffffffe46444447fffffffc8c80000
  | 6, 13 => 0xfffffffff5f51111ffffffffebe8282bffffffffd7d00007ffffffffaf0aaa0fffffffff5e15401ffffffffebc00003ffffffffd5500007ffffffff8f8a8a8fffffffff1f11111ffffffffe3e00003ffffffff9f99999fffffffff3f30000ffffffffe1fe001fffffffffc3d40003ffffffff87855557ffffffff0f0a0a0
  | 6, 14 => 0x1ffffffffebeaaaabffffffffd7d55007ffffffffafaa0a0
  | _, _ => 0
private def quadWire (i : Nat) : Nat :=
  ((quadWirePages (i / 256) (i / 16 % 16)) >>> ((i % 16) * 63)) &&& 0x7fffffffffffffff

set_option maxRecDepth 10000 in
private def quadLeftPages : Nat → Nat → Nat
  | 0, 0 => 0x536161007424951400141001404911036020006420141000000000400101400061007024850400041001004810000020006020040136100000400101136020006020040df2e95d9ee8095720d16a26117f6a8ac9c9afd0a9b22c001e866e81c168e409f43279645b132762a858e5b85c7c80071807826870
  | 0, 1 => 0x400061007024850400041001004810000020006020040000000000000000536345029544d9313632402e5605c3136304028540583000300028440103036200008500583000200008400103536165027164cd01360240061204c00360200061204c0000020006020040000020006020040136004000100480
  | 0, 2 => 0xff637d92fd7edf3ff6179907c3e971bf603890683a060ac001890081a02027602810603804088003080682206037600810001800053636502f564dd3400345029544d9340026502f164cd240036102f464953400341029444913404061007124cd00762a058e5a05c703622000e5205c3000200008400103
  | 0, 3 => 0xc80071807826870000000000000000000000000000000000000000000000ffe159911e1e931408341039644913bfe138916e3a16177e36d13f77cdd377e16911763c95137e108110618101248008110218000008100010600101276008100418101ffeffdd9febe977ffe179917a3e870dbe171817e26971
  | 0, 4 => 0x7763ed5af5fcddf60416902717ccd820416802117c48837638c5a85d858f2041080201584883760ac5861b84cc37608c58019848c24008858009800c2040280001384802040080001184802760885801984849b60348069224e8ffe179917e3e971ec8079917a3e870ac8018910a1a020408141011604911
  | 0, 5 => 0x88001080080202053636502f564dd303622000e5205c300002000602004000002000002000000000000000000000000000000000000000000000000000000000000000000000000000000000002000602004000000000000000020416802117e4a820414802115e4a8bf609cd8099a4ac0002844a81c048e
  | 0, 6 => 0x8048008000c0002844a81c048ee8407980793ecf02040280061384c02040280001384802760a85861b84c420416802117c4802762a858e5b85c72040280061384c02040280001384802040280001384802762a858e5b85c72760a85861b84c4240088580098004c80071807826870880030806822060
  | 0, 7 => 0x20416802117e4a8bf63bcdaedfa5efa8413882697a4e820412802017a4a8ff61fdd87dbedfdbf60bcd869ba4ecac009cd8099a4acac00b8d868ba06cac0098d8089a02c8800b4c869a24ec0001400211444880002844a85c058f0002844a81c048e0002844a81c048e00000002014048800008448018048c
  | 0, 8 => 0x13ff0627874178b17bf867f86c130f20416802717e4e820416802117e4a8bf60bcd869ba4ecac8098d90a9a02c20c16802117e4a8bfe1bcd96fba5edff63fddafdfedffe8417982797ecf8a8417882197e4a820416802717e4e860416902117ecb820416802117e4a820014802105e02820402800013a4a8
  | 0, 9 => 0x400061007024850400041001004810000000000000000c80071807826870c8007180782687053636502f564dd340034102944491340006100702485040004100100481000000000000000000000000000000000000000000000020d12a26017b6a820d16a26117d68820d10a26015968837fd8e7f03d968c
  | 0, 10 => 0x880010800802020c80071807826870880030806822060880010800802020400041001004810400041001004810000000000000000000000000000000000000000000000000000000000000c80071807826870c80071807826870c80071807826870c80071807826870c80071807826870880030806822060
  | 0, 11 => 0xcb627180fd26df3c8027180fc269738b623080ed225e3db237582fc66973db6075807926cf0db6171807c26971c80171807c26971cb6071807c26971db6171807826870db6071807826870cb6071807826870c80051801806830880010800802020880030806822060880010800802020c80051801806830
  | 0, 12 => 0xef60f9d879becf40002804881804860000804801804840000804800800046760e95871bccd4df20f5d878a687cec8079917a3e870c88171817e26971dbe171817e26971dfa171917e26971ff607990783e870db6071807826870db637582fd66df39b6314828d425a38802148289424a2c8037182fc66973
  | 0, 13 => 0x60416902117ecb820416802117e4a820416802117e4a8ff60fdd879becfcec00f9d878be87cbf60bcd869ba4ecac0098d8089a02c0002844a81c048e00008448018048c00008448018048c0002844a81c048e00000002014048800008448018048c00008048008000ce8407980793ecf020406800113e4a0
  | 0, 14 => 0xfffd7fb77a7fa78dbff77a7ff67ffbdbff57a79f47fbbdbfd77a77b67ef8dbfd77a77e67b79dfbfd7ff9ec7b3fdfbfd7ff9ec7b3fd89d57a71a47a388c9c92fd0a8322c409f43279645b13409f43279645b13409f43279645b13409f43279645b13ff63fddafdfedffe8417982797ecf8a8417882197e4a8
  | 0, 15 => 0x1c826c008120c001e866e81c168e001c866e01c168c001e866e81c168e001c866e01c168c001c826c008120cdbff77a7ff67ffbd89d77a77a67a78cc9cf3fd7aa7a7cc89f73a7fe67b7320d16a26117f6a820d14a26115f6a8fffddfff1bdfebc001e866e81c168e001c866e01c168cfffd5fb71e5fb39
  | 1, 0 => 0x1c866e01c168cac9c9afd0a9b22cfffffffffffffff20dd6a27137f6a8e8d17ba6797fef820d16a26117f6a820d16a26117f6a8fffdffff7bffefcac9c9afd0a9b22cac9c9afd0a9b22c009e866f83c168e009c866f03c168c001e866e85c178f001e866e81c168e001e866e81c168e001c866e01c168c
  | 1, 1 => 0x53636502f564dd303622000e5205c3072280588480107000200008400103000000000000000000000000000000000200008000002000000000000000000000000000000000200008000002000000000000000000200008400103000000000000000e8d17ba6797fef820d16a26117f6a8fffdffff7bffefc
  | 1, 2 => 0x2762a858e5b85c72762a858e5b85c720402800013848020416802117c48060406900713ccd02762a858e5b85c72040280061384c0204028000138480204028000138480204028000138480276288588598587204008000118480204008000118480200008000018000240088580098004000000000100480
  | 1, 3 => 0x20000840010300022000e020042000200008400103000020006020040000000000000000000200008400103bf629cd88d9a5af2040080001184882040280001384802762885885985872040080001184802040080001184802000080000180002040080001184802040080001184802762a858e5b85c7
  | 1, 4 => 0x2040280001384802762885885985872040080001184802040080001184800000000001004802040280001384802762a858e1b84c60362a048e5a05c70040200061204c000402000012048000000000010048000400000010048007228058858058703622000e5205c300022000e420143000020006020040
  | 1, 5 => 0x804800800040041600211644800040200061204c00040200001204800002a048e1a04c60002804881804860000804800800040002804881804862762a858e5b85c72762a858e5b85c72040280001384802040280001384802762a858e5b85c72762a858e5b85c72040280061384c0204028000138480
  | 1, 6 => 0x2804884801070000000000000000000a04860a0044000080480080004204008000118480004160021164480004020000120480000280488580587000000000100480000000000100480000000000100480000000000100480000000000100480000280488180486000280488480107000000000000000
  | 1, 7 => 0x2760a85861b84c42722885884981072400885800980042000080000180002000080000180002000080000180000362a048e5a05c70002a048e5a05c700022000e5205c30000200061204c00000200001204800002804885805870000000001004800000000001004800002a048e1a04c60002a048e4a0147
  | 1, 8 => 0x2000080000180002000080000180002000080000180002000080000180002402885880980062760a85861b84c42400a85860b8044240088580098004240088580098004240088580098004204108020158480204028000138480276288588598587204008000118480204008000118480200008000018000
  | 1, 9 => 0x2402a858e4b81472402a858e4b81472400a85860b804420022800e43814320002800603804020002800003800024028858849810737628c5885985872762885885985872040080001184803762a858e4b8147276288588498107240288588498107240088580098004200208008418103200008000018000
  | 1, 10 => 0x2040280061384c02360280061384c02040280001384802402a858e5b85c72400a85861b84c42000280061384c02000280001384802762885885985872402885885985872400885801984842000080001184802000080001184802402a858e1b84c6240288588198486204008000118480240288588198486
  | 1, 11 => 0x2040280001384802040280001384802040280001384802040280061384c02040280061384c02040280001384802440281001384802760281061384c02440281001384802040280061384c02760281001384802040280061384c02040280001384802360280061384c02040280061384c0236028000138480
  | 1, 12 => 0x2040280001384802760281061384c02360280061384c02040280061384c02040280001384802040280001384802040280001384802040280061384c02040280001384802040280001384802040280001384802040280001384802040280061384c02040280061384c02040280061384c0204028000138480
  | 1, 13 => 0x60406900713ccd03762a858e5b85c73360280061384c02762a858e5b85c73762a858e5b85c72442a858e1b84c62442a858e5b85c72440a85861b84c42440a85801b84842042a848e5b85c720422800e5385c32042280085385832040280061384c0204028000138480204028000138480204028000138480
  | 1, 14 => 0x3762a858e5b85c73762a858e5b85c73760281001384802762a858e5b85c720014802105c00060406900713ccd060406900113cc903762ac58e5b85c733602c0061384c033602c0061384c02762ac58e5b85c724028c5885985872762a858e5b85c72040280061384c03762ac58e5b85c733602c000138480
  | 1, 15 => 0xa8403880693a4e03762ac58e5b85cf3762ac58e5b85cf3762ac58e5b85cf2762ac58e5b85cf2762a858e5b85cf2402a858e4b814f37628c58859858f24028858849810f0002a448e5a05cf24c028110338480bf603890693a4e0bf603890693a4e0ac403890093a4a0a8403880693a4e03762ac58e5b85c7
  | 2, 0 => 0x409f43279645b13409f43279645b13409f43279645b13009f02278641303009c0225020120020416802117e4a820000800001a028bf60bcd869ba4ec3762ac58e5b85cf3762ac58e5b85cf0002844a85c058f0002844a81c048e20402800013a4a8e8407980793ecf0a8403880693a4e0a8403880093a4a0
  | 2, 1 => 0x20d10a26015968820910a260159688249e8e7f83d968e249f8a7f86d930f20910a26005920820900a240019208649ceb7d72bda5c249c8a7d029920c009142261145688009f866f87c178f00910226014168800100226014168800510226014168820910a26005920020dc0a250319680409f43279645b13
  | 2, 2 => 0x20914a26105d20820d12a26017968820d16a26117d68837ffae7fe7f97cf33f12e2661796c820d12a2661796c820d12a26017968877ffef7ff7fdfdf60d16b26717ded820d16a26117d68820d12a26017968837ff8e7f87d978f20dd0a27035968820d10a26015968837f10a36015968833f10e260159688
  | 2, 3 => 0xac9c9afd0a9b22c20d16a26117f6a820d16a26117f6a820d16a26117f6a8bfffbeffeffb7efbff13ab6697b6e8a8d13aa6697b6e820d12a26017b6a8ac9c9afd0a9b22c77ffef7ff7fdfdf20dd6a27137d68860d16b26717ded860d16b26117de9820d16a26717d6c820d16a26117d68820d14a26115d688
  | 2, 4 => 0x20d10a26015968820d10a26015968820d12a26017968820dc2a25033968020910a26005920020d12a26017b6a820d10a26015b6a820d14a26115d68820d16a26117d68837ff8e7f87d978f20d10a26015968820d10a26015968820900a24001920820d10a26015968820d10a26015968820d16a26117f6a8
  | 2, 5 => 0xa8d13aa6097b6a820d12a26617b6e820d12a26017b6a820d10a26015b6a820910a26005b228ac9c9afd0a9b22c009e866f83c168e009102260141688001e866e81c168e20d16a26717d6c820d16a26117d68820d12a2661796c820d10a26015968820d10a26015968837ff8e7f87d978f20d10a260159688
  | 2, 6 => 0x40004100100481040004100100481000000000000000020d12a26617b6e820d12a26017b6a820d12a26017b6a8fffffffffffffff20dd6a27137f6a8e8d17ba6797fef8a8d17aa6197f6a860d16b26117feb820d16a26117f6a820d16a26117f6a8bfffbeffeffb7ef20dd2a27037b6a8a8d13aa6697b6e8
  | 2, 7 => 0xc80071807826870880210808c02123c8027180f826872880210808802022880210808c02123c80071807826870c8007180782687088001080080202040024100940491300020000840010300020000840010300020000840010360404900111cc9020404800111c480400241009404913400041001004810
  | 2, 8 => 0x60406900113cc902762a858e5b85c72040280001384806402c958919cc966402c958949c91760004900101c81020004800101c0002762a858e5b85c72040280001384802402885884981076400c958109c814240088580098004200008000018000400041001104c90c8027180fc26973c80071807826870
  | 2, 9 => 0xc84071807926cf00040600011264a0000080480080004204008000118480000204028140482404061007124cd000000000010048000000000010048000028048808000600000000000000000008048018048400008048008000400000000000000060406900713ccd060406900113cc9060406900113cc90
  | 2, 10 => 0x600011264a0880290c88d825a78800108009024a00000000001024a0c800f1c878a6874880090c80882024400041001104c900000000001004800000000001004804000c1481084814000080480080004a8403880693a4e060406900713ccd02762a858e5b85c7000280488480107000080480080004
  | 2, 11 => 0xec00f9d878be874ac0098d8089a024a8401880091a4a020400800011a4a0ac0098d8089a024a8001880081a020a8001880081a02060406900113cc902762a858e5b85c72040280001384802762a858e5b85c72040280001384806400c958109c814240088580098004c802f1c8fda6df7c80071807926cf0
  | 2, 12 => 0xe8005980191ecb0a8403880093a4a0ec02f9d8f9becf6e8407980193ecb0ec02f9d8fcbe977e8007980783e87020006800103e020e8005980181e83020004800101e020a8403880693a4e0a8403880093a4a0a8403880093a4a0a8403880093a4a0ac0298d88c9a127a8001880081a02020000800001a020
  | 2, 13 => 0x401f43269445b13ff60fdd879becfc00028448858058f00008448018048c00008448018048cff607990793ecf0fb607d80793ecf0ec40f9d879becf4e8427980fd3edf3e8407980793ecf0ef607990793ecf0eb607980793ecf0e8407980793ecf0e8407980193ecb0e8007980793ecf020006800113e4a0
  | 2, 14 => 0x13fc262563216c0009c02250201200401e43269445b13401e43269045a12001e02268441303001002260041200001e02268041202401e43269045a12001e02268041202001c02240001200001e02268041202409f43279645b13409f43279645b13409f43279645b13409f43279645b13009f02278641303
  | 2, 15 => 0x53bf47279645b1353ff6327f665b53409d43271245a10409143261045a10409e43279245a12009e02278641303009e02278241202409e43279245a12009e02278241202409e43259605b13409c43251205a10009e02258601303009c02250201200409c43251205a10009c02250201200009f02278641303
  | 3, 0 => 0x20d14a26115d68020914a26105d20020dc0a25031968020d00a240119680dbff77a7ff67ffbd89f57a79e47b3b889c12a50a0322853ff47279745f9b57bfc77f96c5b1f67ff6b37f67db5377ff4b37965db1353ff6727f765fd343ff6327f765fd3409f6327f665b5353ff47279745f9353bf47279645b13
  | 3, 1 => 0x20d14a26115d68820d14a26115d68820d14a26115d68820914a26115d68820d10a260159688649fcb7f96ddb1f60914b26105da1820914a26105d20837ff8e7f87d978f20dd0a27035968820d10a26015968820d10a260159688249c8a7d029920c20d16a26117d68067ffcb7f97ddf9760d14b26115de90
  | 3, 2 => 0xac9c9afd0a9b22c009142261145688001e866e81c168e001e866e81c168e001e866e81c168e77ffef7ff7fdfdf20dd6a27137d68860d16b26717ded860d16b26117de9820d16a26117d68820d16a26117d68820d16a26117d68877ffcf7f97ddf9f60dd4b27135de9820dd4a27135d68860d14b26115de98
  | 3, 3 => 0x20d14a26115f6a820d16a26117f6a8ac9c9afd0a9b22cfffffffffffffffe8d17ba6797fef8a8d17aa6197f6a820d16a26717f6e820d16a26117f6a820d16a26117f6a820d16a26117f6a8ffffdfff9fdffbf20dd4a27135f6a8a8d15aa6195f6a860d14b26115feb820d14a26115f6a820914a26105f228
  | 3, 4 => 0x9f02278641303409f6327f665b53409f43279645b13409f43279645b13009c22256221240009c02250201200009c02250201200409f43279645b1320d16a26117f6a8ffffdfff9fdffbfe8d15ba6195feb860d14b26115feb820d14a26115f6a820d14a26115f6a820914a26105f22820dd4a27135f6a8
  | 3, 5 => 0xc89f73a7fe67b73c89f53a79e47b33c89e73a7fa67a72889e12a78a43222c89f53a79e47b33c89c73a57a27a70c89c73a57a27a70c89c53a51a07a30889c12a50a03220409f43279645b13409f43279645b13009e02278241202409f43279645b13c81e73a6f867a72001e02268041202001e02268441303
  | 3, 6 => 0x249c8a7d0299204209c0a250219200409fe36ff7e5fd7409163267165ed0009162261165680009142261145680409fc36f96c5b17009142261045200009c826d028120420d14a26115d68000d162261165680009142261145680009c02250301680205c2a240139680dbff77a7ff67ff3dbff73a7fe67b73
  | 3, 7 => 0x20914a26105d20060914b26105da1020914a26105d20060914b26105da1020914a26105d20020914a26105d200249e8a7f82d920660dc6b25733ded060dc6b25133de9020dc2a2563396c020dc2a25033968020dc2a25033968020dc2a250339680249e8a7d8699307209c0a25021920020900a240019200
  | 3, 8 => 0x1c826c008120420d16a26717d6c820d14a26115d68860df6b27f77dfd360df6b27977df9320916a26117d680649fcb7f97ddf9760914b26115de9020914a26115d680649feb7ff6fdb5760916b26707da5020916a26107d20020d14a26115d680649fcb7f96ddb17609f4b27965db13209d4a27125d200
  | 3, 9 => 0xe8917ba6787fa7020916a26107f220a8915aa6185f22020914a26105f220e8dc7ba57b3fef0a8dc3aa56b3b6e0a8dc3aa50b3b6a0ac9c9afd0a9b224a89c1aa50a1b220c89173a67967ef0009c02250301680009c826d0281204001e02268141682001e826e80c1206001002260041200001c02240101680
  | 3, 10 => 0x1002240001208001c866e01c168c001c866e00c120c137c866c018168c001c866c018168c001c826c018168c001c826c008120c001e866e81c168e001e866e81c168e001c866e01c168c001c826c008120ce8df7ba7ff7fff3e8d17ba6797fef0e8917ba6797fef020916a26117f6a0ec9ffbfffeffb77
  | 3, 11 => 0x137ea66ee1e16ce137e866e81c168e177e867f87c178f137e866e81c168e037e866e81c168e001e866e81c168e001e826e81c168e001f826e84c130f001e826e80c120e001c826e00c120c001e0226804120a001002260041208001142261045208037e826c858178f001c826c018168c001e826c808120e
  | 3, 12 => 0x1e866e85c178f001002260141688401ee76ef1e5ede001e866e81c168e005142261145688005122260161688137f866e85c178f005102260141688005102260141688001f866e85c178f001102260141688037e866e85c178f005002260141688001e866e85c178f137f866e81c168e133f866e85c178f
  | 3, 13 => 0x173e867e81c168e537fe76ef5e5fdf005d62261165688405163267165ed8005162261165688405163261165e980051622671656c8405163267165ed8005162261165688001162261165688401fc76e95c5f9f401143261145e98001142261145688037ea66ee5e17cf0050222661616c8005022260161688
  | 3, 14 => 0xe8517ba6797fef820516a26117f6a820512a26017b6a8bf7ebeffeffb7efbf7ebefee9fb6eeac1e9efe89db6aeac1c9afc089b22c20502a260179688277eae7ee1f96ce881eb6eee9e36ee001e866e81c168e20516a26117d68820510a260159688377e8e7f87d978f377e8e7e81d968e137e866e81c168e
  | 3, 15 => 0x20d16a26117f6a8fffffffffbffefedbfff7efffe7fffc8d173a67967ef800d1622611676a800d1422611476a800914226114568813ff866f87c178f00d10226014168813ff866f83c168e17bf867f87c178f049e867f83c168e009f866f87c178f009f866f87c178fff7ffffefdfffff205d6a26117f6a8
  | 4, 0 => 0x9f866f87c178f009102260141688009102260141688009e866f83c168e009f826f86c130f009c826d028120c20502a26017968820502a260179688277e8e7e85d978f20500a26015968820500a260159688001e866e85c178f001e866e85c178f001002260141688001e866e81c168e001e866e85c178f
  | 4, 1 => 0x20d16a26117d68820d12a26017968837ff8e7f87d978f20dd0a27035968820d10a26015968820d10a26015968820d10a26015968820d10a26015968820d10a26015968820910a260159688249e8e7f83d968e20910a260059208249c8a7d029920c109f866f87c178f00914226114568813ff866f87c178f
  | 4, 2 => 0xac9c9afd0a9b22cac9c9afd0a9b22c20d16a26117f6a8ffffdfff9fdffbfe8d15ba6195feb820d14a26115f6a8009142261145688009e866f83c168e20d16a26117f6a8bfffbeffeffb7efa8d13aa6697b6e820d12a26017b6a820d12a26017b6a877ffef7ff7fdfdf60d16b26717ded820d16a26117d688
  | 4, 3 => 0x1ea66ee1e16ce001e866e81c168e001e866e81c168e001c826c008120c001c826c008120c001e866e85c178f001e866e81c168e001e866e81c168e001c826c008120c20d16a26117f6a820d16a26117f6a8fffffffffffffffe8d17ba6797fef860d16b26117feb820d16a26717f6e820d16a26117f6a8
  | 4, 4 => 0xc81ed7ee99c7ebe881e96ee89c36aec81ed3ee98c7a3e881c92ec088322c001e866e81c168e405163261165e98005162261165688001142261145688401ec76e91c5e9e001e866e81c168e001e866e81c168e001c826c008120c001c826c008120c0051622671656c8005162261165688005022260161688
  | 4, 5 => 0x1002240001208c8d173a67967ef800d1622611676a8e8517ba6797fef820516a26117f6a8ff7efffef9ffefedb7ff7eefde7fffc85173a67967ef8885172a619676a80051622611676a8c81173a67967ef80011622611676a8c85073a67967ef80050622611676a8db7ef7eef9e7efec81ef7eef9e7efe
  | 4, 6 => 0x1002260141688001002260141688001002260141688001e866e81c168e001e866e85c178f001e866e81c168e001e866e81c168e001e826e84c130f001002260041208001e826c848130f001002240001208001002240001208001c826c008120c001c826c008120c001c866e01c168c001c826c008120c
  | 4, 7 => 0x1e866e85c178f001002260141688001e866e81c168e20500a260159688005162261165688137f866e85c178f005022260161688037e866e85c178f001e866e85c178f001e866e81c168e001e866e81c168e001e866e81c168e001c02260141688001002260141688001002260141688001002260141688
  | 4, 8 => 0x20d10a26015968837ff8e7f87d978f20d10a260159688009f866f87c178f009f866f87c178f205eae6ee1f96ce205eae6ee1f96ce20102a260179688241e8e7e85d978f20100a26015968820100a260159688241eae7ee1f96ce20500a260159688241e8e7e81d968e001ea66ee5e17cf0010222661616c8
  | 4, 9 => 0xc81ef7eefde7fffc81073a67967ef80010622611676a8881012a609436a80010022601436a8881e92ec8c8332f001002240003228881c92ec088322c401ec76e91c5e9e401043261145e98001042261145688001e866e85c178f001e866e81c168e001e866e81c168e001e866e81c168e20d12a2661796c8
  | 4, 10 => 0x9142261045208009e826d868130f009002240001208009c866d038168c409cc36d1285a1c009c826d028120c009102260141688009c866f03c168c009c826d028120c009002240001208e85effeef9ffefee8507ba6797fef8e8107ba6797fef820106a26117f6a8ec1efffef9ffefeac1c9afc089b22c
  | 4, 11 => 0x9e866f87c178f009e866f83c168e009c02270341688009002260141688409ec76f93c5e9e009e866f83c168e13ff866f87c178f009f866f87c178f009102260141688009e866f87c178f009e866f83c168e009e866e81c168e009002260141688409143261045a18009e826f82c120e409143261045a18
  | 4, 12 => 0x9d42271345688009142261145688409143261145e98009142261145688409143261145e98009142261145688409143261145e98009142261145688009142261145688009142261145688009142261145688409d47271345e98009142261145688409143261145e98009146261145688009142261145688
  | 4, 13 => 0x91422611476a853ffe76ff7e5fdf00dd6227136568840d163267165ed813f1662671656c813f1622671656c800d16226116568800d162261165688409163267165ed800916226116568800d142261145688409fc76f97c5f9f409f43279745f9b409d43271345e98009d42271345688409d43271345e98
  | 4, 14 => 0x9142261045208009c826d028120c20d14a26115f6a820d16a26117d68877ffcf7f97ddf9f60d14b26115de9860d14b26115de9837f14a36115d68820d14a26115d68820914a26115d68820dd0a27035968820d10a26015968820914a26105d20820d10a26015968820d14a26115d68800d1622611676a8
  | 4, 15 => 0xc89fd3ef9ec7b3fc89153a61847a38009142261047228c89cf3ed7aa7a7c889c92ed0a8322c889c92ed0a8322c889c12a50a03228889012a40803228409fe76ff7e5fdf409163267165ed80091622671656c8009162261165688009142261145688009142261145688009e866f83c168e409fc36f96c5b1f
  | 5, 0 => 0x409163261167eb8409163261167eb80091622671676e8889172a679676e8889172a679676e80091622611676a8c89fd7ef9fc7fbf889d52a71b476a8c89153a61947eb8c89153a61947eb8889152a619476a80091422611476a8c89ef7effbe7efe889e96ef8bc36aec89173a67867a78009162261067228
  | 5, 1 => 0x20916a26117d688649fcf7f97ddf9f60914b26115de9820914a26115d688249e8e7f83d968e249c8a7d029920c209c8a6d029920cdbfff7efffe7fffc8d173a67967ef800d1622611676a8c89ff7efffe7fffc89d73a77b67ef8889d72a71b676a8009d622713676a8c89173a67967ef8889172a619676a8
  | 5, 2 => 0xbfbc9efd0a9b22cbfbc9efd0a9b22cec9ddbfd1e9fb3dec9cfbfd7abfa7cbffd9afd0e9b32dbffd9afd0a9b22cbffcbafd6abb26cbffc9afd0a9b22cbffc9afd0a9b22caffc9afd0a9b22cec9ffffffffffffe8917ba6797fef820916a26117f6a8a89c9aed0a9b22c60dfef6ff7fdfdf27f16a36717d6c8
  | 5, 3 => 0xa8911aa6085b22820910a26005b22820d02a24013b6a8affe9afd8f9b7afa8d01aa4091b6a820d00a24011b6a820900a24001b228fffdffff7bffefcfc9ddfff1adfa3cbffd9eff0bdb6acbffd9eff0adb22cbffcbefd6bbb6ecaffcbafd6bbb6ecac9cbafd6abb26cbffc9efd0b9b6acbffc9efd0a9b22c
  | 5, 4 => 0xbfffbeffeffb7ef20dd2a27037b6a8a8d13aa6697b6e8a8d13aa6097b6a820d12a26017b6a820d12a26017b6a820d12a26017b6a8bfff9eff8fdb7afa8dd1aa70b5b6a820dd0a27035b6a8a8d11aa6095b6a820d10a26015b6a820d10a26015b6a820d10a26015b6a820910a26015b6a8ac9f9aff8edb32f
  | 5, 5 => 0xec9cdbfd1a9fa3cac9c9afd0a9b22cac9c9afd0a9b22cac9cbafd6abb26cac9cbafd0abb22cac9cbafd0abb22cac9c9afd0a9b22cac9c9afd0a9b22cac9c9afd0a9b22c20d16a26117f6a8ffffdfff9fdffbfe8d15ba6195feb8a8d15aa6195f6a820d14a26115f6a820d14a26115f6a820914a26105f228
  | 5, 6 => 0x20d00a24011b6a8ac9e9afd8e9b32fac9c9afd0a9b22cac9c9afd0a9b22c209c0a25021b22820900a24001b228a8901aa4081b228a8901aa4081b22820900a24001b22820900a24001b22820900a24001b228fffcfffd7bbfefcec9cfbfd7abfa7cec9cdbfd1a9fa3cac9c9afd0a9b22cac9c9afd0a9b22c
  | 5, 7 => 0xec9cdbfd1a9fa3c60904b24101fa3820904a24101f22820d12a26617b6e820d10a26015b6a8acdcbafd6bbb6ecacdcbafd0bbb6ac20902a24013b6a8ac9e9afd8f9b7afa8901aa4091b6a820900a24011b6a8ac9ebafdebbb6ee20d00a24011b6a8ac9ebafdeebb36fa8903aa4683b26820902a24003b228
  | 5, 8 => 0x20914a26105f228e89d5ba71a5fa38a8915aa6185f228ac915ab6185f22860914b26105fa3820914a26105f228ec9edbff9adfa3e20910a26005b228ecdcfbfd7bbfefce8d07ba4793fef8e8907ba4793fef820906a24113f6a8ecdcfbfd1bbfebcec9efbfdfebfb7fe8907ba4783fa7820906a24103f228
  | 5, 9 => 0x33f16a26707f26820d14a26105f228ec9fdbff9edfb3fe89d5ba71a5fa38a89d5aa71a5f228609d4b27125fa38209d4a27125f22820914a26105f228e8915ba6185fa38a8915aa6185f228a8915aa6185f22860914b26105fa3860914b26105fa3820914a26105f22820914a26105f22820914a26105f228
  | 5, 10 => 0x60914b26105fa3820914a26105f228ec9ffbfffeffb7fe8917ba6787fa7820916a26707f26820916a26107f22820d14a26115f6a8ffffdfff9fdffbfe8d15ba6195feb8a8d15aa6195f6a860d14b26115feb833f14e26115f6a820d14a26115f6a820d14a26115f6a820914a26105f228bff17ab6787f268
  | 5, 11 => 0xec9dfbff7affa7ce89d7ba77a7fa78a89d7aa71a7f228609d6b27127fa38209d6a27127f228e8917ba6787fa78e8917ba6187fa38a8917aa6187f22860916b26107fa3820916a26707f268a8917aa6787f26860916b26707fa7820916a26707f26820916a26107f228e8915ba6185fa38a8915aa6185f228
  | 5, 12 => 0xec9efffffbffefeec9edfff9bdfebeac9ebeffebfb6ee20d14a26115f6a820d12a26017b6a8bfff9eff8fdb7afa8d11aa6095b6a8a8d11aa6095b6a820d10a26015b6a820910a26015b6a820d00a26015b6a8bffebeffebfb6eeac9e9eff8bdb6ae23f16a26717f6e820916a26117f6a8ec9ffbfffeffb7f
  | 5, 13 => 0x60914b26115feb860914b26115feb820914a26115f6a8ac915ab6195f6a820914e26115f6a820914a26115f6a8ec9efffffffffffe8907ba6797fef820906a26117f6a8acdebeffebfb6ee20902a26017b6a8ac9e9eff8fdb7afac9c9aff0bdb6aca8901aa6095b6a820900a26015b6a8fffefffffbffefe
  | 5, 14 => 0xec9ffffffffffffec9dfbff7bffefce8917ba6797fef820916a26117f6a8ec9ffffffffffff20916a26717f6e820916a26117f6a8ffffdfff9fdffbf20d14a26115f6a8ec9fdfff9fdffbfec9ddbff1bdfebc209d4a27135f6a8e8915ba6195feb8a8915aa6195f6a8e8915ba6195feb8a8915aa6195f6a8
  | 5, 15 => 0x33f16e26717f6e820d16e26717f6e823f16a26717f6e820d16a26717f6e820d16a26717f6e833f16e26117f6a833f16e26117f6a823f16a26117f6a860d16b26717fef860d16b26117feb820d16a26717f6e873f16b26717fef833f16a26717f6e823f16a26717f6e820d16a26717f6e833f16a26117f6a8
  | 6, 0 => 0x37f16a36117f6a824d16a36117f6a827f16a36117f6a8bbf17aa6797f6e870d16f26717fef873f16f26717fef860d16b26717fef860d16b26117feb860d16b26117feb820d16a26717f6e820d16a26117f6a873f16f26717fef873f16f26117feb873f16f26717fef860d16b26717fef833f16e26117f6a8
  | 6, 1 => 0xfbf17ba77b7fef8e8d17ba6797fef8e8d17ba6797fef837f16a37137f6a8bff17ab6797f6e8acd17ab6797f6e8acd17ab6197f6a824d16a36117f6a8e8d17ba6797fef8e8d17ba6797fef8a8d17aa6797f6e8a8d17aa6197f6a820d16a26717f6e8bff17ab6197f6a837f16e36717f6e837f16a36717f6e8
  | 6, 2 => 0x20d16a27137f6a824d16a36117f6a8f8d17ba77b7fef8fff17bb6797fef8e8d17ba6797fef8a8d17aa6197f6a860d16b26117feb820d16a26717f6e8acd17ab71b7f6a8acd17ab71b7f6a824d16a37137f6a820d16a27137f6a824d16a36117f6a8fff17bb77b7fef8acd17ab71b7f6a8fff17bb71b7feb8
  | 6, 3 => 0xa8d17aa6797f6e8a8d17aa6197f6a8a8d17aa6197f6a820d16a26717f6e820d16a26717f6e820d16a26117f6a8bff17eb6197f6a8bbf17ea6797f6e8bbf17ea6197f6a8bbf17ea6797f6e8a8d17aa6797f6e833f16e26117f6a8ecd17bb77b7fef8fcd17bb71b7feb8bff17ab77b7f6e8acd17ab71b7f6a8
  | 6, 4 => 0xfbfd7fa71b7feb8fbfd7fa77b7fef8e8d17ba6797fef8e8d17ba6797fef8a8d17aa6197f6a8e8d17ba6797fef8e8d17ba6797fef8e8d17ba6797fef8e8d17ba6797fef860d16b26117feb837fd6e37137f6a833fd6e27137f6a8b8d17ea6797f6e8e8d17ba6797fef8bbf17ea6797f6e8e8d17ba6797fef8
  | 6, 5 => 0x20d16a26117f6a820d16a26117f6a820d16a26117f6a820dd6a27137f6a820dd6a27137f6a820d16a26117f6a8f8dd7fa77b7fef8e8dd7ba77b7fef8fcdd7fb71b7feb8f8dd7fa77b7fef8acdd7ab71b7f6a8acdd7ab71b7f6a8fffd7fb71b7feb8f8dd7fa77b7fef8e8dd7ba77b7fef8fbfd7fa77b7fef8
  | 6, 6 => 0x27f16a36717f6e833f16e26717f6e823f16a26717f6e820d16a26717f6e820d16a26117f6a820d16a26117f6a820d16a26117f6a820d16a26717f6e820d16a26117f6a820d16a26117f6a820d16a26117f6a820d16a26117f6a820d16a26717f6e820d16a26717f6e860d16b26717fef820d16a26717f6e8
  | 6, 7 => 0xe8d17ba6797fef8e8d17ba6197feb8fff17bb6797fef873f16f26717fef860d16b26717fef860d16b26717fef860d16b26717fef860d16b26117feb820d16a26117f6a820d16a26117f6a820d16a26117f6a820d16a26117f6a820d16a26117f6a860d16b26117feb8a8d17aa6797f6e8bff17ab6797f6e8
  | 6, 8 => 0x20d16a26117f6a8e8d17ba6797fef8e8d17ba6797fef8e8d17ba6197feb8e8d17ba6797fef8a8d17aa6797f6e8a8d17aa6197f6a8a8d17aa6197f6a820d16a26717f6e860d16b26717fef860d16b26117feb820d16a26717f6e820d16a26717f6e860d16b26117feb860d16b26117feb820d16a26117f6a8
  | 6, 9 => 0xe8d17ba6197feb8bbf17ea6797f6e8a8d17aa6797f6e8a8d17aa6797f6e8a8d17aa6797f6e8a8d17aa6197f6a860d16b26117feb860d16b26717fef860d16b26117feb820d16a26117f6a860d16b26117feb820d16a26117f6a820d16a26117f6a820d16a26117f6a820d16a26117f6a820d16a26117f6a8
  | 6, 10 => 0xacd17ab6197f6a8eff17bb6797fef8fbf17fa6797fef8fbf17fa6797fef8ebf17ba6797fef8fbf17ba6797fef8e8d17ba6797fef8e8d17ba6197feb8a8d17aa6197f6a8a8d17aa6797f6e8a8d17aa6197f6a8e8d17ba6197feb8a8d17aa6197f6a8a8d17aa6197f6a8a8d17aa6197f6a8e8d17ba6797fef8
  | 6, 11 => 0x20d16a26117f6a820d16a26117f6a820d16a26117f6a8fffd7fb77b7fef8fbfd7fa77b7fef8f8dd7fa77b7fef8f8dd7fa71b7feb8a8dd7aa71b7f6a8f8dd7fa71b7feb860dd6b27137feb8fbf17fa6797fef8ecd17bb77b7fef8fff17bb77b7fef8fff17bb6797fef8ecd17bb6797fef8bff17ab6797f6e8
  | 6, 12 => 0x20dd6a27137f6a820dd6a27137f6a860dd6b27137feb833fd6e27737f6e820dd6a27137f6a820dd6a26117f6a860dd6b26117feb820dd6a26117f6a820dd6a26117f6a820dd6a27137f6a8e8d17ba6797fef8a8d17aa6197f6a860d16b26117feb820d16a26117f6a820d16a26717f6e820d16a26117f6a8
  | 6, 13 => 0xa8dd7aa77b7f6e8a8dd7aa77b7f6e8a8dd7aa71b7f6a860dd6b27137feb820dd6a27137f6a820dd6a27137f6a8a8dd7aa6197f6a860dd6b27737fef820dd6a27737f6e820dd6a27137f6a8f8dd7fa71b7feb8a8dd7aa71b7f6a8bffd7ab77b7f6e824dd6a37137f6a860dd6b27737fef860dd6b27137feb8
  | 6, 14 => 0xe8dd7ba77b7fef8a8dd7aa71b7f6a8e8dd7ba71b7feb8
  | _, _ => 0
private def quadLeft (i : Nat) : Nat :=
  ((quadLeftPages (i / 256) (i / 16 % 16)) >>> ((i % 16) * 60)) &&& 0xfffffffffffffff

set_option maxRecDepth 10000 in
private def quadRightPages : Nat → Nat → Nat
  | 0, 0 => 0x1c10820302011101c10820302011101c10820302011101c10820302011101000000200011001000000200011001000000200011000c108201020001000000000000000ff2e95d9ee81b5000d16a26117e4afee2ed29d469aaac101ca5c689554cee9fb4a3336e4f33e7eb187d75fa7d7df14f7caeb0f978
  | 0, 1 => 0x11102542a90515001100002200411001000040210015001000000200011010d12d22986540310c12d60996144300c10820106040300c10820106040300c10820106040300c108201060403101025428905040100025408901040000000400100040100025408901040000000400100040000000000000000
  | 0, 2 => 0x17d13d6af96f55307c11828702a11106001008400a00006001008400a00006001008400a00006001008400a00000000000000000011d12d62b96555311d12d62b96555311102542a94555211d12d62b96555301d10822306451311d12d62b96555321eb087135e075301c10860316055301c108203060513
  | 0, 3 => 0xcf005208620a930c10000002000110c00000000000000c0000000000000028e34a3116a0a2129f34a3336e4f3326e3183954aa20131f32d73bde575321e3083134a031120e3083114a020120220011048020020e3083114a020120e3083114a02012e2a5219468aa200e005208420a82009c14a203220931
  | 0, 4 => 0x11d12d66b9755d711d12d66b9755d700d12826117448700c10824107048700c1082410704871000254489110c400000004001008400000004001008400c10824117048700c1082410704870000000400100841004a5c08901048efe35a3976aab31ef225219668ab30ee225219468aa20e9e34a3136a0b31
  | 0, 5 => 0x6049088400a008d7d13d6af96f553c7c11868716a553c7001048610a150c0000000010a000c6001048410a040c7001008600a110c6001008400a000c10000402100150c0000000000000006001048410a04006001008400a00000d12826117448f00d12826107448f1004a584881108c1014a5c689554ce
  | 0, 6 => 0x1014a5c689150cc1014a5c689554ce17d5bdeef97f5dfc7c1186c717a5d700c10824117a487c700104c611a1d400d12826117e48707c1186c717a5d707c1186c717a5d700c10824117a48700c10824117a487262a105d459a2c40600104c411a0c40600100c401a0841714b5cae90f1581604b5c8c90b048
  | 0, 7 => 0xd12826117e48f16c5bdecd97b4cf16c5bdecd97b4cf00c12824117a48f17c5bdecf93b1dd1604b5ccc91b0cc1604b5ccc91b0cc1604b5ccc91b0cc0604908c401a08c1604b5ccc91b0cc00d12826117448f11d5ade6b9755df1014a5c689554ce1014a5c689554ce1014a5c689554ce1014a5c689150cc
  | 0, 8 => 0xc108201060403202a00110480200c7d1386e717e5df00d12826117e48fd704b5cce91b1dc2e26d29d469aaac00d12826117e48f36e7bdfdddbb2cd17d5bdeef97f5df17d5bdeef97f5df06d5b8ae517e48f07d1386e717e5df01d12826317e59f00d12826117e48f00d10826107e48f00c12824117a48f
  | 0, 9 => 0x1114a5c2a905158cf10520a620e930ce005208420a8201f14f7caeb0f9781914e7c2ab05978d9d16f62bb65d73c9d14a223264d33d9106742ab05970c91042022204930c81042020204820c90042002200930c8004200020082000c12824117a48f00d12826117448700c108241070487000000040010084
  | 0, 10 => 0xcf04d288620a938de14f7cacb0f868de04f7c8cb0b868ce04d288420a828df14f7caeb0f978d914e7c2ab05978d814e7c28b05868c804c2800200828d614b5cac90f048d114a5c2a9051581f14f7caeb0f9781f14f7caeb0f9781e14f7cacb0f8681f14f7caeb0f9781e14f7cacb0f8681614b5cac90f048
  | 0, 11 => 0xdfd5ffeafb6fd7bdfd5ffeafb6fd7bcfc5dae8736ad7bdf14f7caeb0f978df14f7caeb0f978dfd5ffeafb2f979dfd5ffeafb2f979dfd5ffeafb2f979df14f7caeb0f978df14f7caeb0f978df14f7caeb0f978df14f7caeb0f978df14f7caeb0f978de14f7cacb0f868de14f7cacb0f868cf14d28a620e938
  | 0, 12 => 0xdf14f7ceeb1f9fc1014a5c689554ce1014a5c689150cc1014a5c689150cccf10524e631e9f4df14f7caeb0f978ff36f7dbef8fb78fff7fffbffafb79dfd5ffeafb2f979ff36f7dbef8fb78df14f7caeb0f978df14f7caeb0f978dfd5ffeafb6fd7bded5ffeadb6fc6bde14f7cacb4fc6adfd5ffeafb6fd7b
  | 0, 13 => 0xc9d16a26337edbfc8d16a26137ecaf00d16a26117e4afdf14f7ceeb1f9fcdf14f7ceeb1f9fcde04f7cccb1b8ecce04d28c421a8acd814e7c68b55ceed814e7c68b158ecd114a5c6a9151dc1014a5c689554ce1014a5c689554ce1014a5c689150cc1014a5c689150ccdfd5ffeefb7fdff00d16a26117e4af
  | 0, 14 => 0x1e14f78aca0f82819d5efe2bb65d7b18d5efa29a65c2b1814e7c28b0586819d5efa2ba25939383ee7938e85a281814e7828a058281814e7828a05828282ec2910680a2829f34a3336e4f3329fb4a3336e4f3309d14a223264d33283a42130684a20dfd5ffeefb7fdffdfd5ffeefb7fdffced5faae537ecaf
  | 0, 15 => 0x1014a5c689150cc1014a5c689554ce1014a5c689150cc101ca5c689150cc1014a5c689150cc1014a5c689150ccdfd5ffeafb6fd7bdf14f7caeb0f978ff3ef7dbef8fb78ff3ef7dbef8fb7800d16a2611744af00d16a2610744af1814e7868a158ac1014a5c689554ce1014a5c689150cc38f7efb39ea5a29
  | 1, 0 => 0xd114a5c6a9151dc2e26d29d469aaac1fd5ffeefb7fdff08d16a26137ecaf1fd5ffeefb7fdff00d16a26117e4af00d16a26117e4af1e14f7cecb1f8ec2e2ed29d469aaac0e04d28c421a8ac1814e7c68b55cee1814e7c68b158ec11d5ade6b9755df1014a5c689554ce1014a5c689554ce1014a5c689150cc
  | 1, 1 => 0xf1fb2d73bde5753e1eb087135e0753e1eb083134e0713e1eb083134e0713e1eb083134e0713c1c108203060513e02a001104c0602e12a00112480310e02a00110480200c10800002040512c0080000000000020eb083114e0603202a00110480200dfd5ffeefb7fdff00d16a26117e4afdf14f7ceeb1f9fc
  | 1, 2 => 0x27eb183d74fa79726eb183d54fa68700c10824107a48700d12826117448711d12d66b9755d721eb087535f07d701c1086431705d700c10824117048700c10824117048700c10824107048720eb083514f068720eb083514f068700c10824107048700c108241070487202a0015049028400c108241070487
  | 1, 3 => 0xe7eb187975ea753e72a105965ca752e7eb183974ea713e72a1059658a350e62a1019448a200e1eb087135e0753f1efadb5bcf179f00c10824107048700c108241170487e1eb083534f0797c1c10824307059700c10824107048700c108241070487e0eb083514f068700c10824107048727eb187d75fa7d7
  | 1, 4 => 0xc10824117048720eb087515f06c700c1086411704c700c10824117048700c10824117048700c10824117a4870608104c415a4c601c9086431705d701c1086431705d700c10824117048700c10824117048700c108241170487202a005505d06c6e7eb187975ea753e7eb187975ea753c7c11868716a553
  | 1, 5 => 0xe02a0015049028400d12826117e487c7c1186c717a5d700c10824117a487c708104c615a5d6c608104c415a4c6c608100c401a084c108004421505d627eb187d75fa7d727eb187d75fa7d700c10824117a48700c10824117a48727eb187d75fa7d726eb187d55fa6c706c1186c517a4c700c10824117a487
  | 1, 6 => 0xe7eb183d74fa79700c10824107a487e72a105d659a3d4e62a101d449a28400c10824117048700d12826117448700c108241170487e1eb087535f07d7e0eb083515f0687c1c1086431705d7c0c108241170487c1c10824317059700c108241170487e02a005505d06c6e1eb083534f079700c108241070487
  | 1, 7 => 0xe62a105d459a2c4e62a101d449a284e62a101d449a284e62a101d449a284c600100c401a084c0000004001a084e7eb187d75fa7d7e7eb187d75fa7d7e7eb187d75fa7d7c7c1186c717a5d700c10824117a487e7eb187d75fa7d7c6c1182c517a48700c10824117a487e72a105d65da7d6e7eb187d75fa7d7
  | 1, 8 => 0xc7c1182c707a597c6c1182c507a487c1c10824307a59700c10824107a487e72a101d64da796e72a105d659a3d4e72a105d659a3d4e72a105d659a3d4e62a105d459a2c4e72a101d649a39400c10824107a48700c10824117a487e6eb183d54fa687c6c1182c507a48700c10824107a48700c10824107a487
  | 1, 9 => 0xf7eb3d7dfdfb7d7e7eb187d75fa7d7e7eb187d75fa7d7e7eb187d75fa7d7c7c1186c717a5d700c10824117a487e7eb187d75fa7d7e7eb183d74fa797e7eb183d74fa79700c10824107a487e7eb183d74fa797e7eb183d74fa797e7eb183d74fa797e7eb183d74fa797e7eb183d74fa797e0eb083514fa687
  | 1, 10 => 0x1c10824317a59700c10824117a48700c10824117a487e7eb187d75fa7d7e7eb187d75fa7d7c7c1186c717a5d700c10824117a487e7eb187d75fa7d7e7eb187d75fa7d7e7eb187d75fa7d7c7c1186c717a5d700c10824117a487e72a105d65da7d6e72a105d65da7d600c10824117a487e62a105d45da6c6
  | 1, 11 => 0xc0c10824117a487c0c10824117a48720eb083515fa68707c1186c717a5d706c1186c517a4c706c1182c517a48720e3083515fa68706c1182c517a48706c1182c517a48706c1182c517a48700c10824117a48701c10864317a5d701c10824317a59700c10864117a4c700c10864117a4c700c10824117a487
  | 1, 12 => 0xc0c90824117a487c7c1186c717a5d7c7c1186c717a5d7c7c1186c717a5d7c7c1186c717a5d7c6c1186c517a4c7c7c1182c717a597c6c1186c517a4c7c6c1182c517a487c1c10864317a5d7c0c10864117a4c7c0c10824117a48706c1186c517a4c701c10864317a5d7c1c10864317a5d7c1c10824317a597
  | 1, 13 => 0x1c10824317a597e7eb187d75fa7d700c10824117a487e7eb187d75fa7d7e7eb187d75fa7d7e7eb187d75fa7d7e7eb187d75fa7d7e7eb187d75fa7d7e7eb183d75fa797e7eb187d75fa7d7e7eb187d75fa7d7e7eb183d75fa797e7eb187d75fa7d7e6eb183d55fa687e1eb083535fa797e0eb083515fa687
  | 1, 14 => 0xe7eb187d75fa7d7e7eb187d75fa7d700c10824117a487e7eb187d75fa7d700d10826107e48711d12d66b97f5d701d10826317e597f7eb3d7dfdfb7d7d7c13d6cf97b5d710c12d64997b4c7f7eb3d7dfdfb7d7f7eb3d7dfdfb7d7f7eb3d7dfdfb7d710c12d64997b4c7e7eb187d75fa7d700c10824117a487
  | 1, 15 => 0x16c5bdecd97b4cff7eb3d7dfdfb7d7e7eb187d75fa7d7e7eb187d75fa7d7e7eb187d75fa7d7e7eb187d75fa7d7e7eb187d75fa7d7e7eb183d74fa797e7eb183d74fa797e7eb187d75fa7d720e3083515fa687c7c1186c717a5d706c1182c517a48706c1182c517a48706c1182c517a487f7eb3d7dfdfb7d7
  | 2, 0 => 0x28eb4a3116e0e2321fb083334e471321eb083134e071320eb083114e0603202a00110480200e0fb283715fe68f00c10824107a48ff62eb5ddcd9b2ccf7efbdfdfdfb7dff7efbdfdfdfb7dff1ffadf7bdf57dff03ea5d78dd56ce00c12824117a48f17d5bdeef97f5df16c5bdecd97b4cf06c598ac517a48f
  | 2, 1 => 0xc10824107048700c108241070487202a001504d068620eb083514f068700c10824107048700c108241070487212a00152490394202a0015049028400d12826117448720eb083514f068700c10824107048700c10824107048700c10824107048700c10824107048720eb083514f068729eb4a3136e0f33
  | 2, 2 => 0xd10826107448700c10824117048700d12826117448730eb2d759df16c710c12d6499714c710c12d6499714c700c12824117048721eb083534f079701c10824307059700c10824107048700c10824107048720eb083514f068720eb083514f068720eb083514f068700c10824107048700c108241070487
  | 2, 3 => 0x2e2a521d469aaa400c14a2410704a700d12826117e48700c10824107a48726eb183d54fa68706c1182c507a48706c1182c507a48700c10824107a487262a101d449a28431fb2d77bdf57d720fb283715f468711d12d66b9755d701d12826317459701d1286631745d700d12826117448700d108261074487
  | 2, 4 => 0xc10824107a48700c10824117048700c10824117a48720eb083515fa68700c10824107a48700c12824117048f00c14a24107a4a700c14a2410704a700d128261174487e1eb083534f0797c1c10824307059700c10824107048700c108241070487e0eb083514f068700c10824107048700c14a24107a4a7
  | 2, 5 => 0x6c5b8ac517a48f06c1386c517a4cf00c12824117a48f00c10824107a48f00c10824107a48f262e909d449a28c303ea5d78dd56ce00c12824117048f101ca5c689554cec7d1386e717e5d7c6d1382e517e487c7c1186c717a5d700c10824117a48700c10824107a487e6eb183d54fa687c6c1182c507a487
  | 2, 6 => 0xc9d14a223264d33e93a42132684b30e82a42110680a20c7c1386c717a5dfc1c12824317a59f00c12824117a48f37ffbdfffdff7df20fb283715fe68f17d5bdeef97f5df06d5b8ae517e48f01d12826317e59f00d12826117e48f00c12824117a48f36efbdfdddfb6cf20eb283515fa68f16c5bdecd97b4cf
  | 2, 7 => 0xdfd5ffeafb6fd7bfffffffbffeff7bff3ef7dbefcff7afe3ef7dbcfcfe6aefefdab976eaf3bff3ef7dbef8fb78df14f7caeb0f978ee2ed299468aa28f9ffeff3bfe5f7bf9ffeff3bfe5f7be9efcab136e0f3bf1ffadf3bde575bc9d14a263274db700d14a2610744a7e9fb4a3336e4f33e9fb4a3336e4f33
  | 2, 8 => 0xc9d14a26337edb7effb5a7f77feff7c8d14a26137eca7ef3a525f67deff6effb5a3f76fefb7c9d14a26327edb700d14a26107e4a7efeb5a7d77faff7c8c14a24137aca7efeb5a3d76fafb7ef3a521f669ebb4ee3a521f469eaa4c8004204021a8a4c9d14a263374db7fffffffbffeff7bfffffffbffeff7b
  | 2, 9 => 0xdfd5ffeefb7fdff00d16a26117e4afd61cb5cec91f0cc10d5ade699754cf1014a5c689554ce11d5ade6b9755df101ca5c689554ce1014a5c689554ce101ca5c689554ce1014a5c689554ce101ca5c689150cc101ca5c689150cc1014a5c689150ccd9d16f66bb7fdf7e9fb4a3737fefb7cfd15a2e737edb7
  | 2, 10 => 0xd16a26117e4afefefdafd77fafffcec5daac537acaf00c14a24117a4afff3ef7dfef9fbfcee2ed29d469aaacd9d5efe6bb75dffd814e7c68b55ceec8c5caa41370caff93ee7d7af95bfcf83ee7d78f95aec16d5bdeed97f4cf11d5ade6b97f5dff7ffbdfffdff7dff1ffadf7bdf57dff03ea5d78d952cc
  | 2, 11 => 0xff3ef7dfef9fbfcfe3ef7dfcf9faeccec5daac527acaf00c14a24107a4afee2ed29d469aaacee2ed29d469aaacce04d28c421a8acd9d5efe6bb7fdfffffffffffffffffd8d5efe69b7fcefefefdafd77fafffc8c5caa4137acafff3ef7dfef9fbfcfe3ef7dfcf9faecfffffffffffffffdfd5ffeefb7fdff
  | 2, 12 => 0xdfd5ffeefb7fdffded5ffeedb7fcefff3ef7dfefdfffecfd5daae737edbffffffffffffffffdfd5ffeefb7fdff00d16a26117e4afcfd5daae727edbf00d14a26107e4afdec5ffecdb7bcefeeefdabd57faeafcfc5daac737adbfcec5daac537acafefefdabd76fafbfcec5daac527acaf00c14a24107a4af
  | 2, 13 => 0x1d908223064513dfd5ffeefb7fdfff1ffadf7bdf57df1014a5c689554ce101ca5c689150ccdfd5ffeefb7fdffdfd5ffeefb7fdfffffffffffffffffffffffffffffffffffffffffffffffdfd5ffeefb7fdffdfd5ffeefb7fdffdfd5ffeefb7fdffdfd5ffeefb7fdffdfd5ffeefb7fdff00d16a26117e4af
  | 2, 14 => 0xf82a67518f81a60e82a42110680a20e9fb4a3336e4f33c9d94a223264d33e1fb083334e4713c1d108223064513e03a001304c4602c91842022244d32c81842020244c22c80842000200820c1180002204451229fb4a3336e4f3329fb4a3336e4f3329fb4a3336e4f3328fb4a3316e4e2320fb083314e4603
  | 2, 15 => 0xe9fb4a3336e4f33e9fb4a3336e4f33e9fb4a3336e4f33c9d14a223264d33e9fb4a3336e4f33e9fb4a3336e4f33e9fb4a3336e4f33e93a421326c4f32e83a421306c4e22e9fb4a3336e4f33e9fb4a3336e4f33e9eb4a3136e0f33e9eb4a3136e0f33e93a42132684b30e92a42112680b30e8eb4a3116e0e23
  | 3, 0 => 0xd14a2610744a700d14a2610744a7e8eb4a3516f0ea700c14a2410704a7f9ffeff3bfe5f7bf9ffefb3bee5f3be82ec2910680a28e9fb4a3336e4f33e9fb4a3336e4f33effb5a3b76eef33e9fb4a3336e4f33f9fb6f73bfe5f73e9fb4a7337e4f73f9fb6f73bfe5f73e9fb4a3336e4f33f9fb6f33bee5f33
  | 3, 1 => 0xc8d14a261274ca7c1d14a2630745b700d14a2610744a700d14a2610744a700d14a2610744a7e9fb4a3736f4fb7c9d14a263274db700d14a2610744a7e8eb4a3516f0ea7e8eb4a3516f0ea7c8c14a241270ca700c14a2410704a7e82a42150690aa400d14a2611744a7e9fb4a3736f4fb7c9d14a263274db7
  | 3, 2 => 0x282ec2950690aac00d16a2610744af101ca5c689554ce101ca5c689554ce101ca5c689554cef9fb6f77bff5ff7e8fb6a3717f4ea7d9d16f66bb75df7c9d16a263374db7c8d16a261374ca700d16a2611744a700d14a2610744a7e9fb4a3736f4fb7e9fb4a3736f4fb7e8fb4a3716f4ea7c9d14a263274db7
  | 3, 3 => 0xd16a2610744af00d16a26107e4af2e2ed29d469aaac39ffeff7bff5fff19d5efe6bb75dff08d5eaa61374caf01d16a6631745ff00d16a2611744af00d16a2611744af00d16a2610744af38ffefb79ef5eaf28fb6a3716f4eaf08d5eaa61274caf08d16a261274caf00d16a2610744af00d14a2610744af
  | 3, 4 => 0x30ffadf39de564beffb5a7b77eef73effb5a7b77eef73effb5a3b76eef33ef2a5259678ab70ef2a5219668ab30ee2a5219468aa20e9fb4a7337e4f7300d16a2611744aff9ffefb7bef5fbfd9d5efa6ba75dbfc9d16a263274dbfc1d16a2630745bf00d16a2610744af00d14a2610744afe8fb6a3716f4eaf
  | 3, 5 => 0xfffffffbffeff7bfffffffbffeff7bff3ef7dbefcff7afe3ef7dbcfcfe6aefffdabb76eef3bfffffffbffeff7bff3ef7dbef8fb78ef3ed29b668eb38ee2ed299468aa28fffffffbffeff7bf9ffeff3bfe5f7bf83ee7d38fc5e6ae9ffcab336e4f3bdfddffeafb6fd7bf63eb5dbcdcf64af1ffadf3bde575b
  | 3, 6 => 0xee2a521d469aaa4ee2a521d469aaa4effb5a7f77feff7cfd15a6e737edf700d14a26117e4a700d14a26117e4a7effb5a3f76fefb700d14a26107e4a7ee2a521d469aaa400d14a2611744a700d14a2611744a700d14a2611744a7e8eb4a3517f0ea7c8c94a24137aca7fffffffbffeff7bfffffffbffeff7b
  | 3, 7 => 0xe0fb4a3714fe6a7cfd15a2e727edb7ced15a2e527eca7c9d14a26327edb7c6d15a2e507e4a700d14a26107e4a7ee3a521f46deea6effb5a7f77feff7e9fb4a3737fefb7efeb5a7d77faff7eeeb5a3d57faea7e9eb4a3537fafb7e8eb4a3517faea7efeb5a3d76fafb7e8eb4a3516faea700c14a24107a4a7
  | 3, 8 => 0x101ca5c689150ccc7d15a6e717e5f700d14a26107e4a7effb5a7f77feff7effb5a3f77fefb700d14a26117e4a7effb5a7f77feff7cfd15a6e737edf700d14a26117e4a7effb5a7f77feff7cfd15a6e737edf700d14a26117e4a700d14a26107e4a7effb5a3f76fefb7effb5a3f76fefb7e8fb4a3716feea7
  | 3, 9 => 0xdfd5ffeefb7fdff00d16a26117e4afced5daae527ecaf00d14a26107e4affffffffffffffffefefdafd77fafffeeefdabd57faeafee2ed29d469aaacee2ed29d469aaacdfd5ffeefb7fdfff83ee7d78fd5eeef83ee7d78f95aec101ca5c689554ce101ca5c689554ce1014a5c689554ce101ca5c689554ce
  | 3, 10 => 0x1014a5c689554ce101ca5c689150cc101ca5c689150cc101ca5c689150cc101ca5c689150cc101ca5c689150cc101ca5c689150cc101ca5c689554ce101ca5c689554ce101ca5c689150cc101ca5c689150ccfffffffffffffffdfd5ffeefb7fdffdfd5ffeefb7fdff00d16a26117e4affffffffffffffff
  | 3, 11 => 0x101ca5c689554ce101ca5c689554ce303ea5d78dd56ce101ca5c689554ce101ca5c689554ce101ca5c689554ce101ca5c689554ce10ddade699754cf101ca5c689554ce101ca5c689554ce101ca5c689554ce1014a5c689554ce00d10826107448f10ddade699754cf101ca5c689554ce101ca5c689554ce
  | 3, 12 => 0x11ddade6b9755df00d12826117448f111ca5c6a9555de111ca5c6a9555de00d12826117448f00d12826117448f10ddade699754cf10d5ade699754cf00d12826117448f10ddade699754cf00d12826117448f10ddade699754cf00d12826117448f10ddade699754cf101ca5c689554ce101ca5c689554ce
  | 3, 13 => 0x101ca5c689554ce11ddade6b9755df00d92826117448f11d5ade6b9755df00d5a8a6117448f01d12826317459f01d1286631745df11d12d66b9755df00d12826117448f00d12826117448f11ddade6b9755df11d5ade6b9755df00d12826117448f11ddade6b9755df11d5ade6b9755df00d12826117448f
  | 3, 14 => 0x17d5bdeef97f5df00d12826117e48f00d12826117e48f363eb5dfcddf6ce161cb5cec95f4ce161cb5cec95f4ce060c908c401a08c00d12826117e48f161cb5cec95f4ce161cb5cec95f4ce161cb5cec95f4ce00d12826117448f00d12826117448f303ea5d78dd56ce101ca5c689554ce101ca5c689554ce
  | 3, 15 => 0xd16a26117e4af1e1cf7cecb5fcee19ddefe6bb75dff19d5efe6bb75dff00d16a2611744af00d16a2611744af00d16a2611744af10ddade699754cf00d12826117448f101ca5c689554ce303ea5d78dd56ce303ea5d78dd56ce10ddade699754cf303ea5d78dd56ce17ddbdeef97f5df00d92826117e48f
  | 4, 0 => 0x30ffadf79df56cf10d5ade699754cf00d12826117448f303ea5d78dd56ce30ffadf79df56cf303ea5d78d952cc00d12826117e48f00d12826117448f30ffadf79df56cf10d5ade699754cf00d12826117448f31ffadf7bdf57df30ffadf79df56cf00d12826117448f303ea5d78dd56ce30ffadf79df56cf
  | 4, 1 => 0xd12826117448f00d12826117448f30ffadf79df56cf20fb283715f468f10d5ade699754cf00d5a8a6117448f00d12826117448f00d1286611744cf00d12826117448f00d12826117448f303ea5d78dd56ce00d10826107448f202e8095049028c30ffadf79df56cf00d12826117448f30ffadf79df56cf
  | 4, 2 => 0x2e2ed29d469aaac2e2ed29d469aaac00d16a2611744af38ffeff79ff5eef18d5efe69b75cef00d16a6611744ef00d16a2611744af383ee7d78fd5eee00d12826117e48f36ffbdffddff6cf16d5bdeed97f4cf00d12826117e48f00d12826117e48f31ffadf7bdf57df11d5ade6b9755df00d5a8a6117448f
  | 4, 3 => 0xd71cb5cee95f5ded71cb5cee95f5ded61cb5cec95f4ced61cb5cec91f0ccc60c908c401a08cd1ddade6b9755dfd11ca5c6a9555ded01ca5c689554ced11ca5c6a9151dc00d16a26117e4af00d16a26117e4af3effffffdfffeef1ed5ffeedb7fcef08d16a26137ecaf06d17a6e517e4ef00d16a26117e4af
  | 4, 4 => 0xdf1cf7ceeb5fdfede1cf7cecb5fceecf1cd28e625edbece0cd28c421a8acde1cf7cecb5fceec9d16a263374dbf00d16a2611744af00d16a2611744afd91ce7c6ab55dfed91ce7c6ab55dfed81ce7c68b55ceed81ce7c68b158ecc80cc28402108acc7d1386e717e5df00d12826117e48f00d12826117e48f
  | 4, 5 => 0xc0048084001008cdfd5ffeefb7fdff00d16a26117e4afdfd5ffeefb7fdff00d16a26117e4afdf1cf7ceeb5fdfedfddffeefb7fdffdfd5ffeefb7fdffced5faae537ecaf00d16a26117e4afdfd5ffeefb7fdff00d16a26117e4afdfd5ffeefb7fdff00d16a26117e4afdf1cf7ceeb5fdfedf1cf7ceeb5fdfe
  | 4, 6 => 0xc1d12826317459fc1d12826317459f00d12826117448ff13ea5d7add57def0ffadf79df56cff03ea5d78dd56ced01ca5c689554cef1ffadf7bdf57df00d10826107448ff1ffadf7bdf57df00d12826117448f00c10824107048ff13ea5d7ad953dcf03ea5d78d952ccf03ea5d78d952cce02e8095049028c
  | 4, 7 => 0xf7ffbdfffdff7df00d12826117e48ff63eb5dfcddf6ce00d12826117448f00d12826117448ff1ffadf7bdf57df00d12826117448ff1ffadf7bdf57dff1ffadf7bdf57dff0ffadf79df56cfd1ddade6b9755dfd0ddade699754cfe0fb283715f468fe0fb283715f468fd1d5ade6b9755dfc0d5a8a6117448f
  | 4, 8 => 0xd12826117e48ff1ffadf7bdf57df00d12826117448ff1ffadf7bdf57dff0ffadf79df56cff7ffbdfffdff7dfd7ddbdeef97f5df00d12826117e48ff7ffbdfffdff7dfd7d5bdeef97f5df00d12826117e48ff73eb5dfeddf7de00d12826117e48ff63eb5dfcddf6cef7ffbdfffdff7dfd7d5bdeef97f5df
  | 4, 9 => 0xfffffffffffffffdfd5ffeefb7fdff00d16a26117e4afced5faae537ecaf00d16a26117e4afefefdabd76fafbf00c14a24107a4afee2ed29d469aaacd9ddefe6bb75dffc9d16a263374dbf00d16a2611744aff9ffeff7bff5fffd8ddefe69b75ceff83ee7d78fd5eeed81ce7c68b55ceec7d1386e717e5df
  | 4, 10 => 0xd14a2610744afe9efcab536f0fbf00c14a2410704aff83ee7d78f95aecf93ee7d7af95bfcf83ee7d78f95aec00c14a2410704aff83ee7d78f95aece82ec2950690aacc804c28402108acdfddffeefb7fdffdfd5ffeefb7fdffdfd5ffeefb7fdff00d16a26117e4afff3ef7dfefdfffeee2ed29d469aaac
  | 4, 11 => 0xf9ffeff7bff5ffff9ffeff7bff5fffe8fb6a3717f4eaf00d16a2611744aff93ee7d7afd5ffef93ee7d7afd5ffef8ffeff79ff5eeff8ffeff79ff5eef00d16a2611744aff8ffeff79ff5eeff83ee7d78fd5eeed81ce7c68b55ceed814e7c68b55ceed9d5efe6bb75dfff83ee7d78fd5eeec9d5caa63274dbf
  | 4, 12 => 0xe8fb6a3717f4eafe0fb6a3715f46afd9d5efe6bb75dffd8d5efe69b75cefc9d5eaa63374dbfc8d5eaa61374cafc9d16a263374dbfc8d16a261374cafc1d16a6631745ffc0d16a2611744afc1d16a2631745bf18d5efa69b75caf10d5efe699754ef11d16f66b9755ff10d16f6699754ef00d16a2611744af
  | 4, 13 => 0xd16a2611744aff9ffeff7bff5fffe8fb6a3717f4eafd9d5efe6bb75dff10d16f6699754ef00d16a2611744af00d16a2611744af00d16a2611744af11d16f66b9755ff00d16a2611744af00d16a2611744aff9ffeff7bff5ffff9ffeff7bff5ffff9ffeff7bff5fffe8ffeab717f4eafe9fb6a3737f4fbf
  | 4, 14 => 0xd14a26107e4afee2ed29d469aaac00d16a2611744af00d16a2611744aff9ffeff7bff5fffd9d5efe6bb75dffc9d16a263374dbf00d16a2611744af00d16a2611744af00d16a2611744afe8fb6a3717f4eaf00d16a2611744af00d14a2610744af00c14a2410704af00d16a2611744af00d16a2611744af
  | 4, 15 => 0xefffdabf76fefbfcfd5daae727edbf00d14a26107e4afff3ef7dfef9fbfcfe3ef7dfcf9faecee2ed29d469aaacee2ed29d469aaacce04d28c421a8acfffffffffffffffdfd5ffeefb7fdffc7d17a6e717e5ff00d16a26117e4afc6d17a2e517e4af00d16a26117e4affe3ef7dfcfdfeeeefffdabf76fefbf
  | 5, 0 => 0xd9d5efe6bb7fdffc9d16a26337edbfc7d17a6e717e5ff16d5ffeed97f4ef06d17a2e517e4af00d16a26117e4affffffffffffffffeefffabf57feeafdfd5ffeefb7fdffcfd5faae737edbfced5faae537ecaf00d16a26117e4afff3ef7dfefdfffefe3ef7dfcfdfeeedfd5ffeefb7fdff00d16a26117e4af
  | 5, 1 => 0xd16a26117e4affffffffffffffffdfd5ffeefb7fdff00d16a26117e4affe3ef7dfcfdfeeeee2ed29d469aaacee2ed29d469aaacfffffffffffffffdfd5ffeefb7fdff00d16a26117e4afffffffffffffffffffffffffffffffeefffabf57feeafe8fb6a3717feeafdfd5ffeefb7fdffced5faae537ecaf
  | 5, 2 => 0xfe2ef79dce9baacee2ed29d469aaacefefdabd76babbdef2ed29d669abbceeefdabd56baaadee2ed29d469aaacee2ed29d469aaacee2ed29d469aaacee2ed29d469aaacee2ed29d469aaacfffffffffffffffdfd5ffeefb7fdff00d16a26117e4afee2ed29d469aaacfffffffffffffff06d17a2e517e4af
  | 5, 3 => 0xcec5daac527acaf00c14a24107a4af00c14a24117a4afeeefdabd56faeafcec5daac527acaf00c14a24107a4af00c14a24107a4affe3ef7dfcf9faecfe3ef79fce9faacee2ed29d469aaacee2ed29d469aaacfe2ef7ddcf9baecee2ed2dd479aaecfe2ef7ddcf9baecee2ed29d469aaacfe2ef79dce9baac
  | 5, 4 => 0xfeeffffddffbeefe8eb6a3517faeafdec5ffecdb7bcefcec5faac537acafc8c16a24137acaf00c16a24117a4af00c14a24107a4afeeefdabd56faeafeeefdabd56faeafe8eb4a3516faeafcec5daac527acafc8c14a24127acafc6c15a2c507a4af00c14a24107a4af00c14a24107a4afeeefdabd56faeaf
  | 5, 5 => 0xef3ed29f669ebbcef3ed29f669ebbcee3ed29f469eaacef2ed2dd679abfcef2ed29d679abbcee2ed29d479aaacef2ed2dd679abfcee2ed2dd479aaecef2ed29d669abbc00d16a26117e4affeffffbfdeffeafded5ffaeda7fcafced5faae527ecafc6d17a2e507e4af00d16a26107e4af00d14a26107e4af
  | 5, 6 => 0xc14a24107a4afefefdabd76fafbfefefdabd76fafbfeeefdabd56faeafe8eb4a3516faeafe0eb4a3514fa6afcfc5daac727adbfcec5daac527acafc9c14a24327adbfc1c14a24307a5bf00c14a24107a4afff3ef7dfef9fbfcff3ef7dfef9fbfcff3ef7dfef9fbfcff3ef7dfef9fbfcfe3ef7dfcf9faec
  | 5, 7 => 0xefffdabf76fefbfc9d14a26327edbf00d14a26107e4afc7c15a6c717a5ff00c14a24107a4afefefdafd77fafffefefdabd77fafbf00c14a24117a4afefefdafd77fafffcfc5daec737adff00c14a24117a4afef2ed2dd67daffe00c14a24117a4afefefdafd77fafffcfc5daec737adff00c14a24117a4af
  | 5, 8 => 0xc1d14a26307e5bf08d5caa6127ecaf06d5daae507e4af06d15a2e507e4af01d14a26307e5bf00d14a26107e4afef3ed29f66defbe00d14a26107e4affffffffffffffffdfd5ffeefb7fdffdfd5ffeefb7fdff00d16a26117e4afefffdabf77fefbffffffffffffffffdfd5ffeefb7fdff00d16a26117e4af
  | 5, 9 => 0xd14a26107e4af00d14a26107e4afefffdabf76fefbfefffdabf76fefbfeeffdabf56feeafe9fb4a3736fefbfe8fb4a3716feeafe0fb4a3714fe6afcfd5daae727edbfced5daae527ecafced5daae527ecafc9d5caa6327edbfc9d14a26327edbfc8d14a26127ecafc7d15a2e707e5bfc6d15a2e507e4af
  | 5, 10 => 0xd9d5efe6bb7fdff00d16a26117e4afefffdaff77fefffcfd5daee737edffc7d15a6e717e5ff00d14a26117e4af00d16a26107e4afefffdabf76fefbfcfd5daae727edbfced5daae527ecafc9d14a26327edbf00d14a26107e4af00d14a26107e4af00d14a26107e4af00d16a26107e4af06d15a2e507e4af
  | 5, 11 => 0xffffffffffffffffffffffffffffffeefffabf57feeafe9fb6a3737fefbfe8fb6a3717feeafdfd5ffeefb7fdffcfd5faae737edbfced5faae537ecafc9d16a26337edbfc7d17a6e717e5ff16d5ffeed97f4ef11d16f66b97f5ff10d16f66997f4ef00d16a26117e4afdfd5ffeefb7fdffded5ffeedb7fcef
  | 5, 12 => 0xff3ef7dfefdfffeff3ef7dfefdfffeff3ef7dfefdfffe00d16a26117e4af00d16a26117e4affeffffffdfffeefded5ffeedb7fcefced5faae537ecaf00d16a26117e4af00d16a26117e4af00d16a26117e4affe3ef7dfcfdfeeefe3ef7dfcfdfeee00d14a66117e4ef00d14a26117e4affffffffffffffff
  | 5, 13 => 0xd9d5efe6bb7fdffc9d16a26337edbfc7d17a6e717e5ff06d17a2e517e4af10d16f66997f4ef00d16a26117e4affffffffffffffffdfd5ffeefb7fdff00d16a26117e4affffffffffffffff00d16a26117e4afffffffffffffffffffffffffffffffdfd5ffeefb7fdff00d16a26117e4afff3ef7dfefdfffe
  | 5, 14 => 0xffffffffffffffffffffffffffffffdfd5ffeefb7fdff00d16a26117e4affffffffffffffffc7d17a6e717e5ff00d16a26117e4affffffffffffffff00d16a26117e4afffffffffffffffffffffffffffffffe8fb6a3717feeafdfd5ffeefb7fdffded5ffeedb7fcefcfd5faae737edbfced5faae537ecaf
  | 5, 15 => 0x10d16f66997f4ef10d16f66997f4ef00d16a66117e4ef10d16f66997f4ef00d16a66117e4ef10d16f26997f4af00d16a26117e4af00d16a26117e4af01d16a26317e5bf01d16a26317e5bf01d16a26317e5bf00d16a26117e4af00d16a26117e4af00d16a26117e4af00d16a26117e4af00d16a26117e4af
  | 6, 0 => 0xd16a26117e4af00d16a26117e4af00d16a26117e4af00d16a26117e4af11d16f66b97f5ff11d16f66b97f5ff11d16f66b97f5ff11d16f66b97f5ff01d16a26317e5bf01d16a66317e5ff01d16a26317e5bf10d16f66997f4ef10d16f26997f4af10d16f26997f4af10d16f66997f4ef00d16a26117e4af
  | 6, 1 => 0x8d16a26137ecaf0ed17a2e537ecaf09d16a26337edbf00d16a26117e4af06d17a2e517e4af06d17a2e517e4af06d17a2e517e4af06d17a2e517e4af17d17f6ef97f5ff07d17a2e717e5bf06d17a2e517e4af06d17a2e517e4af06d17a2e517e4af00d16a26117e4af10d16f66997f4ef00d16a26117e4af
  | 6, 2 => 0xe8f36a3717feeafe6f37a3f55fe6afcfd17a2e737edbfcfd17a2e737edbfcfd17a2e737edbfced17a2e537ecafc9d16a26337edbfc7d17a2e717e5bf28f36a3717feeaf26f37a3f55fe6af20f36a3715fe6af20f36a3715fe6af20f36a3715fe6af0ed17a2e537ecaf0ed17a2e537ecaf08d16a26137ecaf
  | 6, 3 => 0x16d5ffeed97f4ef16d5ffeed97f4ef06d5faae517e4af07d17a6e717e5ff06d17a6e517e4ef06d17a2e517e4af10d5efa6997f4af10d5efe6997f4ef10d5efa6997f4af10d5efa6997f4af10d5efe6997f4ef00d16a26117e4afeff37a3f77fefbfeef37a3f57feeafeef37a3f57feeafeef37a3f57feeaf
  | 6, 4 => 0x18d5efa69b7fcaf18d5efa69b7fcaf1fd5ffeefb7fdff1ed5ffeedb7fcef0ed5faae537ecaf1ed5ffaedb7fcaf19d5efe6bb7fdff18d5efe69b7fcef19d5efa6bb7fdbf09d16a26337edbf00d16a26117e4af00d16a26117e4af16d5ffeed97f4ef17d5ffeef97f5ff16d5ffeed97f4ef17d5ffeef97f5ff
  | 6, 5 => 0xc1d16a26317e5bfc0d16a26117e4afc0d16a26117e4af28fb6a3717feeaf20fb6a3715fe6af20fb6a3715fe6af1ed5ffeedb7fcef1ed5ffeedb7fceffef7ffbfdfffeafdfd5ffaefb7fdbf28f7eab717feeaf0ed5faae537ecaf18d5efa69b7fcaf19d5efe6bb7fdff19d5efe6bb7fdff18d5efe69b7fcef
  | 6, 6 => 0xc7d17a6e717e5ffd7d17f6ef97f5ffc7d17a6e717e5ffc7d17a6e717e5ffc7d17a6e717e5ffc6d17a6e517e4efc7d17a2e717e5bfc6d17a6e517e4efc6d17a2e517e4afc1d16a66317e5ffc0d16a66117e4efc0d16a26117e4af06d17a6e517e4ef01d16a66317e5ffd1d16f66b97f5ffc1d16a66317e5ff
  | 6, 7 => 0xd9d5efe6bb7fdffd9d5efa6bb7fdbfcfd17a2e737edbfd9d16f66bb7fdffd9d16f66bb7fdffc9d16a66337edffc9d16a26337edbfc9d16a26337edbfc8d16a26137ecafc9d16a26337edbfc8d16a26137ecafc1d16a26317e5bfc0d16a26117e4af01d16a26317e5bfd6d5ffeed97f4efc7d17a6e717e5ff
  | 6, 8 => 0xc0d5eaa6117e4af1ed5ffeedb7fcef19d5efe6bb7fdff18d5efe69b7fcef17d5ffeef97f5ff16d5ffeed97f4ef16d5ffeed97f4ef06d5faae517e4af16d5ffeed97f4ef11d5efe6b97f5ff11d5efe6b97f5ff11d5efe6b97f5ff10d5efe6997f4efcfd17a6e737edffcfd17a2e737edbfced17a2e537ecaf
  | 6, 9 => 0xded5ffaedb7fcafded5ffeedb7fcefded5ffeedb7fcefced5faee537ecefced5faae537ecafced5faae537ecafdfd5ffeefb7fdffd9d5efe6bb7fdffd9d5efe6bb7fdffd8d5efe69b7fcefc9d5eaa6337edbfc8d5eaa6137ecafd7d5ffeef97f5ffd6d5ffeed97f4efd1d5efe6b97f5ffd0d5efe6997f4ef
  | 6, 10 => 0xced5faae537ecafdfd5ffeefb7fdffdfd5ffeefb7fdffdfd5ffeefb7fdffdfd5ffeefb7fdffdfd5ffeefb7fdffdfd5ffeefb7fdffdfd5ffeefb7fdffdfd5ffeefb7fdffded5ffeedb7fcefded5ffeedb7fcefcfd5faae737edbfced5faae537ecafcfd5faee737edffcfd5faae737edbfded5ffeedb7fcef
  | 6, 11 => 0xe1fb6a3735fe7bfe0fb6a3715fe6afc0d96a26117e4afdfd5ffeefb7fdffdfd5ffeefb7fdffdfd5ffeefb7fdffded5ffaedb7fcafced5faae537ecafd9d5efa6bb7fdbfc9d16a26337edbfdfd5ffeefb7fdfffff7fffffffffffdfd5ffeefb7fdffdfd5ffeefb7fdffdfd5ffeefb7fdffced5faae537ecaf
  | 6, 12 => 0xe8fb6a3717feeafe9fb6a3737fefbfe8fb6a3717feeaff8fb6f779fffeefe8fb6a3717feeafe0fb6a3715fe6afc9d96a26337edbfc8d96a26137ecafc0d96a26117e4af20fb6a3715fe6affffffffffffffffeefffabf57feeafe9fb6a3737fefbfe8fb6a3717feeafe7fb7a7f75fe7ffe6fb7a3f55fe6af
  | 6, 13 => 0xeffffaff77feffffeffffffdfffeefeefffabf57feeaff9ffeff7bfffffff8ffeff79fffeefe8ffeab717feeafceddfaae537ecafeffb7a7f77fefffeffb7a7f77fefffeefb7a3f57feeaff8ffefb79fffeafe8ffeab717feeafeefb7a3f57feeafe8fb6a3717feeaff9fb6f77bffffffe9fb6a3737fefbf
  | 6, 14 => 0xffffffffffffffffeffffffdfffeefeffffabf77fefbf
  | _, _ => 0
private def quadRight (i : Nat) : Nat :=
  ((quadRightPages (i / 256) (i / 16 % 16)) >>> ((i % 16) * 60)) &&& 0xfffffffffffffff

private def wireCount : Nat := 1763
private def cachedWire (i : Nat) : Nat × Nat × Nat := (quadWire i, quadLeft i, quadRight i)
private def badWire (i : Nat) : Bool := !(cachedWire i == decorated testPairs (quadWire i))
private def liftedWire (i : Nat) : Nat × Nat × Nat :=
  if i < wireCount then cachedWire i else decorated testPairs (quadWire i)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem wireChecked0 : ∀ i, 0 ≤ i → i < 96 → badWire i = false :=
  checkRange 0 96 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem wireChecked1 : ∀ i, 96 ≤ i → i < 192 → badWire i = false :=
  checkRange 96 192 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem wireChecked2 : ∀ i, 192 ≤ i → i < 288 → badWire i = false :=
  checkRange 192 288 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem wireChecked3 : ∀ i, 288 ≤ i → i < 384 → badWire i = false :=
  checkRange 288 384 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem wireChecked4 : ∀ i, 384 ≤ i → i < 480 → badWire i = false :=
  checkRange 384 480 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem wireChecked5 : ∀ i, 480 ≤ i → i < 576 → badWire i = false :=
  checkRange 480 576 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem wireChecked6 : ∀ i, 576 ≤ i → i < 672 → badWire i = false :=
  checkRange 576 672 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem wireChecked7 : ∀ i, 672 ≤ i → i < 768 → badWire i = false :=
  checkRange 672 768 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem wireChecked8 : ∀ i, 768 ≤ i → i < 864 → badWire i = false :=
  checkRange 768 864 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem wireChecked9 : ∀ i, 864 ≤ i → i < 960 → badWire i = false :=
  checkRange 864 960 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem wireChecked10 : ∀ i, 960 ≤ i → i < 1056 → badWire i = false :=
  checkRange 960 1056 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem wireChecked11 : ∀ i, 1056 ≤ i → i < 1152 → badWire i = false :=
  checkRange 1056 1152 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem wireChecked12 : ∀ i, 1152 ≤ i → i < 1248 → badWire i = false :=
  checkRange 1152 1248 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem wireChecked13 : ∀ i, 1248 ≤ i → i < 1344 → badWire i = false :=
  checkRange 1248 1344 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem wireChecked14 : ∀ i, 1344 ≤ i → i < 1440 → badWire i = false :=
  checkRange 1344 1440 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem wireChecked15 : ∀ i, 1440 ≤ i → i < 1536 → badWire i = false :=
  checkRange 1440 1536 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem wireChecked16 : ∀ i, 1536 ≤ i → i < 1632 → badWire i = false :=
  checkRange 1536 1632 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem wireChecked17 : ∀ i, 1632 ≤ i → i < 1728 → badWire i = false :=
  checkRange 1632 1728 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem wireChecked18 : ∀ i, 1728 ≤ i → i < 1763 → badWire i = false :=
  checkRange 1728 1763 (by decide +kernel)

private theorem wireCheckedAll : ∀ i < wireCount, badWire i = false := by
  intro i hi
  exact (joinRange (joinRange (joinRange (joinRange wireChecked0 wireChecked1) (joinRange wireChecked2 wireChecked3)) (joinRange (joinRange wireChecked4 wireChecked5) (joinRange wireChecked6 (joinRange wireChecked7 wireChecked8)))) (joinRange (joinRange (joinRange wireChecked9 wireChecked10) (joinRange wireChecked11 (joinRange wireChecked12 wireChecked13))) (joinRange (joinRange wireChecked14 wireChecked15) (joinRange wireChecked16 (joinRange wireChecked17 wireChecked18))))) i (Nat.zero_le _) hi

private theorem liftedWire_eq (i : Nat) : liftedWire i = decorated testPairs (quadWire i) := by
  unfold liftedWire
  split
  · rename_i hi
    apply beq_iff_eq.mp
    exact Bool.eq_true_of_not_eq_false' (wireCheckedAll i hi)
  · rfl

private def bankIndexKey (ws : List Nat) (budget : SkipFour) : Nat :=
  ws.foldl (fun h w =>
    let mix := (((w ^^^ (w >>> 11) ^^^ (w >>> 33)) * 2654435761) &&& 0xffffffff)
    h + (mix ^^^ (mix >>> 12)))
    (budget.1 * 1000453 + budget.2.1 * 512857 + budget.2.2.1 * 1073693 + budget.2.2.2 * 786433) &&& 0xffffffff

set_option maxRecDepth 10000 in
private def cut5FingerprintPages : Nat → Nat → Nat
  | 0, 0 => 0x5c982bb9841a27aef812ec83a16ceb43d40f1c47f74f8bcd756391550b85994bc60b8bdd1db688c68149
  | 0, 1 => 0x7ba93c29022acbc2ce7675d8d0c4a540b1a22006cd85ab54a85254a655827c65a18e3302835944f83f59
  | 0, 2 => 0x9d052339ff709df641db4e7567c190b6112c85fe2d3768d731ebf8280e4465213222ecd0b4b51987380d
  | 0, 3 => 0xa96a636710d8f093df41051446bfdf7744ce68cd1b2ede3c785348e9b2d967fd9eb20976188a44d4e4e2
  | 0, 4 => 0xfc44e913714021113a85809bb7d9bdefb50164c692ae743a8ba93fa3ca6e3cc2d8a5e4534fc2a7d8ac12
  | 0, 5 => 0xaa7e54c5d1126e56e1aa8139a6d715907f44bb6b0e640ba3f5bbcf8ce1051602b96ee201234b3c182624
  | 0, 6 => 0x9074ae57447f9b0d073317309bff56a9a80d8e6ca9bf28b0a04c33551a8fc6bf82611078d5c0b29260bb
  | 0, 7 => 0x1aaf8f0ed12e5e943ae89195924e43240c4b1b4025d050ff22dc1a65020dbe395994ac5cfcfa1a8f3faa
  | 0, 8 => 0x7779d88f81007e6e6fa3bdc6dc25bc76b7d980af7dac55d139b6f8b65aa30420d834ebc6bbfde0528b6a
  | 0, 9 => 0xd78caea501f48fef508b879eb67e8bf804c24d553c7728512d02e244080dfc62f6f424316d09665377c2
  | 0, 10 => 0xf4ba6c369bf480611e5accc14c1a7e1f5dcfcd02ac9098c5e9f850b02da1ec1e57b442f3ca7d467f32f0
  | 0, 11 => 0x64c02fb3933cdfd6d9fa843f62ca335ac7f27a29461eabbdd646401964a6ca78d0e21b0163bac0b69ee8
  | 0, 12 => 0xe3e4860d8abdcaa31279ac0b471dcb8f63e0d388fb00796427e563dc5c0913b63c8775b7ae0aada22787
  | 0, 13 => 0x8a66873c046b799f5b8d2b33232a1a2f8f4afdeedf52736c96369b61ea7d0b4be1df951fefe00770abd6
  | 0, 14 => 0x614f90a87123de6d1ea86c601b1ea1d57455c6229ad952bb48b983b43dad6c5d00dd17b5289cf33d0fc6
  | 0, 15 => 0xfe2f53aafd071ab174a7b6d057fffe156c3f27a9cc0d83497cbb9cbdd7618e904e8abdeeacded0782fe2
  | 1, 0 => 0xc859df410ce9d11b89dbb69edba79a0cc3bd4d3070f4e92dbe9eed66e8e24b8dcfeaf40c7aaed0aa09f7
  | 1, 1 => 0x542af5254755d9f4199b89860f6d32009412effe9d4a01e1eb60fb0ed471897b34490416d1b192b1f3ab
  | 1, 2 => 0x511191125ad2ade1de83129944f24ac49ff403a1e1b87a309d71df301e02be5e6fb9ec99d1404180c8b0
  | 1, 3 => 0x1aae9c795e0390c5caac5425154e7dbfe6ae68c293d362fc50ead364510e49e4fa517743fdb345277976
  | 1, 4 => 0x6cbc69b73f11fedf3ab3cbc428fa8627823058102929fe9578f150a6f1ed77c87fcbe8ae1a0036351c96
  | 1, 5 => 0x92e702334abaf05c9f87a7c4bf332783f2be80a39099826cbcfee07bfbf269b8f85ea66d2ab216d2470f
  | 1, 6 => 0x1cd7b2f9aec5892706845efe6b8f1c5a8dd0c2c2752c6d0537182894a4a48d2db0c69eb5fb5c033bd2cd
  | 1, 7 => 0xd347ad94c4746ae511698b9974fc03207564451f3cd289176dd361e548145fb30dccc0026448a81ea895
  | 1, 8 => 0x4d1c08f5da799a122e1fc97838d0e9aca8f3d0e43d32d70b63f20913afff0505a1ab4e86b13088ef9ecc
  | 1, 9 => 0xef9cce1a5ea0a1c67cd323c76c4edf60163e8182a147a2b509bc39fd962dc54f2d7f44a29f6f9dc0f05f
  | 1, 10 => 0x5916e2f170f6033270e41cb6638c9b850df550f97ac27a50d00eb0eba5b75cc859bd5fce5df4da9dadf4
  | 1, 11 => 0x70898e65052ecef9dc93268b272510ecb7d76a1f02a24be12355632e278987b84a4411a2858f3a9b8cf8
  | 1, 12 => 0x693a41efb55d1a7da6de0e65adda88e671a693736e382e6fc3a357ce088788e40d635bf61fcbeaa36de9
  | 1, 13 => 0x96b5351172cde438023102636c984b59ee98feda543bb0924cc4b08f328037cf5505da3324ee5f8eaa5f
  | 1, 14 => 0xacfe47c3f20250dc12d0f56e8b6826a7c56dce35089b670f0bb5cb1742e7d78eb5a2ca36d1b69b2790c1
  | 1, 15 => 0x4261627bc846ecaca29a74f7139be238d8d3fe37df00ef0b12d32c562ed1187cd97fdd7ca745a4a8bb6b
  | 2, 0 => 0xc0248e8a9bdf8636dba9cb5d9b3fcdd9337d6fb1916ece327706364b4435884fc71109a95d7f319fac6a
  | 2, 1 => 0x6f3485a2e545454cb23c4e2986d3eeeb976daad5d50358c49fb825cba8472bb80507f18826c31e5e3324
  | 2, 2 => 0x8f25f0a413c5547b2a62865c0dcde633862401f3004ab5082854b5c71325df9664ec798d8c13845d3344
  | 2, 3 => 0xa8dec7f7941c931dd86bd61059b4d1ac7ed5b0d874f9a78170b30a453d7e2f3a91d18df57ef6b2fde306
  | 2, 4 => 0xe3c1f1c16e2a7f426dd026c512734d1400776aef7d5f75f37a291711ee6859ffb9b3b43f5f80cc1fee47
  | 2, 5 => 0xba874f12c5c418197b6c6a5183c64987385a46a803d8c28337374b798844dfe53b1dd8bb292328752a68
  | 2, 6 => 0x2fcb5f1e9cac10252d771bc5ac2ef86d4953f83d18865fbe9e2fb1f032099809b6bba680d78e0b9a33e
  | 2, 7 => 0xc402910e470008f142fcbf98d6e52304d22b37086bb9b28d0ab47ab5ab33053ed6a5dcd04212729ef7e4
  | 2, 8 => 0xa3b374438061caf00ebcd9197f2ee528c5f76f2f911502aa718e03cab8875f8bcd3fe68f74a397b5348f
  | 2, 9 => 0xc8bdaaa910ef39f3b80b7a5ddd03cdb429d64352421dca3fac71fd13a0cd11d163193f68fe3b3bc59b75
  | 2, 10 => 0x81186b49ef8a5b21bd1e7bb2a401f5e017d0e049bb3407d4012208b834ce530e6432daf30b2b47398b1c
  | 2, 11 => 0x38de7b1279492ef818de8370358b8732fa028019911709afa683f55164b3dc3f729132edd0e3ce32aca4
  | 2, 12 => 0x384430fb1a69416a158dba0167db059b5aaae186d4647502bcd7bdccfed89ebf7b649f4fe99cc665056b
  | 2, 13 => 0x6d311dc968f5d21ef8c43ba0acc994416f165f3a15c2e04f3b973ce851ccf6b83b7481dd7dfdec1000f9
  | 2, 14 => 0x2c16d0a7aa6b02c8f99fa4b157384e9bbdc5ef1e0c0708a1d3b4593a32cf3a94419861d3dd83e5fd0776
  | 2, 15 => 0xe474cbdef539ceb7a1ea1bbab490ee2f138401704fbc86e689e0aef43f141e1d8f9109b1515282c87fea
  | 3, 0 => 0x3d2d2069662d63d6883fd5345be2a91920c75bd56d03e8307f2aedb4bcf9c92992f4b8f9f5e62c87a78e
  | 3, 1 => 0xfbcbd8455719d45b0e4ece912f8fda18d64ef343f83a851f5ef38f45f012e1b6912a9e0c9af62b2857b5
  | 3, 2 => 0x30dab3f823cacccc76897d6b548fb2c199dc7b16b30aa9875b175d05a3a7fa7eec77355121a2b9942317
  | 3, 3 => 0x653f55f9f68c1c31f1651ab371b8af8d9e1b22f4d3138696aea79917d768ea6690f65c216e943af7ecbf
  | 3, 4 => 0xd4acc2caeb06d2e7e81ceacc5f79ccc17d73a299ec288244aad99238a68caa39763140995cba64a9df6c
  | 3, 5 => 0xb8cc10a6de50eab48b3546dadf5e326267d74124e02239fc8eace8d09c9b6fa57f5feb8ba1b128aa0065
  | 3, 6 => 0xa7bd2248740734b15c8bcbe10ab7945a74025ab4fa0be7a75b9e2a887ad259f187077f081f7701b6514d
  | 3, 7 => 0x966de6838b98cf25fa69528c52b917477c3195f9c7749c507b9345672f17ef163b5bdeaf2b66a60babe5
  | 3, 8 => 0x1eb06656db81e7048603e1ad1f6e720b69d66ff4ecb5e5639f58a1d8eb72ece2be398fa9c7566d1ac881
  | 3, 9 => 0x21b6696a84d574cfbe36faf64ff3bb6ed26d9e71f0bab04f71c2eb4591e4f048b1e35a049b43daa63ef4
  | 3, 10 => 0xe1546a934d866624563a5f8443d612ab1384773de8d313d7c910b32db199c90795d30d64c521461be076
  | 3, 11 => 0x598be615666debf2d7fc5d3ac76b6364e55b176a7817883ca501d520104c592f70f96cc49ad2c82b7974
  | 3, 12 => 0x19360eb66e8ba3ca2498c239b4e9f24d40b6e3c395814026ee679f1a4ffe870c7e27cc7725be74610e5b
  | 3, 13 => 0x41ad5537cb132aa9fd274e374e4ba9348363098b691f7a7f8c4e6f64815ab80e32d4cbd950b6b50f762c
  | 3, 14 => 0xbd62110d472f8223b4b742c915ccdc7174ed0b483e17d0061bc6238d31c0d25261a4c151550bb3ca4b88
  | 3, 15 => 0x7504c0af8b9ad06fba6b25536664221dcffc365f4e2fd1110bf8cf05a0cf1346b069a45624ae273a3dce
  | 4, 0 => 0xe00ad292d8f73fa606b87a388394957699dfdc991b2a35f1534ce0c0a9602f58488ec22508c6548c9cd7
  | 4, 1 => 0xd06cf4e358eaea1afd57a8040436f619857f7e241e4999f57415b1f50bd371ee448d3f9d5fb5b5ce09b1
  | 4, 2 => 0x73a6579172cf942532f6473b4705e0ef90f523208bbeeaa19a5f744c35a85edba60b64d31d0419492a04
  | 4, 3 => 0xd570b8ab5bc1f9626f35219af61710e254e3f79a095fc445049b7f64b2633a84589d9d0a2eb9a8a20fa0
  | 4, 4 => 0x3a6b256f91925cb65108eece3b2e6d6aee567baa5d2432c8298e63109fe148eda22f7a87084af84cf156
  | 4, 5 => 0x107b55064111744733aff2e8736bbfe7acf8410273d82d5f5fcf25f7f6e8a4d2f403c7574b3aa124af2d
  | 4, 6 => 0xc2ba7b10943f9c88ce03493dc6c7bac130ee2866f0fd700c83efb1743729ac8e26f075ef470e54ef1401
  | 4, 7 => 0xdbb9f31b8e0b2987658957520a4faa371428170a132cafd6f21a504fdf35ce969b5872f8892372203849
  | 4, 8 => 0x2e1ca2165ad50f05fe80aed07e1a30f85b3fbbf83ddb71c143254c033522aaa4db0cc7f3d44c46c339fb
  | 4, 9 => 0x4223b26267af153301deae28b0564d3d6309cc3a97c34fd33a754487c681028b6ec7ae53fa8accd6cb8c
  | 4, 10 => 0x816e14ff774306f3057b5c655f416383f5556a66cac1af33552604fc97fb7ac7415af4c47c37f2cdf88c
  | 4, 11 => 0x8d57d65d1597b33933a8f2fe38155cae4e5ac00174b998f912e6fb18e255aaed40b5ac9f9b9eee0eb75f
  | 4, 12 => 0xd0644f875149e683cfbab52905c2b40bb9b8f6424df65255a753095ce13437f6d786cabb41780c484f25
  | 4, 13 => 0x9458ec667e845af7953d3cd5cb4231f696be7df5fd903e4c4ae924e76a2336d9b094dfbc453f1b3b8ab7
  | 4, 14 => 0xfb30cfc44dc43ccb0fe4587e18bc3748936c91c4440d9a856452b85aea299b4cc778ee117a2cfa1ef39a
  | 4, 15 => 0x55f9ba2cb8550df553078d1ac37509bcec2b45c6dfd6aef578bde88d2db6d1b3fd1bcbc11a6abb955525
  | 5, 0 => 0xf31b107f64d2c31379147268882aa72b647f744a6a79d820d09670f1f020ae269c51a7d7b726d8b28012
  | 5, 1 => 0x987227145941db9848e74d7eab2ac8138894d83a036bd045ec3e7c3628a626a4898b0764a47190d16003
  | 5, 2 => 0xee1b8cd4887aecb558ff6f0d9cd2897aeb4fda8e4243895f54cfe949139dcdc19388862e7d903e58e205
  | 5, 3 => 0x779db3deaff1389ffb3807197ac182700efa89fb290fad20e6df3393db91515ccb5210d6799b8856aeb8
  | 5, 4 => 0xf51e4c96745bd5e3684453a199a6ce2a34644be38857ec0f05d94a73ab3ab9f5ddcfb30c02963b7037e5
  | 5, 5 => 0xead2cdae700bd1a823752479eb64c0a5d70319688f846e6f547277035915e890e477e7788258def76f85
  | 5, 6 => 0x24e0b7d20382fe2318ae5850ad75cc74737cc0f3ce40d31fdcbf0b8728ba2cbe229ee9c98e10fbc48cf4
  | 5, 7 => 0xf6aa559a442a6bf4834a6c01a37f032954b14e49c2c2c85198d68b6c28fd03419d5261b7eb9a1bf60922
  | 5, 8 => 0x1d8ff72958e45b477a8e8cc2922d7b6714e176f18ab161d5205c345656a91ff4f25e3b6ad358c6bcb771
  | 5, 9 => 0x2fc8e5af219a387306b885b1139d5910ad5683a64d98f7c817b2e51e8dad72a21ed1ac0cefafb141c50
  | 5, 10 => 0xde57ca50efb1939255de3dbba58e111cceed4f2a7babf722cb64c0ea1984bab99e75d37d720af4bc11f
  | 5, 11 => 0xa44f91b05b07f8ff9e86d25f4228338646427d6164dc6a3de0bcedbe0e4f9528f4152df370db48b66fa3
  | 5, 12 => 0xb6e4e7ede917c7eecff361873de84505416e263b0bdad3ecd436549ddd8f0f8cf31e1d01bb2d33a6a696
  | 5, 13 => 0x80896888723821c97756140f04b07175e8c79f615698cd5f75677b528865089f78273c7e22e23a5a8103
  | 5, 14 => 0x2ce991e0304bb745862c7c515afbc56d2a4ad85f313d93ffeeef9a13cdb328c3740887be6754e9176b7e
  | 5, 15 => 0x59808b2419a6c6c78b79ee3be316b7f2196d180574d29ee118b5a7e45210a0ef309c392f2cd1510903b3
  | 6, 0 => 0x8fa69528a7ff9fdd39909d554c3e626873b936e27c1bc09694dd56506309cc0ce08bb2f92f1f802cfeae
  | 6, 1 => 0xc7094448081a9105d43962a9956ea94cc9ee5e8013a6e8f82171322c075b8a319cc5b8312751ad75ee06
  | 6, 2 => 0xbc5012648e2d32b75221d0f1dcdc175823edcf45bf20d7d16a8808dc303cb1c0f47a3af520ea3b730362
  | 6, 3 => 0x89dd48b7dff9ddb515b6069c46c458d8f743a00587d39bd102f8388fdb274205fa06e7818b249efb7ef5
  | 6, 4 => 0x6cc6da7fc41618fa75267df216078b6daaa455e3f15e205a117843439405c914c9174e8d578c3be70c56
  | 6, 5 => 0xdf09461e3c31e90b557e10040ffeceabc56444697ed523a2f9a3b8e8f077d47dc056def87eb38c736fcf
  | 6, 6 => 0x9c8936858addacb190b839054621832b45b87088bcc70c57426b99544b3818ce744bc8e6315a0425f216
  | 6, 7 => 0x4b6d90797df22fe12534875606290464bbab0727d945d3cd9c6c851e23e75a983764668b950ffc2d4b8
  | 6, 8 => 0x1e9d
  | _, _ => 0
private def cut5Fingerprint (i : Nat) : Nat :=
  ((cut5FingerprintPages (i / 768) (i / 48 % 16)) >>> ((i % 48) * 7)) &&& 0x7f

set_option maxRecDepth 10000 in
private def cut5DisplacementPages : Nat → Nat → Nat
  | 0, 0 => 0x2855e4006002006029805c01a00101f0000065003cd9c1d72d00018010060001017802800cb5a0061c8c0600530000004006006
  | 0, 1 => 0xbb400020028b08006b4e116003822800cc1b005800c00401000180041560020040004094005a17800000002d013000400d1e9
  | 0, 2 => 0x508003400600102a801c01407b002009f0e200700b00d5aa801a006002001003b00f000806c86104880500000a20080008380090
  | 0, 3 => 0x60088018019118a2b411a000002977403001000a807002c0010008008002000000000400200f058d8f000003200000211fe005
  | 0, 4 => 0x1003d3120340080044012001005812c08e011003001938af0a01000ec00400b00580340942df009010000ade50090018000011
  | 0, 5 => 0x50b000c04400500c803004c0092efa89403e003007800c02c00209f002a86000400680140aa0090059e00002006005809c0001c6
  | 0, 6 => 0x801800216500800080dc04162900a400800b00080040755d9a928038006001001800802606f005801401e00e0978664000015
  | 0, 7 => 0x800801803a032014cb6c00e04a4805b5000600700080880165d1021000c00200469e007c16402707d005402c0979d10004008002
  | 0, 8 => 0x1017400006e85151040f600100c022d8c603100440f801cb430028454cfa00201f80181220080016258006013000800401a035
  | 0, 9 => 0x3083cc0ec00201a005402e02b000a41401e0260014ec00140496a202a800401300080040a80c0007c49c07005d0118209168077
  | 0, 10 => 0x48a805000c1d706480098d0cff4b18110008005000801555009000b80680046dd005004610a009022800e3ae03e0008016c996fe
  | 0, 11 => 0x1800c0000007000801402a00d00680240e803400262d00076490008060002000005805000e00300080c007401900b00a8004020
  | 0, 12 => 0x6000400400e0210010056004014008400a001004000681e003005804000a01702f802400d7a500101f40017f7001ad940fd4d9
  | 0, 13 => 0x4012004008d59c0024c7004801a5be023000804a4b463d001807a6d2000006800c04001100200d810e02b02a4310000007
  | 0, 14 => 0x5800004800102b8074008003003dfa000208b595001003201a001801800c00d002a7c808c009001000805200103e001406c02a
  | 0, 15 => 0x800e76800800d80040ac012005001c0f805900200080380000010004056029000807800eb8a0078154002000008888400e009
  | 1, 0 => 0x2021000c0020de00000091fe00bbefc0b2004000800400200c001002c012003a5d067400000e0000098c370340130054006019
  | 1, 1 => 0x8b80200060c9001800c01c011010000408c01800f001802c00300a009800c0020458010016028008803802201601100b400a00a
  | 1, 2 => 0xa003400401100081840925ec00100061fe2bb01a002c04400100641d401200200000200cc0c21ce81d0008007006804c1ca032
  | 1, 3 => 0xb004400800b0030254062006661003407601401c8090270028010003007a0e9008001403e03600f80100033f90048038006001
  | 1, 4 => 0x6014019801b000000800e02501600300a85c600401e8006005001000c01001200480d001474000152a0002005843019801200b
  | 1, 5 => 0x1c9e802d208008002c0060010511c9c02f7d843a3fd000c007b5fc04001200100080d800a7b000880040320014960204000032
  | 1, 6 => 0x55fb69005b4c0019800400e00100181219e201059eabac006006b3e006c00a00100283bc004ca2679001ccde0000060021e0a002
  | 1, 7 => 0xf801001e012004001c02800200745d8002003809805c2ea026010829800200300080c407004300382124c205400c005279ed52
  | 1, 8 => 0x68030004000004000c002002002801805e00c00046bc02802600063240340194fd815694003900380b0154a71000009001e00e
  | 1, 9 => 0x19001c00a00400680b403200200580a808a6bc000809001600900a800643000d00880300c0001002001c008d79348073000e02a
  | 1, 10 => 0xb36006002401c01f807400000e05201ec008011b1b805c06405b001007c14291b00080080000010018020020004000000c12600b
  | 1, 11 => 0x1004005cb87000001800600200380140820010ba80c1ad800336d003010945e970007800c0010020014000003000800c1df5a1
  | 1, 12 => 0x81780050e000180ac01a00401e00a8004086005800c04a02cb0700e1cc56160043c4c0020060000020000015795807c000017
  | 1, 13 => 0x9f28004002005001000400400a00a800c1c000300181ac0155700000004000002032000c00200f2f7000009c01500780098ce028
  | 1, 14 => 0x1005422c0020160074004032006003004c006012c78000e011008000817a01506b801c13c008004800009e00400c00200d8006
  | 1, 15 => 0xd800800e00b00300300aa001000800c00e04b003803005c000013ba9a42a01600900380860febf6578401311487800e00c0002
  | 2, 0 => 0x80240000010078134030004000802407a0a700b80160c2002002be6c05d2da0228004004fcd00100040280020032b0000a012
  | 2, 1 => 0x38004008006000c2901ae0040778020004003004801405c001000639400200a0090070004008003003800e027001802c020060
  | 2, 2 => 0x1eb85c0036012b142fa000b23c01847c40053c400d805c4560047b5800c0000460018008006015007807000003c001801c000000
  | 2, 3 => 0x4b5802ad4e0010010000014000001002000201600b012c004009006800002c02c011002401401200101880e6026001806c12e00e
  | 2, 4 => 0x4800000427900384800de0ab009802000a00700080a0018013000805400000a00c0010c0000400408900020110008004002a73
  | 2, 5 => 0xac7800802a0060021ff80160165fe800400200401d825001200b37580a401a004001003403c73bb26800400e00600300111a2097
  | 2, 6 => 0x4d801ac4a004000801400600c002003400201e015809d97200c5e200a40020a0053011001f7c9015800c0020900018008026002
  | 2, 7 => 0x1ce11c02000200b396e57a0020858028002006002a664028069000800400600100e816c006007000000c000007007001801a01d
  | 2, 8 => 0x10003000603c002025c09ac98006cdc0034005006004000600133300140a200f029cacc06e00003b00200111a301680001cc000
  | 2, 9 => 0x2f004002e03200280000063b2001001809a019012801004600dbad00dc2a000b17545bd554001011006006c012004805c026007
  | 2, 10 => 0x1c4590c94152038001c0ca00300700082848c700b8028076006484db2005406601900bc0040060032a780a0010000001002c041
  | 2, 11 => 0x1817c00400500801b001594500000000000aa002802000c01e94e0000002009023d6cc00187a03652b0008010001000c19a05d
  | 2, 12 => 0x4a800406c00c000800001801602802a8004c905998000f3d841000802001400502700dc00202c00080827de04200180045e3194
  | 2, 13 => 0x3ea80ec55c001035804003787b007000ea3e00a3fe801400e5e101c002c06000e0028002d680130018004018001000800c050032
  | 2, 14 => 0x3805c012006012800400e01500480011023380020034006002a50c83661b84b35c81f001600c008810000201801e0004044001
  | 2, 15 => 0xd805c00a7570f980e408c01953e8000014002007a1c800c019000805401401100e01ac00400200c000414600c0168b241a614d
  | 3, 0 => 0x19800c00e01b00356a0030e7d00b800c014014001011c00204600180241fe03d00023b408945d006802401c00000080da3fa02e
  | 3, 1 => 0x7000c00600600080c800e001769817000401b00a802c0080a7001802002783400a00cc02400f6cbd19000c0000430034006003
  | 3, 2 => 0x80311ae005003001000a002000009c0ae00200e80040060080040000012007007028c00201e000868e57e0060028034026000
  | 3, 3 => 0x2803000607c001000400601500130500774fc0020750030001002804800cfa802056e653a01601001d0002007009005805e81d
  | 3, 4 => 0x1803c024
  | _, _ => 0
private def cut5Displacement (i : Nat) : Nat :=
  ((cut5DisplacementPages (i / 512) (i / 32 % 16)) >>> ((i % 32) * 13)) &&& 0x1fff

set_option maxRecDepth 10000 in
private def cut5CodePages : Nat → Nat → Nat
  | 0, 0 => 0x66dab07b2800d54bbcca02925940000000142e0f2f0a00000000d542e9e95000000006bf87cbaa8000000025b31e5e540069b5de5f88e924a002b24d535c2c86450000034dc46512aaa8000000000069b7d9400000001b8d44baca00000000001659fa0000000004c135aeaa8000012d8bf022946800000af65f08e9a420000000088c5fa75a000002b0cb635c3a28000000000046e7d5400000000d60cfda54000004b66b4b51654000000004a89113a500000000260c3a5d14000005de650b4d234000000009825d5d55
  | 0, 1 => 0x1c82d2e888000000025e0b2da28000005ce5f88ed23400000000bdc2c9e9400000000000b7cfd00000000016a0735d5000000000ea9ac4f3400000000000345f650012d8bf11d0b308d00000000335d5d3d540000000075026bac2000004a835c2d4e550000000035b5a8f32000000002b14649d68006aa9aa5f8590c8a000006cc88c5f875500000000404440baa80000000181194e5a800000000ef4ca6ab40000000000103d7910012a24197e23b085000000002390335d4400000000002a2bf420036659e96c0a4395
  | 0, 2 => 0x1bc23ae90800b3cbbce691d2484000000000033e3f4a0000000051a47791a000000003aa3fbaad0000000000042fbda8000000006b8b73a2a000000008c8a0b65a000000002fc5a8daa00000000158179745400000ced2d88ea6aa00000000dbcd35b6500000000000209bad000000002c02995d50000005a8a6430aca80017797e23a1ce11a000000000002f3ead000000000d718b749400000001a555b3aaa000000006c0aa9b540017126a9cd2fc280800000003003b85e54000000006b8baba2a0000000099c651d51
  | 0, 3 => 0x19f338eb0800000003001a8755400000000001fa6eb4000000008745917450000000061f8f0baa8000012a0d411da46800000001118e8aea2000000007542f369a000000006d1328eb2800000003552786d5400000000e4cca6ab40000000039a1cd7510000000032141add200000176eb20b23a54000000005f8bbba2800000000000605f650000000059c6b07d000000000218c2f3d94006cc96cbbcca0aaa0000066d69e65192500000000000973bcd0000000000050b7d540000000156236ceb40000046e15a29d655
  | 0, 4 => 0x2813a2f30000000001100735e54000006c0a653826a80000034f2d22af81a000000006a59507ca800bab354bf11d8428000000000031ebeca000000007eab5175400000000000702fb00000000034c2b67554000000000035f3eaa00000000520509d24000003554a89063a2800000000005a47e94006a6ac9354590d0a0000000060c5e795a000002c5a98328aaa800000000005a07e5000000b3cf2977c734000006aa8802ad645000002544883292a50000000033ca955d5400000001b023c2eaa000002ef32804295a
  | 0, 5 => 0x17918de2d0000000016fa995d5000000000002ba3eaa00000000001661f91000001779940354b500000000000170f4680000000176cca3aaa000000009f71e274a000000002d73a8e9080000000352d5d3d94000000011b85a3caa00000000001981f6500000000000108fd08000000025b0835e5400000000dc8ca3ac80000000099d2d9781000000006d196cbca8000012996a142705000000d555bd3d9cca00000000a8c5f8f6100000355451154b42800000000ca19074840000000197a3c2eaa002cf4c196cbbc385
  | 0, 6 => 0x55d16b72d000000000005427e54000000019e544baca000002f439a5f0b61000000005125fcdc800000176cd40b57154004b62fc47477c23400000000d54ab1e55001aa8bf11d12a492800000001ac19fb5a8000000019e61d2ea800000000c80651d65000000000003bfead000000001381d6748000000d992d93dacaa00000000ab0652d2a0000000054396cbca800000001d519b5d5400000000001e86e9400000000000e01f600019e57797e23a492800000002859fd7554000000012b0594f1400000000001295f54
  | 0, 7 => 0x605328e928000012a0590ab9a28006aa96c5f88ea22a000006bfade9ece65000000006058f0baa800000000000877e84000000011e2372eaa000000004403f175500000000000d1afaa8000000035f8a57994000006c0b50bcb82800000000af45ecf61000000000003f1e95000001305410ab695400000000002e3bf2a00000000cf30bcf650000000036c2f2e8a800000000004b6dd2800000d995825b0f2a00000000000c41f650000000031e3faeb2800001a6e5b35c4e54000000000028a3f20000001ae27c255925
  | 0, 8 => 0x35356016474a800000002c5a89759400000001119ae673400000000001081f9500000000645328eb28000000025b2b6d5680000000162e7d9f2a0000000087cded75500000260ca83506aaeaa8f0bbcbf11d045400000d54bbcca1a4a0000000000103378a0000000056396d3c50000000025b194d468000000011ac52ecb400000000001afdf550000000053f820bca800000001a68abe968000000007348fba4200000000754dd17540000000046b329a8d0000000036f5733d9400000d7f5be358eaa0000000096cd5338a
  | 0, 9 => 0x492fca800000bbd3d9d47084000000011f23c2eaa000004d535c4f99150000028911d156d2a0000000000033b7d8400000001a96ac1eca000000005a82f5e64000000001ad354eaa800000bd0e697e648400000000001ecbf20000003605a867dc2400000000000886faa000000003528b57a540000000142cd43aaa000002ef328634d210000000066887cbaa000000002ca1947580000000011c81faea2000000008f05d751a000000000009fefca0000000000065d7d9400000000003143eaa000004d55a8509914
  | 0, 10 => 0xc44faa800000dd177994349000000cdb10055ac8a000000008208817950000000067987cbaa8000000026434f6d4400000d55135601caa00000000d54eb179500000000543972bca800000000d71727454000000019da1d2eaa00000000b76ee17940000000000044efca800000000002c57d8400000000e81c92ea800000000982f89785000000006c1ae67b28000000000036b7d5400000000dec563caa000000008f10be75a000000004b616bb45000000d80d40abe168000000014c0e69ec2000000005884f9d24
  | 0, 11 => 0x4b61c4bca00000000236a7bd9680000050c4744ad25400000000000871fa5000000000003dbead000000003550c97a54000000011adbdaeaa0000059e5de5e695a0000000000084cfc8800000a188e8ada4a800000000002c2beaa000004fb9825e4d55001118bf11d15b08d000000000005af7e54000000012d8262f2a000000006de734f6100000000620328eaa800000000001cd7d8400000000b50cfba480000056088c6b87550000017897e23b49500000162e6ab582e54000000013045abd2a000000000001c779a
  | 0, 12 => 0xfafd2800000000005667d940000087e6b8ca2a2a000000007b0651d55000000006d14f6f328000000013d8e5e9a8000000000019c3eca00000000001071f91000000001792c8e8a800000001a6994e5a80000000186a5b2f2a00000000000fe775a000000001cd2c6e888000015e0bf164345400000000b50593ca8000006aa69c2c9a550000023c17723aa8a000000002d99fd7594000000010e8a9ea34001d51ae3142b45150000000000056efaa000000000e099474840000000104183671400000000000671f61
  | 0, 13 => 0x8b0fca000000002cc4785d44000000007349eba42000000002ea5cdd550000000035a571e2d000000000002b17d50000000019b5a736aa00000000000b41f54000000004720f69a8800000001140b27a4400000001609413cc80000000039a2ede5100000000598328eb0000000001e51ae5d540000039a47455b222000000003ce651d64000000006a99507ca800000003553ca5e5400000000000e03ea20000000096c7a755a000000005643a8eb0800000002b31a8745400000001264bcda340036659e96cd80395
  | 0, 14 => 0x2cf2ef2c85aa800000d8177994a5a800000ac12d8d70eaa000006aa75467d55500000000472504f28800000002b1ab6b56800000000002316e94000005643962c8e51000003664fb96c3ca800000000001b77d4400000d545e455b8aa000001c83142b4d21000002c5c3f328aaa80000000235b4dcd680000000121cca3aa20000056f8f09ee65a00000000000768fca8000005f88e8aaa468000000019e5e52f2a0000000000094df65000000003143316b50000000000058b7d940000000197a5b2eaa00000000000d09f65
  | 0, 15 => 0x2c4328e92000000001d534a9d6800000000001205eb40000059e7b0bbcb950000035534f328c928000000000016b7d54005649aad7c59451400000000cd10f9745000000000006e4fb2000000000002247e84000000012da0c2f0a003554d56be2c928500000000000498fb28000000025b30bcd68000000012d95b6a9400000000000619f65001aaacf2ef50453280000000355157759400000d2f2d8bf0eaa000006d17542b4795000000002f6532baa0000012d8e6918544400000000002c93ec0000005608902ca68a
  | 1, 0 => 0xd7142156e0a800d99355779942554000000012fce6aea20000058b5de650d6100000165a97328aaa000000000006d17e9400000001a94ca3aca003554d56c02c9285000000005bb33ceb00000000033cc465e54005c496c5f88ec2140000000000197df5500000000000b84faa800000003553a85d54000000012f65b2eaa0000050096cbbe38a000000002f23296b5000b16bbcca029259400000000001abf6b400000000000b7375a0000000000031afb2800000001bd9a87454000000000014f6e9400000000cda289e65
  | 1, 1 => 0xc30fca800000002ed99f7554004d596c5f88ec21400000000001905f9500000000000c42faa800000000005fb7d94000000000003a6eb400000000001829f650000000043e257a8d00000000000480dd2800000000b5063bca8000000005a62d5e540000000050b96cbca800000000003227e8000000000002b4bec000000000d54f1d7950000000044d3a27a88000000021d25e5d5400000000d816a3cc8000005643282cac5a0000017917e23b495000001aaa541a8355400000000000a83eaa000000003904f9d21
  | 1, 2 => 0x1a69ae328c92800000002ac43a9d6800000001afd3dbcc80000000039a479d21000000006542f2eaa800000000006d27e9400000000728ca3a40000000003a24f5d2100000000000ab17ad000001aaa5b27b5954000000019a8ca3a4a00000000a2504179400000000535329695000000002ac46e3d54000000006505a783400000000cb9504fa5000000002cb162f32000000000006bd7d5400000d2f5865b0f0a000002c052a7355110000000000011afb28000000025b1d4554400000000894ea38c200000000ade9eee6a
  | 1, 3 => 0x25b1cd23aa88800000000a108f709000000000e61621ec8000000000009dfb5a0000000069b874baa800001aaa6ab5d4e14000000013ec554f34000000005043adc21000000005d2168f2a8000007348e8a270840000000000238bea200000000512979d650000000000097cfaa0000000025b2d45d1000000000388313d4800000000598735d2100000000000748fb2000000003053aa5e54000000012d8e8ae82000003aa39a5f951100167ac5c785de1aa8000000025597e9d280000000162cd43aa200000000770881795
  | 1, 4 => 0x2b7a7b3296150000000000046cdd6800000000a60cfea3400000000b90f297950000025b17e23b285000000000d7157749400000cd7590591caa0000046e50429d655000000004c14f0daa800000000005d67d54006aaac9354590d0a00000000b76a09e640000034dcb69503c2800001b79ac19f3594000000005d45af8b4000000008e41ed751000000006aa8dabaa800000001dc2d45d5000000000e7d4aaeaa00000000ab0b8ab6a000000004a86bf5cd000000000001297d940000000000292bea80000000096c29765a
  | 1, 5 => 0x4b9440bca800001aa6540b53a54000000019a14aaeaa00000000b02651d250000000058b3c4eb28000000033b5583d9400000000dddb79ec200000000001b15f65000000004b610ebc8800000001ac18d3d9400000001301b066b400000000738751d20000000006bf0e6baa8000000027d9fdb5680000000000244beaa000000005ae9c5b6100000000410440bc28000013556a0b25910000000012d907e7340023c2ef5045fa11a000000000004aefb2000000000001f57d44000000018427d9f2a000000000007d1f54
  | 1, 6 => 0xd22faa800000003368d45d540000000000218beca0000000099d1d9741000000e691d164e0880000000254194b468000000012d8e8aea200000000000fc1f9100000000000263ead00000000177a87b4a800000000002a63f48000004c15de65195500000000220350eaa800000003052827994006762fc4744a924a00000000000f55f91000002cf4d05de5c800000000352cb65e540000000000205ef3400000000001855f9500000000000c40faa800000000002abbd6800000000002c0beca00000000d54789d65
  | 1, 7 => 0x27b0d3e15000000002dd8b27a5000000000d5cca72b400000000b35355b90000000006e389a7ca800000000e697e748000000ac51e05a4cb4000000008f065350a0000000061c16af4a8000000027d8b5ba6800000000b64e6ba40000005c495847634a000000006aa166f4a8000000033046b5d54000009826a05ab8aa00000000000ab5f550000000056fad67b0000000000006547d54000006f45f88ed235b325b2ef2fc474115000000006cc88cbc2800000000e69083d84000000011e041aeaa00000000ab111a75a
  | 1, 8 => 0x399329695000000002200b5d92800000001afe35ae8a000005645a82b4e600000000058b16af48800000001659947480000000013ecbb1eaa000003605a8651c24000000d718712a692800d552a0bf11d245400000001690cc3aca00000000cd12a0f550000000065c820bca800001712670b25a0400000000001123f4000000000000ef778a0000035555d87c3aa8000000033c994749400000000cc0ca5a54000006bf96c5f87550000025b3562fd1a5000000002a1bca5e54006792fc4744a924a00000000000919f61
  | 1, 9 => 0x5c17347b2000000000000cfdd6800000000d81553ca800000000001941f65000001dc19f336aaa800001a6e278ab5a140000039a5f8741a4200000000000663d2a000000005fa3c4eb2800000000d40b7f16800000001af0ca3aca000000000018d5f650000000044669b9ad000000000006c37d94000000015b8c81ec200000000dbc651d65000000004ce164bc080096c894bf11d8468000000011ca28ae8200000000b1667dd65000000005628f13ad000000000e69157484006cc5de5f88e9248000003835de5a691a
  | 1, 10 => 0x779bad000000bbd4ca704d5000000000001d4eeb400000000bb72d9785000000000007f6faa800001a6e5435c2e54000000000019bbeaa00000000adc734f61000000004f369adaa800000002edcfb3e54000000011e2382ea200000000d54a09e64001354bf11d165085000000000000fbdd68000000000007b3eca000002f439a5f892100000000506156f4a000001aa982994659400000594a60ca2aaa000004b623a1a711a000000006de9507ca8000000000032a7e9000000000b0cbf5a540000047639a5f9511
  | 1, 11 => 0x62efd000000125e3c11d4d50000006fe5f88eb24200000000cd0cb5755000000000003a8e90800000003200d45e540000000000163bec8000005646b8a2696a00000000000424fb2000000003550b77a5400000000001cebeca000000000016a1fa10000017799431a692800000000005ba7e80000008d67348eaa2200000000001551f6400000000000809bad000000000003c95e4400000001a94ca3a4a00000000b642d5e9400000000418820bc2800000001cb2d45d1000000001aaa5b2f0a0000000069c2d7a5a
  | 1, 12 => 0x2ab2f368d0000000033c9a8755400000001b30ca3a4a00000000000df1f600000023c46e5f09a2800000000e6937748400000000002f73f2000000000b30d3db610000000039f328e928000000024c8a79d68000000000006cef1400000000cd0d35b65000000006cc1a8bca800000000004cf7d400000096c734bf2a22000002ef32808a92a000000006aa5567aa8000000033cbb85e540000000125e3c2ea800000000d366a1d55000003553b86b03ca800000000005727d84000009aad74d7268a000006aa5045e5c15
  | 1, 13 => 0x1d10d2e9080000000000390dd6a3c46e5de5f88e822a00000000d7e9ede650000025b3605a8b2a00000000285cfb3e44000000012d947eab400000000bda651d550000000061d8f0baa800000002f69a8755400000000000ef3ea80000000069a881b65000000002ef3207b08000012d8e697e1444000000015905a5cb40000000000138df9500000000566328e92800000000000a6f968000000009ec7e6cb4000000006a6b51e54000002c5cb6328aaa8000007348e8e4648400000dc72d88ea6aa00000000001b6df95
  | 1, 14 => 0xab57ad000000000ea11c758400000ac8b3c591ca8000000000018a5f55000000006a696cbc2800000000005527d9400000000003213f4a00000000ceca25d65000000004728c0ba8800cd0bbcbf11d2494000000015ecc81ec2000006ccadf354b55000002c5cb62fc3aa800d985f88e895249400000000b2cca3ac000000000982aacf550000000027b216f32800000000004f57d5400000000e616a1ec80000066a69a6519650000000043e6613ad000000003270a57994000000012a48ee69400000000acc3f1755
  | 1, 15 => 0x27b20f735000000000004e47e5400000000003413eca000000006b0652d6a001b325b17e23a48a8000000028e1609d6800000001aa85fbcca00000000d7ea557550000036656416474a8000000033ca585e54000000019e5a6b6ca0000000074a765d200000035528233ee12800000000004427d54000005a89c0a13848000000004b06b9755000000000008aafca800000002231c15d44002ef39a5f08e92420023c17e23a25611a0000000000046afd08000000025b13bcd280000000162c6a2f2a0000000060467f96a
  | 2, 0 => 0x35fd6f8f03aa800001b31d50ad1e540000000199ead1eaa000000000019d9fa50000035fc784f6b2a8000000033043a5d5000000000d8158bca800260ca82fc474915001b325b17e23a08a8000015625d91d8d680000000144a3c2e880000069b5de650d65000003554785f09a2800980bbcbf11d846800000000b50c93a480000058b8f0bbd3550011e1779942fd08d0000012a1ae0abaa68000009aab00594c94000000008ec73574100000000000970fca8000000033cc465e5000000001b1a35aeaa0021f2ef2fc47611a
  | 2, 1 => 0x1cc3605a87320000015bcc697e34940000000000338beaa00000000001851f55000000004d53a8ea8800001aaa41969541400000001b3039af280000000096cc5579500000000000402fb20009ab13cbf11d84280000097ebd0e6a6a2000000000018c5f95000000006762aeeb2800000000dc91d744400000001a625b2f0a000000000013c1f5500000000000a2afca0000000036640d5e5400000001b321d2eaa000000005a83e1e64000000000e20e6bca000000bcce691d648400000000000ccfad4000004a839a5f8d11
  | 2, 2 => 0xa1efc80000000000012a7d8400000000002c5bf4a000005646b0b50e640000000065e8d6baa800000c14e691d648400000000001e7beaa000000000006c1f51000002cf4c05df1ad5c49ab304bf11d0414000000011e2372e8a0000056e500734e60000002894d5164b42000000000006e37d940000096c5f88ec214002604b62fc47611a00000000000406fb2000001b325b1941d54000000016605abd2200000000948651d5400000000000c2cfca800000000004f37d540000000126d77d6b4000000000019d1f55
  | 2, 3 => 0x33b4b6512aaa80000000206a205e5400000001944ca3a4a000000003be2dfc5a0000000058b350eaa800000000000b8f9680000000055cab3aca000002ef2b447691a0000000066d820baa800000002b14789d28000000000023e3eaa0000000088c47735a000000006601f8baa800001a4ab14781d540000096c880bf0eaa000004c195120c745000000006cc8d6baa8000011c97791d4d44000000013555c6a940000000000074df61000000003d0329aad000000dbce697e3484000009832a0ca1aaa00000000b66f29795
  | 2, 4 => 0x6982f2eaa800000001cf9947594000000011c814aea2000000000018adf950000000034d2d3c8d0000000033ca8975900000000000203bea2000006928f0a0965500000000000aeefa88000011c88e8984d4400000001b321caeaa000000009825e5d1500000000000736fb08000000023b1675d04000000011c9412ea20000000077a78b55a00167a3c2ef32908d000000bbcc391da4a8000009a91c88ea682000004d599ca09a510000000000036afb0800000002c5c3e5d540000000000158bea0001b02d4532509414
  | 2, 5 => 0x5818f0baa80000000166994749000000000002173eaa000000005445fb50a0000000055a2c87aa800000000000d6de6800000001251622ea80000000087c5d751a000000000005c9db5000000001dc1e9d56800000d54a188eb24a000005647942ca68a000002d9cd56b05ca8000016cdd519f5554000000012a0badab400000000d5467dd650000023c46e168b2a800001aaa4cc781d5400000000ea8e8aea200000000001a51f5500000000000d74fb2800000000006617d9400000000000e0bec200000000754de1754
  | 2, 6 => 0x61afb2800000001b02cb7990000000000016bbec20000000092647735a00000000000388fa8800000001a68ace968000000005e453ea34000004fb35c508d150000000069b87cbaa8000012663c1799468000004f67508eb842000004d58e4475341000000001ca2fce90800000002d9994759400000ac7354594d140000055896c47635a000000005464327d0800000003000b57a540000000000152bea800000000000851f95000bbcbf11d1064928000012a08e8b5a96800000ac8b50a1384800000000cc1119755
  | 2, 7 => 0x93efa8000000002542c43d50000005d27348eb222000004c196c4753450000000046415b3ad0000000023c4655d1400000000001233ec800000000abb3ca75a000002e24ce9503c080000000000073de6800000000c0cca72d4000000000012b778a000003554b6504b2a800982bbcbf11d2454000000011e17166b40000000088c61e75a000000002fb329c8d00000000000000fda8000000000025ebeaa002e24d531447610a000000000008fafaa800000003661fd759400000001b7a5b2f2a00000000d99119795
  | 2, 8 => 0x2b71943206b080000000000205dd28000000011dce8aea00000000000104379a000000004b65573ad0000017126711d4d0400000000002945f340000000096ca417540000034dc466b89ca800001aaa240b25a14000005de7508e32c2000000005a86a1d1400000000000482faa8000000027d8c6ba68000000014d4ca5ad4000006aa9f62ace95000000003772f87b08000000035555a3d5400000000001003ec800000000001065f510000000034a3296b5000001a6e5b11d4d5400000000001483ec800000000000639f61
  | 2, 9 => 0xa4f7ad000d98bbcca11d249400000001982179eca00000000bf02c9e95000000006aa202baa800000000005bb7e9000000001a6e232f0a000006aaa00bbcb950000000066d65abaa8000000000060f7e540000035c62859382a0000000000162df95000003634b64f6b2a800000001600b2b96800000000001903f4200000000906f6174500000000639328e928000012d93d91dc96800000001aa97236ca00000000000f75f90000000005bb76cbc8000001a5e5b3564e140000000162ddc2f2a000000006beb51e54
  | 2, 10 => 0x476382ba8000000000001d47584000009ab338592d02000000008207357510000033b5605126b28000000021f8b5d92800000001b063f2eaa000000008f11c575100000000000d62fca8000015bd4311da4a800000000002fa3f2a00000000ab03f275a000000004c02359ad0000000023c4315d54000000013d4bcba2a000000009aab3d74400000000000d90faa800000d3cb4964645400000d370f9a6a6aa000002ef50c47692a0011e1779cd23a8888000000000067d7e940000089ed7055e514000000009df2da75a
  | 2, 11 => 0x4837f8ba2800001b1a35a7b595400000d551e0ca2a2a0000000087cd3b34a00162d7799423a492800000002b33b15d5400000000000ca7a54000000008a307178100000000000d2cfca800000002231bf5d4400000000001d56eb400000000001901f650000000000059afb20000019d9ae2896594000000016eccfbac0000000000018e9f55000000006cc88cbca000000000004737d400000000140177d73400000000a5eb50f640000023c2ef32908d000000000004e17d54000000016cddc2f2a00000000000e89f55
  | 2, 12 => 0x31cfb0000001524e697e34840000000162ddc2f2200000000284491d250000017b2d45745b200000000226a7bb96800000000ea944eab4000006cc96c1e079500000000000806faa800000002a1998759400000000000c83ec00000000039a6a1d11000000001cd244e90800000000006d97d94000000000006fbf4800000000592651d24000000001d3284e90000000ea8e691d5444000000007504c3ac2000000008dd0797450000000028a328e92800000001100d45e5400000000000dc3ea200000000cd5560f65
  | 2, 13 => 0x25b1ae284a8a800d995be3c2ef0d540000000000248bea800000000996d71b910000000055a8753a500096ce0cbf11d846800000000000987ab4000000000003ff75a000000001a834cea8800000c3177994a5a800000001304efbaaa00000000b3d1c9751000000006cc4f6f32000000002392ef5d4400000000001873ec80000000000011df650000000027c315695000000000e69a4744400000d99679449aca0000000073ed60f650000000000070cfb0800000000e693c748400000000a64e0aea0000000000018d9f65
  | 2, 14 => 0x446fb0800000003554675d14004b644a5f88ec034000006aa7546515550000025b19423128d000000000002617e84000000019347e2eaa0000000087cd3735a0000000000078fbcd000000002ac153b4a800000000001a1beca00000000cc10e9745000000006cc87cbaa800001561a6994a5a8000009f6d816a1ca80000000039a469d11000000004c169adaa8000000023590b5d5400000001304552f0a0000000088c5fa74a000000006d1770bca800000000006407e940000000000144fad400000000cda67dd25
  | 2, 15 => 0x788faa800001b30ca095359400000983220d42a0a000000003fa35355a000000006d189a7ca800000001e2bc45d5400000000ea841af2a00000000b766a1d54000000006aa33ee92800000003551ef75540000097d1e08ea6a80025b17e23a46a11a0000000047833fa8d0000000021f34dcd28000008f0a08e6a822000000000015f1f65000000005e4328ea88000000000064a7d9400000000a55102eaa00000000594651d25000002b32ef328692800000000003397d9400000000003263eca0000000087c65355a
  | 3, 0 => 0x67888cbc2800000b2cca05a719000000d546a05ab8aa0000000039a5f5d210000000019b284e928000000025b1c65d4400000000bbcb852b40000058b5de650d250000000050816af4a000b1735577994255400000000001b85ed400000000000d11f61000000004ce41adc8800000002d99e9759400000000ea92f2f2a000000005a8a717540000000052c96d3cd0000000017f994e568000000016ce7d9f2a002372ef2fc474915000000e697e12a690800000000003ee7e54000000013553fe6940000000077078b55a
  | 3, 1 => 0x27dcb623b1ad000000001e52d45d5000000cf3118bf0eaa00000000000595f50000000006cc570eaa8000012d8e69635444004462fc4744c423400000000000911f65000000000003a8fb0800000000000d3de6800000001a6d44bac8000000000004cdf6400000000000a94fca80096d1e0bf11d8428000005deb50a1384800000000000c4df65000000000006ccfaa80000000000536bd680000039a4747e2a2200000000000b2df640000000000098efa88000000034da89759400000000001c9eeb4000006795de650d65
  | 3, 2 => 0xdaefb28000000000061c7e5400000b10b50a138480000000082085978500000000000c9cfb28000007208e895648400000000001a0bec8000000004342cae9a0000022317e23b48d000d557126aa82491400000000ac1559eaa00000000ac0dd0f64000000001902fce908000000027d99fb56800000001a98ca3aaa000004d550429f24a00000000000d98fb2800000002bc979755400000001756324eb40000000096cfbd78500000000000d84fb2800000000d70d65d5400000000000263f4a00000000000ea375a
  | 3, 3 => 0x66d770baa800000000e68b5794400000001a5d5c3aaa00000000cec651d65000000000003dcfaa000001aa9ae0ab6a54000000019aa1faeaa0000000090065355a000000002f42f87b0800000000d70d45d54000000013061f2e8a0000000000111b78a000000003ca39aba88000006b8c38ad349400000000001103f4a000000005a8a65750000000000008defa80000000022327bd96800000000ded3dbcca00000000d542d1e55000003553aa6b034a800000001e53c85e040000000115de52f2a00000000532721750
  | 3, 4 => 0x2bd1c12fc69080000000164994759000000001599d52eaa0000000035c651d25000000004f6156f2a000000003304395d540000000162c211f2a000000001061cd791000000000002acfb2800000000005e37e4000000d550f8592c8a00000000740651d240000035555d69a5b2800001b326011d4d54000000019b0d43aaa00000000bb62d5e95000000005589827aa80000159227ad43950000009aa5dc8eb22800000000a3a2b1e550000023c18d2fca8a800000000005947e80000000015b8be1ec20000000036a5f9d21
  | 3, 5 => 0x13e17e1314950000000025b2205e5400000730b514c8ea8000004b66c065315a00000000000a02fca800000000003f7dd68000000019b6179eca00000000000297e6a00000000000207bad000000000c698a74940000000130635ae8a000000006e8bd9b64000000001d4110eb0800000002609947454000008f09f0bf4a3400000000ab10fe75a0000000069816af4a800000000006a77e54000000000005b7cb400000000001449f50000000004b935cbaa800001a9577994359400000000750bf3a420000034d39a5f9921
  | 3, 6 => 0x2cc3605de5d0800000000d71ad7454000000016edd52f2000000000a8c5f8f6400000000446440bca8000000033cba85d5400000000000c13eca00000000d54321e55000000003aa664baa800000002fac785d5400000000dd0ca3a48000004b66b4751551000000000003fbeb5000000002c5cb65e14000007066348eb24a000000008f11a174500000000000dc6fd28000000016b85c798400000000d28ca5a54000000000017a1f95000000006cc0e6bca8000019b6ac43a1d54000005de650b152b4000000003282d7c5a
  | 3, 7 => 0x12d96017e23b08d0000000036f47e5d54000000011e2372ea200000000000515f550000000047e69b9ad000000002d5994749400000001b113dbcca00000000000f51f9500000000000c00fd28000000000017af56800000ab10fcca4ab400000000d55119785000000001d40f6eb080096c5f88e8aa8468000000000031e3eca0000000000104779a0000000019431aeb08000000022313ecd68000000019b45abcaa000000000002b3e5a00000000000c6efaa8000000034dc3e5d50000000015985a3caa000000003a82b5d61
  | 3, 8 => 0x35543e580b2a800001aaa2317e1d540000000000086bec20000000063c661d6500000000668328e928000000000023a7e4400000001474d43a2a000006aaac02c8e9500000000000d12fca800000002b1194b56800000000e34ea3ac200000000b88f7578100000000000cfcfca800000000001527d8400000cf2a188eb24a00000000000719f51000000006a616af4a800000000000fcdd68000000014b4595d3400000000d992d979400000000667874ba2800000001de9ae5d54000007946b8c52a2a000000000017fdf95
  | 3, 9 => 0x34d139d350000012a1b01a8a56800000001b625b2eaa0000000000060df640000000055c3827b00000000026099f755400000000ea8922eaa00000000000449f65000002c5b60156d4a80000000277c3e9d68000000019d9d52f2a00000000000989fa10000027934d2fd1ad00000000336984749400000000750bebac2000003605329c125400000000446510baa000000001d52905d50006aa5de6508e924a0000000091267dd550000026017e23b08d000000000003b3dd28000000018023c2eaa000000005ecae8b64
  | 3, 10 => 0xa42faa000000001dc1ae5d54000005f07348eb22200000000000553d5a0000000037f328e9080096c5f88e82f8468000000019ae1f2e8a0000000088cae354a000000000001177ad0000000000026b7d9400000000b48d43aa8002e24d535c628505000000005bb77cbca00000000349c3e5d140000000142cd6baaa00000000ab028ae6a00000000000b6cfd2000001710d71873454000000011e13c669400000000001b39f650000000065c81abca8000000023c303cd6800000001840bcbaaa000005644402c8e95
  | 3, 11 => 0x2cf5125de5ca000000000e898a7484000000012fa3c2ea800000000d98ea9795000000ca18d16ae2a8000000000054d7e90000006c0c916a34c8000000006aeb03a5a00000000000d14fca80000000000110dd6800000000dd0ea3a4000000000af6dbcf61000002e21cd3146888000000034c2786d54000000011b8bcba2a00000000d04d35b65000001d92f65a89aa000001aa9dc19f555400000000000f5bec800000000d983f1755000002c5b05328cb280000000182994e5a800000001a623c2e8a00000000001421f94
  | 3, 12 => 0x679820bca800000001dc194d468000000000010c3f2a00000000d374a8f950000000056316574d000000000004d27e440000089abbcb852b400000000328641d6100000000000c4cfca80096cbbce691d444400000000000d6fab400000000d550fd75500000000000873ba5000000000005937e80000000000018bbf48000000000016ddf60000000000000fcfd08000017116a142705000000000b44d43aaa0000000039a481d2100000000000bdafcaeaa96cbbcbf11d045400000000f816a2ea8000006de770d60795
  | 3, 13 => 0xd0efca8000000014a942d4680000069ebbcca525400000000588755d200015925b17e23b08d0000000034943a5d14000000010f8b4ea1400000000001539fa10000000061c328eaa800000000cf98d7494000006c0b2ccfb8c800000000000b8fb5a0000025419431a6aa8000000024319474540000000000369bf2a00000000588628d240000000034d2ebc8d000000000003cade680000000000136bec8000006aaac32d8785000000005845087b20000000000046bdd6800000000880bcbaaa0000035a5a89c1a64
  | 3, 14 => 0x23c472504b28800000000006d67d94000000006a05af83400000000a5142cf950000000030139adb0800000003660d65e5400000d4d100592c8a000000006c0b51e600000000063ea667d2800000b50a10f4709000000001449413ca80000000000035375a000000002d7534ba88000000000048e7d5400000000000fb3ea8000000008749ef65a0000000058b0e6bca8000000024f4993d5400000000003373eca000000003a6509d21000000002d4182f320000000033b43e5d54000000000022a3ea800000000d54fe5755
  | 3, 15 => 0x33b4b62fc3aa800000000002d27d5000000aba650c69a4a000002ef594650d65000000004513a8ea88000000025b16d9d68000000000016a3ea000000000c4d134f9500000000000a18fca000000002d9b583e940000000000028eeb4000000004a6651d65001b32cf4785de1aa800000000e0942748400000000734c9ba42000000009f6880f95000000006c64f6f32800000000006677d540000000000108f6b400000000982f29785000000006d79e4baa800adebbce691d24840000097b2d88ea6aa00000000001449f54
  | 4, 0 => 0x65c96cbca8000000000018f7d84006aab3d1e17786aa0000069b96c5f8755000000006cc820bca8000000036f3aa5e5400000d551e0bcaa2a000006aaab10e8755000000005644fb72d000000003549947554000000012663c4eb40000000000065bd5a00000000000a80fd0800000000e6919748400000b16ee0cfaaaa00000000000ee778a00000000478464baa80000000132a585e54000000000009abeca0000000000111f75a000000005828f0baa000001aaa1f9945554000000000026c3f2800000000ab0978f65
  | 4, 1 => 0x390fb0800000001b791b3d8400000000000c83ec200000000cf21cd79500000000000771bcd00096d2a0bf11d84280000000162c5abd2a00000000dc62c9e950000000056d3907b0000000002371a8745400000000000ca7ab400000000c451e175500000000000871ba5000000000006b67d940000069a650c6b2ca00000000000d15f6400000000000550faa0000000000014c7d54000000000010dbeca0023c1cd23a2611110000000035852b3ad00000000371cb65e14000000017b4d6baaa00000000d2b2d9785
  | 4, 2 => 0x4d096cbc0000001712560b29a28000000012d8c44e9400000000db92d9785000000006791f8baa800000000002657e9400000000001ed3ea200000000ab10fa75a0017126a9cd23a8808000000034acb65e5400000b82b50a1384800000000d522c9e950000000000080bbad000000000004eb7e50000005dea08ca52540000000075467f51a0000000047860d9ad000000d3cca18d649400000001a4635aeaa0000000032810795a0011197797e23b08d000001aa4d40b571540000000000366bf4a00000000001481f55
  | 4, 3 => 0x56696cbaa800000000003adde2800000000001ce3ec800000000cdb0e9745000000004fb99c7c8800000000003197e94000007546b8cfaa2a00000000d54791d6500000000000c92fb2800000000bf0beb4a800000cd50fcca2aaa00000000394651d21000000002cb15af320000000035fc465d54000000010e8516cb40000027c2fc25692a000000004c114eba2800000000005f37d54000007706b8ca2a2a00000000000ebb75a001aaa3c28213092a8000011b4d718a545400000001afe1d2eaa000006986b82ada95
  | 4, 4 => 0x462fd2800d992d8bf11d44540000000000115bf42000000007546357550000000067851eeaa800000000006ae7d9400000d36d7055b52a00000676ac111879500000000000773bcd00000000000157f5a800000d7ebbcca1a4a00000000a0a5d5d550000016a270284c92000000002b346b5d5400000000002143f2a00000000001639fa1000000002e2329cb500096cbe0bf11d842800000000c28ca5ad4000004b634247710a000000005129f67ca000000000005707d94004b62fc4743dc23400000000cf12d9795
  | 4, 5 => 0x2ef3296b50000000000032cdd680000000000249eeb400000000d522d5e9500000177a0d3294b5000000001389d16d84000000000018ebf2a00000000338475d24000000004104bcbca800000bbcca0b5b16800000000734bf3a42002b32ef328474925000000005589773ad0000000000048cdd6800000000e61381ec8000000008dc651d15000001779ae27cc9280000130644194551400000001aa9d52f2a0036659e96c6505550013565b2ef3290a50000000023c0b8d96800000001aa8babaaa000000000018b1f95
  | 4, 6 => 0xb76fb0000000d8176ad46950000000006a0c6ba2a00000000d54f15755000001779ae30e692800000002894b65e10000000009e4ca5a54000002ef4e465292a0012d8bf11d13108d0000000023c194d528000000012d9102f0a000000004dc652d2a000000004da96cbca8000009ecd7142709400000001a6e232f280000000000127df540000000035f51fcad000000000005127e4000000000b50573cc8000000008742cb64a00000260c832d2a82800000000000817d9400000000002d8bf2800000272328635925
  | 4, 7 => 0x6aa770bca8000000000043edd6800000000001ee3f22000002f65a87659200000000043a329a8d0000016214c9d95443555c49aa5f88e820a000005609aa2ca68a0000000035c520db200000000285c835d1400000001aaa022eaa00000000000a7df5500000328aef3286b280000000198194b5a800000b16af0ca1a4a00000000924b51754000000000000ccfb280000000000479dd68000000015885a5cb4000000000007ffd6a000000000006ecfb0800000002964b69e28006cc96c5f88e8a2a0000000000186df95
  | 4, 8 => 0x35518a16472a800000001a6194b4a80000000133a3c2e8200000000000f5df950000035355d16472a8000000026b3ca5e5400000000b20ca3a4a000000005a876dd10000000003743286920000000026811d6d4000000000748c53a40000004d56c0ae5a5400000000000cdefb28000000024047f5d5400000d54af0ca1a4a00000000001981f5500000000576350e8a800000000d41a5745400000000003553f48000006aa932a08e550000000066d176f2a800000003553576d5400000001582234f1400000000abd2da78a
  | 4, 9 => 0x1779d423ac90800000000001327d9400000001712672f0000000000d4d574f55000000001ae16af2a800000003634b65d5400000000002813f28000000003ce651d2400000000360642dd200000000336c3f5d5400000001306082f0a00000000000ad5f54000000000003d4fb2000001aa9d8a825954006bf5de5f88e924a000000000007b1f650000000065eab07b2800000000001137d90000000011e13dec9400000000d369ede65000002d9aef3286b280000000000276ed68000006c0b2cca38c800000000d542b1e55
  | 4, 10 => 0x4782f3a85000000001129d47584000000019e547baaa00000000be82dde95000000002652aeeb2800000001101947494000000000013dfcb40000000088e47735a0000000058b87ebaa800000d60e697e3484000000013055b3aaa000000008e489565100000371aef3286b2800000003554f25d54000000017d0d43aaa00000000bb677dd55000000000000d8fb28000000000030f7d94000000012ec8ee6b4000000000004e1f65000000005043a8ea88000016ed7799435900000000000268bf2000000000821039781
  | 4, 11 => 0x96dbad000000002081245d5400000001980593caa000000005a83d1c24000001411cd0f6c10800001b8e5b17e1d540000075467ccdaaaa00000000000381fa4000002432ef3286aa800000000005a57e9000000cf3590591d2a0000000000081fd5a000001ac1ae328692800d99712cf4d50e1400000c00c14ca32ca000000005ea5e791a000002b71cd32669080000000000464dd28000000000021b3eaa000000000016f1fa000000000000b50fd2000580734bf0ad308400000000002623f220000029539a5f9511
  | 4, 12 => 0x46b2c8ba2800000000004907d5400000001604cfba4a0000000032848dd6500000000000b4efd2000accbbcbf11d2494006aa96c5f88e922a0000000035c50dd25000001c11cd23ac90800000000005187e5000000000ea8f4eab40000000097247735a000002ddbb5328aaa000001b31b99943494000000006a0d2ba220000047850c47711a000000005f8176f4a80000159a3c2ef4d54000000004f855f4b4000000007549e675a000001dc1ae284a8a8000000034ac465e1400000000744ae3a220000000096ca2754a
  | 4, 13 => 0x142106eb2800000003661a8755400000a00bbcd716aa00000000001449f9400000260942156d2a800000002c11947490000000019363c2eaa0000058b7546515550000022411d165925000000d8177994a4a8000000012a21f4e94000000009065e750a001679779ae2844928000000025b3d85e14000000006b8c63a2a000000009502a274a000003552824f0d2a800000000003cc7d540000000000265bf2000000000bfa791d6500000000000458fd2000000000004067d5400000000aece89ec200000000946651d55
  | 4, 14 => 0x6aa69cdaa800000000006077d9400000000870ca3aca0000000050c47792a000000003b1329aad000000bbcca13ea5a80000000162de52f2a0000000000059df5100000000000814faa800000000006037d540000000000340beca000000005aeaecf61001aa97c17e23a48a800000003554785d5000000000002d63ec0000000005a8185e600000018a17e23b4950000000023c2ffcd68000006e2bbcca1a4a00000000a5d2da79a00000000000d68faa800000000005e47e40000000012d8c6aeaa000000008f06b751a
  | 4, 15 => 0x5716b07b2800000bbcca025a5a8000000017d0ca3aaa000000008f0bff34a00000000000341eb5000000002672826d440000000162dac1f4a0000000091058b54a000000001940e7aad000000000000c5f968000000015a8ca3a420000000062e475b6400000000000b76fd0000000000004fe7e54000005a850847b848000000000005d7d1a000000006aa7a0baa800000002ddb583e9000000001b02ac1eca000004b66f65f87550000000000065dbad000000000005db7d540000087e650c6aaaa00000000d251e1745
  | 5, 0 => 0x37b69adb2800000002b71c13d80000000018725b2f0a0000000000019df6500000000564a8c7d0800000000002d37d5000000001b46b79eca000000008f11cd750000000005605e35d50000000013d9cd7484000000019e4ca3aca000000003282d7c1a00000000651328eb2800000000000867e8400000000c1cb4f2340000000092a47735a000000004c05059ad000001aa93e17e349400000000000f43ec2000000008dd19175500000336d5d328692800000003544785d5400000001afcca3a4a000004b635c629515
  | 5, 1 => 0x5ac328e92000000ee0ca18d5554000000015623c4e940000000000136df94000002b222716474a800000000ca164745400000b17590591d2a00000000bb66a1d15000000002d4552baa000000000001bb7d8400000001b8cca3aca00000000cdaf29755000000004ce7d8bc08000012a1b0194a568000000007348eba420000000031a61dd6500000000000341e95000000000001ba7d44004b62fc47444423400000000bf4651d650000016a2993aca8800000127e3c282595000000000ea9c2aeaa000004c1706bbcb55
  | 5, 2 => 0x3c6fb20000011e0ca18d5454000000000023deeb4000000000011fb75a0000025b34d2fd1ad00096cbbcca18d155400000000ee96a2ea80000030535c651925000000006aa762baa800000003662897590000000014c8cfdad400000000001acdf95000002b228239ae10800000001ab8ace968000000012d9ae6734000006cc3282b4d65001aaa5b2ef3282aa8008f05f88e8b4906800000000b2d4baea80000000000041b75a0000026a9cd164b20800001afeb7994349400000001aaa1d2e8a000000009566b9745
  | 5, 3 => 0x6c169adb28000000024b91d6d5000000ac92d8ca4ab400000000320475d21000000001ae27ee8a8000000025b25e5e54000000019d839af2a000000000019a9f65000000000008dbbad000000000003c97e44000000019d93dbcca000006aa6b067cd65000000005b3350eaa800000000005dd7e5000000001a9a232f0a000006ccade650d2500000000582504f30000000001480b2795000000d553008ea6aa000004b62e447711a000003554b66b89ca800000002390291d4400000001aa8593d2a000000007946b9745
  | 5, 4 => 0x12d8bf11d07f08d000000000000947d9400000000003043f4a00000000328491d250015926ab60165145000000000003757d84000000000022f3eaa00000000730dd0f64000002541ae35068a800000000005987e800000000176cd43aa2000002ef2fc47692a0000013d9cd2fce1080000000207a255e44000005ecb514ca6a800000000d551e17550000000000046afd2000000000004ae7d5400000b17574ca1a4a00000000000bd7b6a00000000000a8cfd0800000000006797e540000000074439aea2000000005eca65354
  | 5, 5 => 0x44641f9cd000000000006247d5400000000bc4cc72d400000000d54a09e65000000000004a2fb080000000371cb65e540000000000275bf2200000000d852d9755000003552c016472a8000012da541a89528000000006b869aeaa00000000d4c6a1d550000000000096dbcd000000000b48acf068000003144745958340025b3605de65215a0000000061c2f2eaa8000000000043fdd2800000000001443ec8000000000006a9f5500000000000d52fca800000003660da3e940000093d2663c0eaa0000000039a471d21
  | 5, 6 => 0x34c3a2e9080096c650bf11d846800000000002e53f2800000000d551f9755000001b79cd23a490800000002b33583d9400000000bbcea3a400000000000042df65000000003f35a8baa0000010fda6994c568000000012d9122f220000059e820bbe39a000000005d88f0baa800000002fa1df75540000000162c5bbd2a000000000006adf54000003664b66ac9c2800000000004b2de2800000ab0650c69aca0000000000177df90000001b79cd23a690800000000bc977754400000000002fd3f4a00000000000f1f78a
  | 5, 7 => 0xa74fb2800000000002b6f568006aa96c5f88e8a2a00000000ac31ae74a000003664b66b89ca8000005f88e896a4a800000ab07348e9a42000004785de65311a0000000044650d3ad000000001e53c85e5400000770d60cfcab400000000516651d64000000001940856ad0000000027d970b568000000000036ebf2a000005005de5c295a00000000581328eb2800000000003277e90000000019a235aeaa00000000000935f6400000000164284e8a800000002aeb4ead6800000d54f7c592d0a0000000069e4eb92a
  | 5, 8 => 0x6aa88cbca8000000025413ead68000000016625b2f220000000087c735750000002b01ae16472a800a392d8bf11d84680000000000269bf22000004788c22d265a0000000000066afb0800000b50a113c709000000d546a05938aa00000000000ab9f54000000000002c8faa8000000035299f75940000000000259bf28000000005a85e5d1400000000000b5afb0800000000003267e9400000001b3144baca000000006b4b5de6100000000360572f2a000000000001517d9400000588628569a48000002ef3a2650d21
  | 5, 9 => 0x27b329e150000000030bcb65e5400000ac8f7c594d1400000000cdb3c97550012d8bf11d23108d000000000004537d5400000001119afe7140000000000196df65000002cf4b66e83aa0000000026011dcd28000000011c88eaea000000000b66789d6500000000000afefb20000000000068b7e54000005ae7442eb84200000000000d3bb5a00000000194159e0d000000000001917d84000005de5f810d25400000535328634d65000000004b64713cd000000002894fa3e4000000000002ce3f4000000000dc61cd795
  | 5, 10 => 0x8c9bad000000bbc8e863a4a800000001a88ca3a4a000001ae27c261925000000005ed16af4a800001aaab04461e5400000001a6c7e2eaa0000000039a499d210000000069796cbc2800000002e9c785d44000000006b8d1ba2a00000000c152d9795000000005bb6b07d0000000734d08b27044000000019e45abd2a00000000ac830ee9a00000000177156f2a0000000014c9d95440000009065a4b22a0a000000008d69ef64a000000005bb770bc80000000023c25e5d54000000012a0d45a3400235aef2fc47611a
  | 5, 11 => 0x634fd0800000000001a9f56800000000001eebf220000026e2fc47692a000000003583367b28000000021cb4dcd68000000017b4bcbaaa0000000059467dd2500000000000547ead000000000001287d9400000000f41e7aeaa000006cc9aa6519550000000037b33ee92800000000003fa7d5400000001338a136a2000002c039a2b4d2100000000000d30fca800000bc8c391da4a8000005de750be9ac2000000000016c9f940000000000071cfb28000000033043e5d5400000abb100594c94000005645a82c8e54
  | 5, 12 => 0x66d750baa800000002609a87454000000006b8c4ba2a000001ae3142c8c150000029ab053294b5000000bd0e697e3484000000012d9ae6714000005668f06515150000000066d872baa8000000022327ccd68000005a8a64a12a2800000000520761d20000000004464cabca8000000015a11de46800000000e20d43a2a000004b63a2175511000000005664f27b28000000024fc785d0000000001790593d2200000000d992d978500000177a203286b2800000002b146e3d54000007546b8ca2a2a000000009827a5d55
  | 5, 13 => 0x55831a7b2800000000d71407454000000000023c6e9400000000bdc2d5e9400000000581754baa800000000001bc7d840000099cd8055b520000000009822a1745001712c5cd55de1c2800000000001ca7d8400000001828593d2a00000000390629d210000000000092cfaa800b3d30577994255400000cf31188ea6aa0023c2ef32847611a00000000000908faa800000002231cd5d44005c49aa6b8a1220a000004786c02af24a00000000000954fca8008f0e34e691d444400000001b7aae9eca00000000336651d25
  | 5, 14 => 0x2edb60156d4a800000001b03216e8400000000b5030bcc800000000b66ef579500000000000746faa0000000000004f7e8400000cd12d8bf0eaa000000000017f5fa50000022335c35c9aa800000000006467d540000096d2a05acd14000000003502d7c5a00000336d5d16472a8000000021d4315d540000000179a539f22000004998f11b875500000000000218fb0800000000004ce7e4400000001b78bcbaaa00000000d36ad9d550000000058f328eb0800000001d531e5e540000096c47477c234000000000004d9f64
  | 5, 15 => 0x104fd28000000033b4465e5000000001b3235aea8000000009f71fa74a0000000049f8f0ba2000000000005087e4400000cdb100592c8a00000000001a85f65000000004784813ad000000000002c67d8400000ac111944cab40000069bac92d87950000000066aaba7b2800000002f21a87544000000000026cbeaa0000000039a399b610000000055816972d000000002ad9d13d8000000001940cfbaca000000000005ddf50000000001421a9aad0000000034a1947554006aa52a5f8568caa0000035835c67cd25
  | 6, 0 => 0x66d350e8a8000000020f40e5e14000007706b8c52a2a000006aaac12d8795000000004403a2e88800000ee177994956800000001b7a7d9f2a000000009f935678a000000003583a8eb0800000000006397d9400000ac9118594d140000000000070df510000000044c2fd3ad00096c5f88e807045400000000000e13ec20000000000048df6500000000000b76fb20000000021f994d528000006b4b514caca80000058b6b8bbcba5000000000d6106bca800000000001837d8400000000bdcca725400000000000cd1f61
  | 6, 1 => 0x6608f0ba28000000029a194b4a800000000002bebec80000058b6b0650d65001355779ae32848a800000000003bfdd68000006c088055b52a000000000002d3e5a000002804b65df1cd000001305a7969645400000000001623ec800000000cf235179500000000000795bc5000000001d899fd46800000001b32961f2a00000000001969f650000000050b3deeaa80096c5f88e895846800000c014d4ca1aca000006aa4322c8e95000003553583286b2800000000005bf7e8000000000002c6bf2200000000001a19f95
  | 6, 2 => 0x36356f4f67328000000000031e7e540000000000243bea200000000000653d1a00000000475390ba8800000000005437e540000000000093beaa000000007ecb517440000000027c39ae90800000002541c83d4400000000ea9bdaeaa00000000001685f94000000004ef2f368d0000010e8e691d544400000000ec4ca6a34000000000012ef74a00000000000d80fb280000162ddc194555400000000660cbbaca00000000ac50ea74a000000000006d17ad000000003304b65d5400000001306042e8a00000000000f2df95
  | 6, 3 => 0x16a1420f6c12000000b5138142609000000d550e9412caa00000000001749f5500000000000100fb2800000000002027d90000000011c88c2ea200000000000a6df540000000048b3a8ea8800000000006477d9400000001aaa179eca000000008dc29d741000000e691d12ac90800000001a6a7be9a800000d551ad3dacaa0000046b5de65251a00000000000b12fca80000000335b4e6d54000009822c855ad0a00000000764735750000003664b604a9ca8000000025b1c85d4400000d992d8ca22aa00000000d36351795
  | 6, 4 => 0x5985de7d0000000000001667d4400000000b507cbcc80000000089add0f54000000001ca23ae90800000000e098a7484000000000010abeaa00000000b24651d60000000006e3754bca800001354e69426444000005e87348eb242000000009fd3ecf95000000001cb23ae88800000ee1ac1ae1d5400000001338d3baa200000000d8d1e1755000000004fb9073a50000000033b4b65e1400000000f1de32f2a00000000874735750000000002954f7b2d000ac93557c0b28a2800000ab11e2370eaa00000000000f1774a
  | 6, 5 => 0x592fb20000000000025c7e9400000000b38e6ba22000000000013b5f950000023c1a834aa8a800000000004f47d500000000000304bf2a000000005128c9d65001356442ef3290a5000000a08e682930840000000000325beaa000000000019a1f55000000001a8159e0d000000000006af7d54000000000024bbea800000660ab10e8755000000002c9532baa000000002cc56e3d84000005007348eb840000000002fc59dd11000002b234e16552d000000bbd3d9cd708400000000d28cfda54001779cd2fc46c921
  | 6, 6 => 0x55a16b72d0000000000062e7d54000000000030f3eaa0000056e8ec73475100000366446512aaa8000012a0e691d644400000ad4bbc8e96c200000000a66652d6a000000000007f3ba5000000000006557d54000000019da232f2a000000000010ddf650000000056459e7aa00000000000429dd68000000011b853ae8a00000000001809f650000000027933f695000000001aead479500000000127d413ca00000000097c475b540000023c282157925000000000001f37d500000000000070bf480000058b4e4651925
  | 6, 7 => 0x6c0ade7b28000000023c4745d4400000000003543eaa000005885ecae8b64000001a69ae284c92800000000003897d4400000d554d4ca1aca0000035c5de65296a0000034db5c512cb2800b16bbcbf11d249400000001afe35aea80000000000036379a00000000512906ba2000000d60cf99b3594000000016798b9f4800000000ab02cae5a00000000598aba7b08000000025b11dcd6800000000002cc3f2000000000d562dde95000000006aa6d07aa8000000000049a7d54000000016ee5b2f28000000006c0aa9a54
  | 6, 8 => 0xe097e15a690800001661778292e8400000000ee0e6aea2000000004de735d2100000285cfb2f26aa800000002671797544000004f67348eb8420000000085eea275a00000000000982fca8000011b9ab0a74d1400000000000b0beaa00000000d37119795000000006aa65abaa800000001d52205e5400000ac8a3c5958b4000005c43825f8d11000000000008aefca800000000003287e9000000d992d8bf0ea8000000007707f755a000000002f65a8db20000000027d9cd3d4400000000002ef3ea2000002ef5d865291a
  | 6, 9 => 0x4b92fd3ad000000001e519fd56800000000003193f2a00000000c92651d65000000006aa820bca800000002b02883d90006aa9ab2a0590d0a000005c499cbe1381000000000003f5e950000000033cd583d9000000d54d356034ca0000059e6e8650d24000001d93605a8b2a0000000000024e7d9400000000a18e6ba42000005649782ca68a000000001cd33ee90800000001a698d6d940000000171266af0200000000001915f650000000000069bdad000001305a78ab695400000000734a7ba220000044d35c628d15
  | 6, 10 => 0x566874baa800000001ad1d4758000000000002f03f2000000588764ae875400000000000468fd0800000ded7799434940000000071cbf3a22000000005eca41b640000000056016574d000000002394615d4400000d54b00a1384a00000000001491f550000000061c9f67ca8000019e6b04b61e5400000d552d944aaaa000000005de751d21000003554fb2f26aa800000000000837e9400000000000df3ec2000000000001a9f6500000000000938faa800000001b02d77984000000012d8e8aea000000000b6667dd65
  | 6, 11 => 0x88bbc500000000294179b568000000016ecca3ac80000000082103d7910000025435f16b54d000001aa8ca0b5715400000001660d43aa200000000d8b1e17550000000043a664baa8000000000040dde6800000000734a9ba4200000000a86651d650000000047848abaa800001b32e2194355400000001b3255af0a002e25649aaa0a24a00000260cb62fc3a28000000013d873d96800000983100b4aa0a0000000087e65351a000003554b6570aaa80000000295194b56800000000000abfa5400000000754721751
  | 6, 12 => 0x2b24b66b91cd0000000000047edd28000008c22b453ccb4000000000010e775a000002b0cb623b1a5000000000006a67e54000000000005bfd34000002ef32808696a000000003b5338baa0000012d977994946800000000b50ebba2000000000794515755000002c42f65329aa00096cd80bf11d8468000000015be324eb4000000006e8d71b64000000000007b0fca800000000001bd7d84000000016ccd6baaa0000054935c628d25000000000005a8fb2000000002c02ba3d90000000000011cbf2a000000008a2b2de54
  | 6, 13 => 0x2f33a8eb0800000b50a1044505000000000eb0d72eaa000000008f08557550000000000025cfaa800000002c5d583d9400000000001023eca000004b65de65254a000000004675e79a5000000003554105e5000000b82d616a1cc800000000d36cb5755000000000002d0fa8800000002ac3aa9d68000000006b8b83a2a000006a63142c8e55000000000003f7eb5000000003081ef755400000000002a1bf4a000000000017a9f550000000027939ae908000000015d1d974800000000000121bec800000000d546b5d55
  | 6, 14 => 0x660328eb28000000017b2ba6d9000000001aa45abd2800000000c4d4b0f9500000000410329aad000000003552b87554000000013025eaeaa0000000039a611d21000000004d58e4ba0800000001ce3915d5000000001aa8b83aaa0000051c2fc47691a000002541ae32868a800000dbce691d648400000000002383ea200000000bf4ef57950000035fcb623a9aa800d365f88e89524940000000042c812eaa00000000a171e1745000000004b63a8ea8800000a60ca18d5554000008885f88ed234000005643502cac5a
  | 6, 15 => 0x13d9d4230e108000000014d1d15d44000005e87348e32420025b17e2c047611a00000000176284e8a8000015be6aa7ba96800000ac8f28594d340000043f5de65255a000000003ca440bca800000000002e5ed680000000000347beaa000000005205099240000021f1cd2fca88800000000003cddd68000000019b4bcba2a00000000a506b8f550000025b35c2fd1ad000000000006cc7e5400000000b110c9ec800000000001895f95000000000000ebbad0000012a241969942800000001aa85abd2a000003aa5de65255a
  | 7, 0 => 0x58b4f27b2800000000e414274840056f8f11b97786aa0000000000040375a0000000000029afaa8000000000032f7d54002ef31a5f88e924a000004785de65291a000000005b32f2eaa800000000003db7e4400000001040a62eaa0000000072665351a000000006aa4fcf2a8000000033c979755400000000002d13eca000000009331ae75a00000000000290fa8800000000006d47e54000000000019fbeaa00000000770635755000000004a86b95cd000000000006a57e9400000000001fc3eaa0000000000084df65
  | 7, 1 => 0x6c08dabaa8000000000022e7d9400000b66ee1ac0f2a0000058b950650d55000000004b62afaad0000000023727b795400000000003513eca00000000b302c9e91000000000004acfb2000000002673ed5e04000005de650419aca000005628f0d5a34a000000001941f9a8d00000000000462dd6800000001b793dbcca000001ae3482c9c150000000065e4f6f3280000000355179745400000001b30812eaa00000000000d37b6a00000000598754bc8800000002082205e4400000001040bceab400000000d54e9d755
  | 7, 2 => 0x680fb2800000000001fcf5680000088cbbcca4ab400000000ac82cae9a0000000058b3faeb2800000000e918a748400000001660f4bac2000000006be2afa9a000000006cc4b0bca800000000002357e800000000040852ecb400000000c14651d65000000006d18f0baa8000000025b28fd5280000000000029beca0000000044067dd6500000000194159e2d000000b514c942505000000001042072f2a00000000001a0df550000000000024afb08000000027b16974500000096c6288ee2340000000096cb11754
  | 7, 3 => 0x50b7c4bc2800001679b919435900000000000130bf40000000006e4650d64000000004b64b73cd0000000014017c79800000000000188bec2000004d53142ca64a0000000069b328e928000000025b2885d500000000176e3c2e8a0000053539a5f8d21000000005bb178f520000000023c46f5d4000000001800f4bac800000000c214a0f95000000000007bcfc88000000019091d6d84000000000023c6eb400000000000a5775a00000000169151a850000015ccd713c349400000b174d4ca1aca000000008d6d5b34a
  | 7, 4 => 0xbecfaa800000002892c0795000000d54c914134ca00000000b352d9790000000002894b1aad000000000004e87e54000000000033cbeca000000000004d1f650000034c5c49503c2800000000002677e84000000015ecea3ac2000004515de5c295a000002b7c785e71ad0000000034d975755400000000000343ec20000000000101374a00000000000ca6fb2800000002b02c43d900000088c5f88eca34000006aa88ca25555000ea97797e23b08d0000000025b179d52800000000002733f2800000472504475651
  | 7, 5 => 0x4675df9a5000000000003217e8000000001a627d9f2a000000000e619d755000000004f269b9ad0000000000043add2800000000001143f220000035835c628d25000001ae1ae156d2a80000000260c465e1400000001284ca5a34000004fd9aa2ca68a000000006aa57e7aa8000000034c43a5d14000000015825b4f14000000000010c2f5a00000000000ba6fa8800000002230835e5400000000001473ea8000000000011af74a0000000039c5747b2000000000001b17d8400000001119482ea8000004466b8a2715a
  | 7, 6 => 0x6cc794bca800000003484785d5400000001119ae6714002e24482fc47610a000003662ef328692800001aa94a8ad5954000000015613ddcd4000000008fc9ef65a0000000019431aeb2800d552d8bf11d045400000d992d8ca0aaa00000000a165e5d51000002b71cd23a690800000000000877e800000000162d4aaeaa0025b4832fc47610a00000177994053495000000001ae289e5a80000000000147fab4001b02ef35c650925000000004d557f3a50000000034db303d9400000000e60e69ec00017799431a0a4965
  | 7, 7 => 0x1c1a9523b88d000000003554645d5400000b16bbcd41aaa000000003904add21000000001cd324e9080000000000395dd2800000000003153f2a00000000000acef5a000000004b630f3ad0000000000025f7d8400000000c50ca5ad400000000ced1e17550000025b19423b88d000000000001f9f5a800000d551e0592c8a00000000000999fa100000355478144b2a800000000004a9dd2800000000b5065bcc8000000000004b5f650000023c46e4f6b2a8000000023c184d46800000000d354ae6b400000000b30d60fa1
  | 7, 8 => 0x171260b60156942800000000003647d5000000001a6cf4baca000006cc96c650d55000000000009b8fca00000167a5b1d11d440000000162ccfba4a000000009f704279a000000000870e4bc88000000000016c7d54000000000015f3ec800000000001991f5500000000000d10faa8000000035fd583d94000000018d1e52f0a00000000001875f550012d97799423b08d0000016cddc19f55540000000075014bac20000000000096379a00000000000b92fca000000000006437e940000000111947ea9400000000d54a3dd55
  | 7, 9 => 0x7e2fc88000000035f9073d940000058073456b842000000005de751d6100000000472504b288000000000050d7e5000000000650c83ac0000000003385f9d24000000006ccab07b2800000002ac194b5a800000000b60e6ba40000000006b8adb95a00000000000c0cfb2800001354e411d6444000000006505a78b400000000000b09f64000000d71a816ae0a80000000223289d568000000019e578b74a0000000000040b75a000000006aa87cba280000144a6aa82695000000000a4030bcc80000000000024df65
  | 7, 10 => 0x2cafa88000000026511d6d40004b65de65014c2b40000000096c4c355a00000000000414fb2800000000004157e54000000012d93e66b40000000093c5e5d150000000065e69adb280000000000410dd680000000000288bf200000000096ccc9755000000005122f2eaa000000000004b7dd6800000000a60c6aeaa000000005de5c395a0000000000074fbad0000012d88e864c468000000016eddbaf200000000034a2d5e55000000004802e1aa5000000002fd3b85e54004a88f05f88ec2140026ac8a39a475101
  | 7, 11 => 0x2c4284e92000000002b1c469e2800000000f056a2ea800000000b163f17550000016c2d4284e100000000016ead45d50000004f67348c3842000004d5950d7638a0000025797e23b48d0000015ed7a17c2d8400000ced1188ea6aa003552c052a2b46550000026017e23b28d000000002b22b1795000000d54a60ca2aaa000004b64404753550000000000099cfc8000000000005157e4000000001b44593d2a0000000023a41735a00000000000a7cfb2800000000005b97e80000000005e4bb3a2a000004788dcd59345
  | 7, 12 => 0x759bcd000000000e694474440000000000285bf2a000000009cb2d979500000000000708fb28005de880bf11d2494000000000034d3eaa00000000001545f65000000006685c8db2800000000006aa7e94000008e45f88eaa22000000005a835175400000000000664fb2800001a5e5b2b85554000003904744c324200000000000b69f64000003662ef3286b20000000000019af568000000015190c9f48000000008f042d75500000165994162e3200000000336d5a3d5400000000001e2eeb400000000328635d21
  | 7, 13 => 0x69b3feeb28000000034da585e5400000adf1b97796aa000000008dd1ad7450000000034d6615b5000cecbbcbf11d2494000005966502eb84800000000c00651d65000003554b6164b42800000003622955d54000000013ee609f2a000006aa4e4651925000000003aa4f7b2d000000000005c87e5400000000bd95d1ec8000006aa5043f1655000000005588f13ad00000000000562bd6800000d992d9c18eaa0000000000117df54000001d92d43b2a88000000001ba0735d5000000d526505ab8aa000000008e4895751
  | 7, 14 => 0x668754baa80000000352c3f5d5400000000000853eca0000066a5de650d65000000003916e8baa000000003661797554000000011e17ce69400000000000773d5a00000000000dc0fb28000000033c8bb7a54000000010790b2f0a0000059e8dcbbcb55000000004b62fd3a500000000336cbb5d54000005047343db84200000000001a55f95000002c5c78328a8a800000003550ce5d54000008d6734bf2a220000000035c661d2500000000000203bad00000000000561be680000000000210bf22000000000019e9f95
  | 7, 15 => 0x248fb2800000000002547d5400000001339413ca200000000001089f910000000000098cfa80000000000059b7e8000000001b31dc2f2a000000000013ddf510000000043e5c99ad000000000004725d4000000000002e6beaa0000000093e29d754000000006aa794bc28000000023c0b4d9280000000000193bf420000000000082df640000000058b3c8eb2800000001d52c45d500000000000036bec800000000b76ed5790000000000008acfca000000002fd3aa5e5400000d54d3cb4b22a0000056f982bbcb55
  | 8, 0 => 0x3395c8db2800000000004817d4400000001b325b2f2a00000000596651d240000000000045efb28000000000018f7d8000000001449f1af080000059e99cbbcb910000016a299328a8a0000012d9779d45544000000014c9dc4f34000000000009a1fa10000000055d69b5b5000000002b0bca9e68000006c0b515534a80000000096cd9574500000000000cbcfb2800000001a6b396d94000000000036f3f2a00000000b6667dd250000000057b7047b08000000021f2325d5400000d5513c55ad0a000004b66b465255a
  | 8, 1 => 0x18c17e23b495000000000004c27e4400000ac9355aec714000000004f6249e65000000001e916be2d0000000025b3775d44000000007305abca2000000000018cdf550000000036f3907b080000000000179f468000000012d9192f2a00000000d9f560f65000000006bf96cbaa800000000003697d54000000013ecf7dab400000000001291f540000000000030afb28000000021f27bd96800000cd5560ca1aca0000034a2fc4fa92a000001d51cd314a88800000001ca97e9d28000000000019f5eb400000000001ab1f65
  | 8, 2 => 0x660750baa8000000033cbaa5e54000000000007abeca0000000099c2d5e91000000005122f0ea800000000336cfb3d54000000016cdd52f2a00000000d54651d250000000017916be2d000000000cf8b5f168000007706b8cfaa2a002cf4788dcbbc3550000025b3565718a5000001aaa3c3564d14000005309c8ca623400000000520651d2400000000543754bca8000000000038b7d5400000001712324e94000000003282dfc5a000000006bf89a7aa800000002a1c785d5400000000000f4fad4000000004f640b65a
  | 8, 3 => 0x34dd6416474a8000000000016a7d5400000000e71cc1ec8000000006b8c52baa000002aeb4f3294950000000034d99f75940000000000190bf4800000000dbc7f5d65000000000005a8faa0000000033c957759400000d546505938aa00000000001901f950000000018716572d0000000000033a7d8400000001701daaf2000000000cc054dd25000000005605136b5000000003603aa5d540000000000082eeb400000000000151f650000025b1ae328a8a800000000005f57d54000008d67348c2a2200000000874881755
  | 8, 4 => 0x3665005de5ca80000000144a20759400000000001dc6eb4000006aa950650d55000000005925de7b0800000002b7d6c3d8000000001679b91ec800000000acc67dd250000036644623a9aa800000000003467d84000000000018b3f4200000000d547fdd650000000000096dbc50000009ecea17e708400000000002bf3eca000004783904755110000000000042cfca800000000002d17d5400000001339b0372000000000b16651d65000000006aa330eb2800000000006177e540000000197a232eaa00000000cd12d9755
  | 8, 5 => 0x520fb0000b3d2d8bf11d846800000000a2441baca0000056433e2cac5a0000000000062cfd20000000025644f9e2800000001792541f22000000009509f2b5a000000003773a8e908000013065435c2e5400000cf1590591d2a00000000874d3735a00000000000b6afd2000000002c5d323e94000009aab50a1382800000000000df9f610000000046e6a2ba28000000000069d7d94000000011b93aae8a00000000cd82d5e55000000006ad3d2eb2800000002f719475500000000162ddeaf2a000005985de474b61
  | 8, 6 => 0x26a91d169925000000000006707d5400000000000d73eca000000009ded36b5a000000006aa164f4a000000bbd3d994b0a800000001800cfbaca000004b639a5f8d110000033ccb623a9aa8000012096a1427050000000000026d3f2a00000000cf31197850000000000081bbc5000000000003bbdd58000000000023fbeaa000000000019c9f6500000000000b86fb20000000025b34dcd6800000000d714436c800000000dc71ad7550000000069b770bca800000e616a1d6348000000000003183f2a000000009502b2e5a
  | 8, 7 => 0x12d8bf11d05308d0009ab208d71424414004d5982bbcca12aa0000056f8d69ee65a000000001d22fce9080000162da6994659400000001aa852bcca0000056f980bbe35a0000000046b106baa800001b325b2b85554000006486b8a1324a00000000c391e1745000000000007defca800b886b8c50b2305400000000000e83ea20000000096cdd1744000000000002defaa800000000001777d44000000000027b3ea000000000000965f9500000000000868fb080000000235a7bd968000005306b8ca2a2a00000000001091f95
  | 8, 8 => 0x29041adb20000000000042b7d44000000000020fbf2a00000000b76651d60000000005588d73ad000000000005467e90000000000029dbeca0000017e23a25e91a00000000634794bca800000e51b02d4595000000000000ff7ab400000000000c71f95000000006aa3beeaa800000000ca18d749400000000000e2bea200000000c80ea9795001b31779940524b2800000003551fd759400000cf311944aaaa00000000000215f61000002c5b4f328c92800000003550af7994000005de65014d2d400000000001811f65
  | 8, 9 => 0x668328eb28000000030d52a3e5400000001a99a736aa000000000010c9f610000034dc462fc3aa800000002c59ad75540000000073432ba42000006e3b3d2d8795000000005fa33eeb280000000336ae46d940000000000204beaa00000000000955f64000000004b63a8ba8800000000e6980748400000ced118bf0eaa00000000c352a0f9500000000000aaafb0800000000006e27e54000000000023d3eaa000004783724755110000000069b3faeb2800000000002217e8400000000628923a4a000001ae3142c8d15
  | 8, 10 => 0x5584407b280000000223157d568000008fc6b8a12a2a00000000d54651d640000000059d5de7d0800000bbce69943484000000013ecd71eaa00000000abf1e274a0000000051c9513a50000000034d95775940000000000298deb400000000a246a1d5400000000000877bad0000000015e1a8b46800000001aa86a2f2a00000000d55264f55000000000009cefca800000000004727d4000000001aa92c2f2a00000000001ad5f95000001779941df4950000000016a062799000000982d7055b52a000000005dc65391a
  | 8, 11 => 0x1d519431aaaa800000003554bb5d5400000000ea9192f2a00000000001049f9500000000220330eb2800000003532bf3d540000000000277deb400000000001395f950000023b28039ab280000000025b2d75d4400000001aa4d43aaa00000000001389f5500000000000992fc8000000000006627d9400000000000c8bec000000000cf30e5755000000004b633faad000000001a6b2dcd6b552ef5045f88e904a00000000000579f54000000005db16ef4a800000b50a10293090000000014a2609f2a0000000069e4df92a
  | 8, 12 => 0x1cd23ae90000000002c0a793d94000000012d95baea80017797e23a3f211a000000004d56ab9c50000000025b10b5d540000000162d3dbcca00000000820b51754000000006aa900baa800000003551fb75940000000130544baaa00000000000981fa10000000039f726baa8000000000023e7e540058b6c0bbcca12ca00000000000653d6a000000006c6ade7b28000000036bb4d6d9400000000decca3a4a00000000556590f55000000004b650d3ad0000000021d194d568006aa96ca088ea4aa0000000000092df65
  | 8, 13 => 0x5629ab3a5000000003495623d5400000000f240d2f22000000009331e274a0000000058b8d6baa8000000016a193749000000b8944855ad08001bdaef2fc4749250000000067896cbc2800000000004fbbd68000000000028ebeaa00000000001959f55000000003f7329aad000000000005dd7e44000000006506a6ab400000000001266f5a0000000047816bb2500000145977994a568000000012e65c2f2a000002bc53065251a0000000064396cbca800000003555283e54000006b0650c69aca00000000d04651d25
  | 8, 14 => 0x1710e697e164608800000000ea0ea758400000000000d6fa3400000000001ae1f65000000005ef9f27ca00000000000529bd68000000011ad102eaa0000000088cb51754000000004b62f3aad000000000004c37e4400000000650c7bac2000000006c0751d6100000000000b60fca00000167a85aef2e5400000a6a6b8ca1a4a00000000d541cd7950000035fd6f9aa5aa800000000002a07d5000000ac91356a1ca80000000088c65355a00000000000c7efca800000001ba0783d90000000000020c3f2a00000000b3ce68f64
  | 8, 15 => 0x52a3516ad000000001430b2b968000000011c975ae8200000000001425f9400000000000bb6fca800000001d2af66d9000000000000373ec800000360580735c210000000056a8f0ba88000000000041a7e44000000000015ebeca000000000003fb75a0000016a1420f6e12000001aaa820aa5a5400000000bfcd472b400000000000945f640000026ab5e165945000000000002d47d8000000a447348eb22200000000001645f6000000000000cf6fb28000000000037b7d940000000144855bd2000000000000745f61
  | 9, 0 => 0x6a28f0baa800000000004abde280000000127e392ea0003553605de6509650000024c3605a8d2a000001679ba3602d90000000000036f3f4a002b22d45322b46540000035555d328692800000003305583d90000000019b6232eaa0000069b88c475355000000004678ccba2800000000006197d5400000000001183f4a00000000daf574f650000015e19431a692800000000003bdde6800000d992da268f0a00000679ac02c8e9500000000000d82fb28000000034c4465e14000000000005afd340000035b5ecb51a64
  | 9, 1 => 0x2269cd2fc688800000000000d4de68000000016ce991f4a00000000001731f950000000000088dbcd00000000311c785d5400000000002c33ea800000000d30a09e550000033455d87c3aa800000002674405d04000000017d05abd2a000005985de650d610000016599415ae32000000000005577d94000000016edd52f280000000000141df94000000001c1342e888000015921f0b2992800000001aa8812eaa00000000001521fa40005f88e8ad15740d000000000005bf7e9000000001b46ac1eca00000398728b50754
  | 9, 2 => 0x37b328e908000000033ccb65e14000009832a05a9d2a00000000d553ecf950000000056f8e4ba880000162eac194359400000000000676eb400000000ac12da79a0000000000062afd2800001aaa7dcb61e54000008f11b8d42a2a000002d45327655100000016a1260bae120000012d8ca17e946800000d54a3c5938aa000000000006c9f61000000004ce6b8dc8800000002c5c465e54000000006a05a78340000067996c5f8755000000002f439adb08000000021f3395d5400000000650c83a4000000000000929f95
  | 9, 3 => 0x1ae284e928000000000043ddd2800000001060ca3aaa000000005e85f0b6100000000000b68fd0800b8935577994852800000000002153eaa000006aa96cd5938500000355358580732800001306541942554000000000022ebf28000000000008c9fa50000000000033fe950000016215d1d93480002ef3286348e924a000002c02842b6c2a0000000000053afaa000000000003257e5400000001b16b79eca0000000096c7057510000025b17e28528d000001aa95f8b23954006605de5f88e924a000000009265fa75a
  | 9, 4 => 0x2279ae31468a80000000311c785d1400000001659779f4000000000a87041795000000006799f67ca80000000000206dd280000000000339bf2a001b02d44e050982400000000000d8cfb2800000002dd99f759000000000000007f3400000000d809ede650000000040d35cbaa800000003302e26d9400000000002e53f2200000000ab0ea275a0000000051216af4a000000002b899f749400000b89306560f0a00000000bb67a5d55000000004a816b74d000000003552b67554000000015625b4eb400000000ac9518fa4
  | 9, 5 => 0x5bb33aeb0000000000003297e84000002fc47417c2340000000091d1e17550000000041e2f3aa5000001b79d53581e5400000000000cdbeca00000000001831f65000000000007d2faa80000000336b4d6d94000000006e4b4ba2200000000000a16f5a000000006a651eeaa800000002cd194758000000acd2d88ea6aa00000000d542e5e550000026acac16534500000000000495dd6800000000003053f4a00000000d342b1e55000000002cc320eb0800000ac4b485d705000000d551e05a2caa000002ef3281ce55a
  | 9, 6 => 0x36659e96c3ca000000000002337d84000000000011fbeaa00000000000641f64000000006a2ab07b28000019b6b20b2395400000000002a5bf4a00000000001315f51000000003aa33faad000000000006347e5400000951220d44a14000000008f0905755000000000009acfca8000000028599f755400000001a95d52f2a0000000088c8c97950000000040f44ab48800000003279a8755400000000000aebeaa00000000584651d64001aaa6a91d164922800000ee1b02d4595000000000002643ea0000000007541f5795
  | 9, 7 => 0x43e6af9a500000000352c785d54000000017f4ca3aca000000000005d7d5a000000004b62c8ba28000000030e1a8755400000000f28ca6ab4000002ef2fc4fa92a000000005ed9f67ca800000000002457d94000000000031f3f4a00000000d36d35b650000026017e23b48d0000000000064f7d5400000000000007f5400000000001699fa4000000005c43a8ea88000000014a994d46800000001aa9c9aeaa0000000039a4add2100000000588728baa00000000000110dd2800000bae734bf1a22000000000018edf65
  | 9, 8 => 0x2203d2eb2800000002674b55e0400000000002fe3eca0000000099c475b50000000004b6571aa50000000000041d7e44006e35de5f88e924a00000000ac111a79a000000004ef2d368d0000000023c0b4d96800000000f29e42f0a00000000000f19f95000000004b62fd3ad000000003540b4795400000000e4dac4eb400000000001971fa5000000006aa96cbca80000000364cb65e14000000000016b3ea2000004a86b86b8b55000000006a68f0ba280000000367cbb5d5400000000c5cbf1ec800000000001511f61
  | 9, 9 => 0x1779943206b0800000000e899474840000050473422282200000000ab0734f6000000000358329695000000ddce697e348400000000003463f2a000000000019e5fa50000000000043efca800000000006cf7d94000000007503db2c2000000000016f5fa0000001b79cd2fa690800000002670b25a0400000000000fbfa3400000000001795f90000000000004d2fd0800000000003337d840000000162da51eca00000000001129f9500000000000dbefd28000000000054c7e8400000b3cbd0e696c20000000096c995795
  | 9, 10 => 0x355478350a8a8000000013d8837994000000012d9bdaeaa000006cc96c47535400000000000a3cfa8800001aa9a69946594006aaadea08bf184a0000059a5de650d60000000004ce968bc0800000b50a10ad709000000000720ca3a42000004c02fc47711a00000000459794bca0000000000068e7d54000000000036d3f2a0000034d69465296a000003550fc144b2a8000000016599f759000000000c78ca3aca0000000000067fd6a0000027d9792ec6aa800000001d8a799d6800000001b45e52f2a000004788dc651515
  | 9, 11 => 0x34e351cad000001aaa540b53a54000000000035dbeca00000000d24a09e550000033b2ef3286b2800000000003e1dd680000000067ccdbaca0000000087ccc975500000000000d56fca8000000000069e7e940000096cd695c68b400000451596651c540000000000063efb0800000003554105e1400000001b8d413cca002cf3605deb50a64000000000009d4fca00000000000170f56800000000002cfbf2a00000000d543597950000000028c23bc950000000036627b799400000cdabbcca1a4a0000000083cf61785
  | 9, 12 => 0x3555628f03aa8000000016a0a17950000000016ce5b2f2a00000000001431f9100000000000b04fb20000000000069c7e5400000000dc4ca3a4a00000000cbd0f9755001b31b02ef3284b2800000000d719f7494000000000035cbeca00000000cc0ea9755000000004b627d9ad000000002584785d1400000000000e93ec200000000ba51e17450000000019f336e90800000000001a8f468000005de5f08d96c200000000d549f5e5500000000000688fb20000000017b1cd6d8000000d995be3c0eaa0000000073e67dd25
  | 9, 13 => 0x1b0164156d2a800000a08e69097084000000000035bbeca0000000096cd7f38a000001d51ae314a8a8000000000014b7d540000000067ccdba4a000000008e442575100000000000506faa0000011e237179545400000001801d52f2a0000000038254dd21000000003915a8baa0000000000053c7d84000008f0bbcca4a340000000093d1e1745000000004d5838bc08000000000010fbd6800000001afda6b6ca000006aa96c5f8745000000006cc14af32800000000003a07d80000000012b0594d1400000000dbd5bcf65
  | 9, 14 => 0xd00fb2800000002b52ef3d840000000159aac1eca000000000019e1f95000000000870e6bc8800000000005c67d5400000000003663f4a0000000000037dfa1000001d535c5df1cd000d551e177a82495400000ac9119ae47340022317e23a25611a000003553aa188b4a800000000006c77e5400000000003623eca00000000000cb775a000000004cb23ada88000000028e9947554000000016ce3c2eaa00000000d99504fa5000000bf13e12b495000000000003217e8400000000000a33eaa000000009827f5d55
  | 9, 15 => 0x23c28239aa888000019b6aec3e1d5400000000f005aed140000000035c629d25000000000008e8fa8800000002ed99474540000000000209eeb40000066d9aa2c9645000000000de0e6bca80000000144873d568000009aad74bf46940000000000161df640000000041081cbc2800000001b4179b46800000001306442e8a000005c4580734d11000000006aaab07b2800000000ef8b5f168000000018b6082f2a00000000001789f90000000d41a516ae2a8000017126717e1d040000060a650c6b2ca00000000000751d20
  | 10, 0 => 0x26ab5d15794500000000355194759400000d4d120592d0a00000000d372017550000000000032efb28000000032f43a5d54000000000015e5ed400000000acc9ede6500000000000d20faa800000001d51ae5d5400000000a98bf4eb400000000000a2df6400000000000114fca800000002390325d44000000000026f3f2800000000738bd9b640000000069b6287d2800000000006ca7e5400000001afdd52eaa000000009329eee5a0000000066869adb2000000002231ae5d140058b96cbbcca0aaa000003682b847691a
  | 10, 1 => 0x8dbba50000000028e994745400000001b7a269f2a000006aa88cd713950017126ab60581125000000003551e97594000000007508c3a42000000000007bfd5a000000005588733ad000000000001a8f56800000001118e42ea200000000ac89fee5a000000001d412aeb080000000000467dd2800000000001ce3ec0000000004407f5d65000000006cc33eeb2800000002231ae5d5400000000002703eaa00000000a0b3ecf950000000035a5a8f32000000000004497e5400000001b8e7d9f2a00000000600b51b64
  | 10, 2 => 0x2cefa80000000000062f7d54000000010418f2f2a000005628f11b87550000000027b39ae1080000000000171f56800000001668569f40000000000018b5f95000000000008b2fca0000000022325b9e68000000010f8566cb4000000005deb24f64000000004ca6c0dc800000000362a7b7994000000019b439aeaa0000047639a475511000001ac2c0285615000000000004337d84000000013ce1f2eaa00000000d4ad35b65000000004ef9827aa800000000006487d54004b66b45f88ec23400000000001415f95
  | 10, 3 => 0x790fca800000002aec3f9d6800000000002fcbeca00000000d8c9ede64000000001d30bae90800000000006637d540000000142c5abd2a00000000abb0fa74a0012d9779ae32828a800000001a69cd6d8000000001a4dabb6aa000000004f8721d2100000000000d4afca800000001ae0abea6800000000002086f1400000000000785f640000000010b14af32800000000002737d940000000171153ce9400000000cecd35b650000026ab583294ad0008f0be0bf11d84280000000000079eeb400000000d374ccfa5
  | 10, 4 => 0x2cf4b64f732d000000002308b4b96800000000001bebec0000004b63286355550000000027c157d2d000000000002a47d50000000015b9c69ec2000006aaab0a08e65000002cf2ef3a86b08000000034dc395d54000000013045bbd2a00000000000b7b74a0000028b2d4284e0a000000002c5979755400000000003593f2a00000000000725f61001aa8bf11d16460a800000002ea4725d44000005a8508a0b840000004b62fc5a650a00000000304329c95000000003343303d9400000b166505ab8aa0000000000118f74a
  | 10, 5 => 0x15be5b17e23b08d000000000006d57d9400000000e9cca6ab4000003aa6b06b87550000000000034cfa88000000016218a7490000000012d8d72e8a00000000328645d61000000000008d3ba5000000001dc19fd468000009506508ed2340000000039a5e5d110000000000087fbad0000000000008e7d90000000000016abec20000000000057df55000003664b6328aaa800000003551a87454000009f66b8bc9a2a00000000726ded755000000006b48f0baa800000000ea05d7484000000010e53decb40000000099c6a1d51
  | 10, 6 => 0x512358eaa0000005f88e8ace06800000001a6e7d9f2a00000000000909f65000000006aa148f2a800000f7d77994a56800000000000f17ad400000000dc71197950000000047814bb2d0000000034d8735e5400000b66d60cf9aca000005649582ca68a0000000000036cfa8800000000000d9de6800000001712cd1f20000000008e42b575100000000000398fa8800000000005fe7d94000009aabbcca5234002e24d52fc50a10a001354d7142156c0a800001591d52c41d5000000001aaa5b2f2800000000d551ad745
  | 10, 7 => 0x1cd144f30800001118bf11d84680000000000220beaa0000059e5a8509c240000000056418574d0000000035343e5d140000000162d4c2eaa00000000cf27f5d6500000000000cb0faa800d553557c0b24a14000009aa6e48eb222000006a6ac82c8e940000027dcb635c3aa80000000368c6d5d5400000001aaa1caeaa00000000b16651d61000000004a869b5ad00000061c8e895a4a8000000014a85add34000000000005cdf5500000000000678fb08000000025b1245d5400000d37592230f2a00000000d371ad755
  | 10, 8 => 0xc22fca800001120e691d64440000000123e372eaa00000000000eab79a0000025b17e1063aa800001aaa1f34d4d54000000012d833aeaa000000001bc3597950000000035a1c4f52000001a6d3e17e349400000001662541f220000000000100b75a0000000059e9a0dc8000000d80ca0abe16800000000003223eca00000000bab1c975100000000592328e908000011e0bc9765454000000012d8dfaea200000000001b25f95000000006604f6f32800000000ce194749000000001040d72eaa000002ef5a8650d24
  | 10, 9 => 0x3e4faa000000b295e194349400000adc734bf1a420000000099d20d74100000000000d32fca8000000026ab52cd2800000d995865b0f0a00000000001071f900000000049d8f0baa00000000336c3e5d1400000000002cbbf220000000039a245c210000000000049efaa80000000285994755400000cc15623c0eaa00000000a571e275a000000e698a15a6908000015ece699434840000000000198beca000000008f084335a000000005129f67c80000000024e4785d5400000000ac455bca80000066d87cd35355
  | 10, 10 => 0xc20fca8000000034dbca5e5400000000a64122ea800000000d54ef57950000000058b820bca800000000006bc7d9400000bb72a0d41aaa000000000004e5f6500000000000b3afd0800000000001e4f5a800000001aa85dbd2a0000055d87cd3635a000000006430e6bca800000000005d87d5400000d7f67a5b0eaa00000000862ea1755000000005c48e4ba0800000003528b27a54000002fc4744f52540000000089a32ae9a000000002ca530baa800000003554ab5e1400000000bd0be36c2000004a83502d6c5a
  | 10, 11 => 0x22616af4a800000000002917d8400000000001b3beaa00000000bda67dd550000033c97e16472a800000002accb69d28000000000028bbf2a0000000096c735741000000006cc16af4a800000000d999474840057b5e8734bf1242000004b62fc1a651a000000002b12f2eaa000000003204b65e540000000000351beaa00000000d362d5e9500000000698ab47aa8000000027d975b56800000b892b0d70e8a00000000d54ea9794000000004464bcbca800000000000ea758400000000e714caea800000000d8ca09e65
  | 10, 12 => 0x4fb96d3c5000000000002487d9400000000002d9beca00000000dc75bcf65000000005b333eeb0800001aaab0289359400000d992d8bf0e8a00000000001965f65000000000008b2fc80000012d8e691d4444000000000011ebf2a0000000096c6a354a000000004fe2e0eaa800000002e91947454000005a850814b84800000000c012d979500000000000d7efb28000000025591dcd28000000011e1102eaa0000000039a08dd2100000000000690fb28000000012a926749000000d4cb00591caa00000000d549fde55
  | 10, 13 => 0x6aa972bca800000002c59df755400000000002a9bec200000000a0d2a0f94000000001cd2c0e88800000001ad1d47480000000011a8e6aea2000000000017ddf9500000000000973bc5000000001b63683d5400000000628b23a2a0000000096c3797950000000011d199c950000000000053f7e9400000001a94d43aaa0000000075465351a00000000000368fb08000012d8bf109846800000000002d5beca000000000010fb74a000bbd4a97e23b08d000000000000927d940000000142e082f2a00000000001815f65
  | 10, 14 => 0x6fefb00000000025b23d5e5400000d55560ca1aca00000000001995f55000000002e2329c95000001aa9dc19455540000000162d81374a000003605625e5c540000000059e6ee7b0800000002b24f29d6800000000000ba3ea80000000035c61dd25000000003f97f0baa800000002f71a87550000000019da35aeaa000005d28f02d16550000000022016af4a800000002cf4ab9e28000006ee7348eb242000000009f66a2d5a0000033ccd5164b42800000002021245d540000000142cbcba2a00000000454651d65
  | 10, 15 => 0x16a2ba3b26900000000016a13e74900000000148d6a1ea80000000000105df950000033cd6088c3ca800000000003afdd6800000001339a7b6a2000000001061cd795000000004c14f6f2a8000000027dcb69e6800000cd1575a696ca000001c12fc254d210000022335c2fd1ad0000012da541949528000000000006beeb400000000d98d35b650000000059269edb0800000000003fd7d4400000000001ba3ec800000000000e9b75a0000000038d500f30000000000d713d74940000000000336beca000000005a82c9e50
  | 11, 0 => 0x51283cbc2000000000002207e8400000d54a08ca384a000000002ee475d140000000058b874baa8000000019cb2d5d540000000182a3c2eaa00000000000563d5a00000000000c9afb28000000021d0b4d9680000000000246eeb400000000bc82d5e900000035535c512cb2800000000003977d5000000000bbcb856b400000000000671f60000000000003c0faa00000167a6ab742d50000009ab305aea70a00000000284139d650000000059876abc80000019da2335c4e54000005deae93816c8000005989aabbcb91
  | 11, 1 => 0x35a3a8eb0800000001609947494000000005905abcaa000000000001c379a0000025b35c35c9aa800001aaa5b194555400000001982ac1eca000000008f054f51a0000000034d329c950000000000061f7d5400000001800f23aca0000000099d13d781000000005b316af4a800000001591cd7444003605a8a653824a80000058b3502d5c5500000000676512eb2000000003344465d5400000dbcd60ca1aca0000049e8f05e551500000000660144f32800000000002db7d500000000000019aea20000000087e635755
  | 11, 2 => 0xc1afaa800001aaa5b11d4d1400000754b5056aca8000006aaaba2c8e5500000000000bb8fc8800000000004f2dd280000096c9ecbf4cb4000000000015b1f600000000055a3516ad0000000000043add6800000001aaa3c2e8a00000000000899f9500000000000513ead000d551e14117e5054000000011e20c2e8a00000000dbc67dd650000000028941fcb5000d553557799425540000000162cf4bac20000069796c475355000000004b65673ad000001200d713e545400000d551188ea6aa00000000acc651d21
  | 11, 3 => 0x4b641d9cd0000000000054f7e9000000000002c7bec20000066dabad34b65000000004b64ef9ad000000734bf0b2304400000000002cc3f42000006928f0d5934500000000000836fc8800000c1577994a5a800000001282392ea200000000d306a1d55000000005887307b20000000019c19475940000000000370bf4a000000005a8769d200000036656f96c3aa8000011456a1427050000000000018f3eca000002d4284129c2400000000668ab07b2800000001bdb583d9400000000003503eca00000000c811e1755
  | 11, 4 => 0x13bf2d000adf59a3c2ef0d540000000176cbcbaaa000004d56b067e95a0000000056a2307b08000000000056a7d8000000000002773eaa000003f66c0b51654000000006a5770bca800000002ed9ad7554000000019e4f4baca0000000076abf57900000000025e328eb2800000000000e27e8000000001690ca3aca00000000440651d650000000018d284e92800a092d8bf11d8468000000009fcbf5a3400000000a6e652d6a000001779941894b500000162e5b11d4d5400000001609d82ea800000000c007a5d65
  | 11, 5 => 0x39439aba800000000365c785d14000000012d8feeab400000000ab10ea74a000003304b623a9aa8000011e0d40b4d06800000000ef4cfeab400000000664651d25000000004785e39ad000000000001477d5400000000003293eca00000000cd10e975500000000000977bad00000000000272eda8000000014a0f7dab4000000000017c9f9500000000232328eb2800001b325b11d4d1400000001660ca3a4200000000d7f1e17450000000049e14ebaa80000180177994359400000000000dfbec2000000009827bdd55
  | 11, 6 => 0x1ae16ef2a800000002644405d0400000000001553ea800000000000f0f75a00000000000147f2d0000000000044cdd6800000d8d1e13dacaa000002ef328644d61000000004d56bb9c5000000000002a1dd2800000001748d43a2a00000000cec961795000000005b3770bc8800000000004d77e54000000000003b3f2a0000000000159df600000000044656daa5000000001391a8e46800000890d7c5965140000000096d1b9745000000004f22fd3ad000000001dc194d5680000000176c5abd22000000003a8475d21
  | 11, 7 => 0x6aa512eb2800000000004257e4400000b312d9778f2200000000328585d550000000055d35168d000000000004f2dd680000000000165bec0000001692842af81a0000033b446512aaa800000bbd65994359000000d55100592c8a000000009e2bbeb5a0000000037b52abaa8000000025b39c5d5000000000002ac5ed40000000052a67f51a00000000596328eb00000000000069b7e54000004f66b8c5384a00000000000657d5a000002241ae164b228000000034dd583d9400000000da977d6b400000000a24651d54
  | 11, 8 => 0xad6fb00000005f88e8a9a468000000000033bbeca00000000696652d6a000000005327553cd0000005f88e895a4a800000000b50ea3a400000000050c705d2100000177a983292ad000000000006137d5400000001a6d7236ca00000000dc69ede650000000069b328eb280000000260c1e5e1400000001355a867140025b2ef2fc47610a0000000066d96cba2800000000d299474540017e23a2c84c5034000006bf8d69ed65500000000000411ead00000167acd4b61e40000005de650a1525400000000500721e60
  | 11, 9 => 0x1d323ae90800000000005467e8000000001aaab11eaa000000003a80a4d61000000001c130ee90800000000003e47e5400000000ee05e6d34000000005de652d2a0000035fcb64f6b2a80000176d77994355400000000003053f2a00000000cf2b89b65000000005588627b28000000014c194d46800000000c14ca7254000005629aa47634a000003555c49583c2800000002560b2da28000000013545a6c9400000000d54a617550000013926e3294950000000026aa7dcd2800000000001bbbec2000000002841cf55a
  | 11, 10 => 0x32d5c99ad000001a6dd52ef1e54000005de9f0bf5254000000006eebd1b6100000260aef3286aa800000003344395d54000000011c853aea0000004d55a85098140000000050b9f67ca800000001dc3589e68000007546b8a12a2a00000000000eaf75a000000001cd1a8ba8800000002608ac795400000000001bcbec2000000008f11c97500000000000052dbad000000734bf0b2344400000000001f2bf2a0000000000103df910000000000093cfaa8000011e0e6918544400000500734bf38400000000096c9ef65a
  | 11, 11 => 0x33cd588743aa800001560d719434940000096cd58d7268a00000588574a64754000001779d42fc690800001aa23c0b4595400000001220b4ea14000003725de650d64000002e228623b48d000000000006a47e54000000000009b3ec2000005648f02ca64a000003664b6512aaa8000000033c8a2799400000000002883f20000003605a8765c200000000044623b9a50000000036899f759400000000f1cd72eaa00000000d5a651d6500000000000a577ad000001aaa35a82595400564754b50568ca800177a7b2fc47682a
  | 11, 12 => 0x646fd2000000d616a14270900000000000305bf4a00000000000539f510010e97797e23b08d000000002c599f7584000000000012d6f340000000088ca2754a00000355446164b42800000002233745d5000000000002d1beca0000066887cd3535500000000000901bad0000000027dad43d50004b68a25f88ec21400000000874b8b35a0000000058b3d2eb28000000000039f7d9400000000ee0cdaeaa000005648902ca68a001b32cf4d596c1c28000000013e17eb4a800000000002163ea200000000d55301755
  | 11, 13 => 0x6aa4f6f32800000003661073d940000069ed28ca525400000000d54d35b650000000000081cfca800000001a6b326d9400000001661dc2f2200000000b3c751d6100000000000444fc8800000000002747d90000000013ecbcda340000000000144df90001b32cf4b623a1aa800000000006387d9400000000001323f2a000006989aaa09a5500000000000258fb20000000016a0bb795000000001b26232f0a00000000001171f95000000004cd164bc08000000033b4395d5400000000002f0bf20000006ccb3d118795
  | 11, 14 => 0x1d4088aa880000000000356ee6800000d9967a5b0f0a000004c097a475355000000000e21aabca0000000000025e7e9400000000bbcb85ab4000000000008d9fa1001590d718a16460a800000002b028fb56800000001b327d9f2a000000008dd0e9745000000000003cefb20000000027dbe29e280000000166182b74200000000bb31e17540000000055d309695000000000004a37d540000000000335beaa000000000015e5f55000001601cd15a610800000000d713e7494000005d05f88ed234000000000013eef9a
  | 11, 15 => 0x56aac87b0800000003664c05d540000096c7348eb2220000000096cc5d7940000022317e23b88d000000002ddc785d500000000133a0f2f0200000000cdb3bcf55000000000004a0fb28000019b5a79696454000000000025d6f340000000069a4af92a0000033cc48164b42800000000000cddd68000009aad8158b4a800000000b16661d650000000032123adb20000000035f8fc5d5400000000ea8e0aea2000000002e05bdd550000000067933eeb28000000000023b7e50000000006b839aeaa000000005f4735b51
  | 12, 0 => 0x9d2fca0000000000006fdd68000000013017c6694000005735a8509c240000025b1ae27aa8a800000001af2d4795000000001448633d2800000000d30651d55000000005c4554ba2000001338bf11d6444000000009e8e6bcc0000006cc8d69ed65500000000000bf0fca80000000300194749400000000003343eca000000006febbcf61d991e17797e23a08a8000012d8bf11dc42800000da3590591d2a00000000b16105b95000000e697e164e088000015865b2b8952800000001a5e232f0a000004d55f22cb28a
  | 12, 1 => 0x27b3a8e90800000002d99947494000000007482eba42000006a69aabe1385000e35b79cd23a4908000013394111d694400000001afc812eaa0000000087c881755000000004787b0ba28000000016a2995d50000005a8ae8a1384800000000ccd2d97550000000058b69adb28000012da5435c8e2800000000b507bbcc8000000009f6590f55000000000007cdbad000000d28bf11da4a8000000000001df6b400000000000f0b75a00000000000a8efd0000000000006d87d9400000000bd0e0b6c2000004d56c0aa9a54
  | 12, 2 => 0x962fc8800000000ea13d7480000000006349f3aca000005db9502d4e95000000000009fefc880000133a3c11d4d0400000000000e6bec0000004d5504735911000000000002aafaa800000ea9b02d4595000000cf3581449aca000005648802ca64a000000000007a2faa800000000001faf5a8000000000032bbeaa00000000000777d5a0000000034d464db280000000144a5bb5a80000000156a609eaa00000000001331f91000002d9d6416474a80000000000287f4a80000096c47441a6aa000000004f6751c21
  | 12, 3 => 0x2b72f439a5b080000000144a657594000007187208eb242000000008f0c1b34a00000000000526fb20000015923c0b4996800000000000b3bea8000000000019fdf65000000006de8f0baa8000000025b1ae5d54000000014145abd2a000000002f25d9d110000025b15c23b8850006c0bbcca18d259400000000001ba3ec0000006aaab11e0755001aaab7c785de1aa800000000003637d5000000000001363ec8000000009e53be74a000002804fe5de5ca8000000033cd583d94000009aa590a1322a000006aa89eb00e55
  | 12, 4 => 0x1cd30ee90800000002cc19f758400000001592392ea20000069bac8a24d65000000002af2fd68d000000000006b07e5400000000f88bcea94000005d28f06a15150000000065e872baa8000000034db4d6d90000000000013dfcd4000003945a875951000000000000588fb0000000000000487d9400000001078b22e8a00000000cc0651d25000bbcd71940524928000000034dc105e5400000001605d8aeaa00000000d553bcf5500000000000da2fca800000000e68fd5d440000000000356bf4a0000056088c47635a
  | 12, 5 => 0x69889ebc28000000014a1cd5d40000000016ecca3a4800000000a64652d6a00000000000344faa800000000000d27d9000000000002833f2000000000ab0d36b6a001355b02d4284c0a000000b2939194649400000000002c83ec00000056facc9ece650000000000093afaa000000003550a27994000000012d9a4e69400000000d829ede650000000047863cbaa80000000144862f1a800000000001b6bea200000000b66c09ba500000000194106eb28000000033427b799400000001aa869af2a00000000001655f91
  | 12, 6 => 0x3554a86b85ca8000000021f9a8d528000000011c84c2ea200000000b5667dd250012d94117e23b08d00096c5f88e9098468000005a85084c3848000000008750be75a000001b02f65a8d32000000e0d3e17ea4a800000000734933a40002b24d59822c8685001aaab7aef504532800000001d51e2d5680000000000300beca00000000000a49f61000000002582afaad0000000025b194d52800000bb66505ab8aa0000000088cb11754000000001c1164f2880000000285cb65e14000000006b45af8b40000034d5de65296a
  | 12, 7 => 0x35efa88000000024fc785d4000000000002f5bea80000069b950474b55000000000007a4fa8800000002dd8b57a5000000001a6cbcbaaa000000009eb3bcf5500000000000c24fca8000000027d979b5680000000000090beaa00000000ac4a0ae5a000003553aa504b2a800000000006697d9400000ac12d88ec6b4000006989aa2c9685000000001d1284e90800001560d718a349400000000ea9a6e6b400000564588628d2400000000000454fd2800001aaa3c27b59540000089e734bf1a2200000000ceb1e1745
  | 12, 8 => 0x51b32968d0000000000050e7d4000000b89339b0270200000000b10759d2000000000000c34fca800000001c299f7494000000005dcb4ba2800000000000975fa5000002b147850532d000000000e693e748400000000000e73ec2000005c4ac93387810000000000039efa8800000002c955d3d84000000019e635aeaa00000000001765f540013557799431a4aa800000002cc5353e8400000000ea8e92ea2002b24d523a2ca24a0000000034f351c8d000000000006667d5400000ac51b8538eaa0000000077067f55a
  | 12, 9 => 0x16a225284e120000000015d1d93480000000013394134a20000000039a5fdd210000000027b440f328000006b8ca0b57054000000019e61d2eaa000004c15de650b5500000000000803bad0000000033b4465e14000000017f8ca3a4a00000000000389fa40000000041035cba28000000033b4b65e54000000013ee0f4f1400000000d98a55755000000004ab15b3c50000000000058c7e8400000d54ea9ac0f2a000000000007c3d5a00000000000b04fb00000000015885879500000000000073f6b400000000a245e5d50
  | 12, 10 => 0x1a82c8e8a800000bbce411d64840000000171e082f2a00000000596169e64000000000004c2fd2000000d696a2ba399000000000000796eb400000000a712da75a000000004726c0ba88000000028d1cd3d44000009506a0d29aaa00000000000e81f6400000260aef3284aa800000001a61d4748400000000dfdb036c20000000000189df95000000006de770bca800000002dd9e975900000000103d06af22000000009f6652d5a00000000000b66fd2800000000006d07e5400000000000f37ab400000000000ec775a
  | 12, 11 => 0x1b03085a8d320000000027ead4795000000000f29e4af2200000000000de1f64000000005c49573c5000000002024035d54000000012d88ee69400000000d7f0e57550000000018d16af2a800000002793689d2800000000e51382ea800000000001a6dfa5000000004784f7b2d00000162d778b53a5400000001266371eaa00000000ac8e68f640000000066a69adb2800000003661577594000000000006f3f4a0000000071abd1b61000000006aa81abca800000002df3583e800000000127d413ca8000000000015a1f61
  | 12, 12 => 0x2f2329695000000d816a1d6708000000001748ca3aaa00000000d987a5d6500000000000b68fd20000012d8d7172545400000000003073eaa000004482fc2ca64a000000003ce165b450000000034dcb65e14000000012d93dec9400000000cf29ede650000000000009cfd2800000000001f1f56800000001591e4af2200000000001375f910000000000016bf2d0000000000066c7d5400000000002ccbec000000000336629d25000000004d48e4ba0800000d814ca70595000000ac92d8594d140000000000154df64
  | 12, 13 => 0xa86fb2800000002e24ac9e28000000010fda6e6b40000000039a499d24000000002f03296b50000000000039a7d9000000001b8e3c2eaa0000056f39a460d2100000000000d0afaa800000be0e697e344400000001a6d4aaeaa00000000001a7dfa500000000478351a85000000003369537494000000011f8bcea9400000000000c79fa50000000058b328e92800000002d5b4a3d94000006b4b5cea3842000000000019d9f95000001921cd23ac908000000023c12fd46800000001200baea1400000000000a9b75a
  | 12, 14 => 0x331eb5000000002fe9e9759400000001561991eca000005b37706515550000000032c329aad000000000ca18e758400000000b505abca800000000d7f2d9745001b32b7cb623a1aa800000003529e9759400000000c24ca72d4002b7c785de65211a000002b517e23a6908000015766a8b2992800000ac8734591ca2000000000016e1fa00000000020939ae9080000000190a0d6e8400000000d75605cb4000000008f0d5334a00000000000981ba500096cbbce697e144400000000001c7bec8000000005e265396a
  | 12, 15 => 0x366fb0800b89355b02d4491000000001b45d52f2a000000009830597850000000043e329a8d000000000001687d40000000012d944eab400000000000e79f6400000000000896fca000000000001e5f46800000000e4ccfea340025b17e23a2b611a000001d2ad4284e120000000025b0835e1400000000dc8ca1ec800000000cc0d35b6500000000000d08fca800000000003d0dd68000009aa9f0bf5234000004b68dc475345000000bf11d16960d000000000004007d5400000000002f8bf2a000002ef3825f8d21
  | 13, 0 => 0x13ecd6dab4000000000016a9f65
  | _, _ => 0
private def cut5Code (i : Nat) : Nat :=
  ((cut5CodePages (i / 384) (i / 24 % 16)) >>> ((i % 24) * 69)) &&& 0x1fffffffffffffffff

private def cut5Count : Nat := 4994
private def cut5Ids (i : Nat) : List Nat :=
  let code := cut5Code i
  ((List.range 6).filter (fun j => code.testBit (j+8))) ++
    ((List.range 5).filterMap fun j =>
      let w := (code >>> (14 + 11 * j)) &&& 0x7ff
      if w == 0 then none else some (w - 1))
private def cut5Budget (i : Nat) : SkipFour := (((cut5Code i >>> 0) &&& 3), ((cut5Code i >>> 2) &&& 3), ((cut5Code i >>> 4) &&& 3), ((cut5Code i >>> 6) &&& 3))
private def cut5State (i : Nat) : List Nat := (cut5Ids i).map quadWire
private def cut5Decor (i : Nat) : List (Nat × Nat × Nat) := (cut5Ids i).map liftedWire

private theorem cut5Decor_eq (i : Nat) : cut5Decor i = (cut5State i).map (decorated testPairs) := by
  simp [cut5Decor,cut5State,List.map_map,Function.comp_def,liftedWire_eq]

private def cut5Hit (budget : SkipFour) (ws : List Nat) : Bool :=
  let hash := bankIndexKey ws budget
  let d := cut5Displacement (hash % 1667)
  let i := if d ≤ 1478 then ((hash >>> 12) + d * ((hash &&& 4095) + 1)) % cut5Count
    else d - 1479
  decide (i < cut5Count) && cut5Fingerprint i == hash >>> 25 &&
    cut5Budget i == budget && ws.isPerm (cut5State i)

private theorem cut5Hit_sound (budget : SkipFour) (ws : List Nat) (h : cut5Hit budget ws = true) :
    ∃ i < cut5Count, cut5Budget i = budget ∧ ws.Perm (cut5State i) := by
  unfold cut5Hit at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨_, h.1.1.1, h.1.2, List.isPerm_iff.mp h.2⟩

private def cut5Replay (i : Nat) : Bool :=
  fastQuadSearch countGuard dom_63 Projected1.dom_63 Projected2.dom_63 Projected3.dom_63 clipMask (goal_63 &&& clipMask) (maskP testPairs.length) 5 (cut5Budget i) (cut5Decor i)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked0 : ∀ i, 0 ≤ i → i < 96 → cut5Replay i = false :=
  checkRange 0 96 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked1 : ∀ i, 96 ≤ i → i < 192 → cut5Replay i = false :=
  checkRange 96 192 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked2 : ∀ i, 192 ≤ i → i < 288 → cut5Replay i = false :=
  checkRange 192 288 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked3 : ∀ i, 288 ≤ i → i < 384 → cut5Replay i = false :=
  checkRange 288 384 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked4 : ∀ i, 384 ≤ i → i < 480 → cut5Replay i = false :=
  checkRange 384 480 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked5 : ∀ i, 480 ≤ i → i < 576 → cut5Replay i = false :=
  checkRange 480 576 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked6 : ∀ i, 576 ≤ i → i < 672 → cut5Replay i = false :=
  checkRange 576 672 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked7 : ∀ i, 672 ≤ i → i < 768 → cut5Replay i = false :=
  checkRange 672 768 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked8 : ∀ i, 768 ≤ i → i < 864 → cut5Replay i = false :=
  checkRange 768 864 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked9 : ∀ i, 864 ≤ i → i < 960 → cut5Replay i = false :=
  checkRange 864 960 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked10 : ∀ i, 960 ≤ i → i < 1056 → cut5Replay i = false :=
  checkRange 960 1056 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked11 : ∀ i, 1056 ≤ i → i < 1152 → cut5Replay i = false :=
  checkRange 1056 1152 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked12 : ∀ i, 1152 ≤ i → i < 1248 → cut5Replay i = false :=
  checkRange 1152 1248 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked13 : ∀ i, 1248 ≤ i → i < 1344 → cut5Replay i = false :=
  checkRange 1248 1344 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked14 : ∀ i, 1344 ≤ i → i < 1440 → cut5Replay i = false :=
  checkRange 1344 1440 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked15 : ∀ i, 1440 ≤ i → i < 1536 → cut5Replay i = false :=
  checkRange 1440 1536 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked16 : ∀ i, 1536 ≤ i → i < 1632 → cut5Replay i = false :=
  checkRange 1536 1632 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked17 : ∀ i, 1632 ≤ i → i < 1728 → cut5Replay i = false :=
  checkRange 1632 1728 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked18 : ∀ i, 1728 ≤ i → i < 1824 → cut5Replay i = false :=
  checkRange 1728 1824 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked19 : ∀ i, 1824 ≤ i → i < 1920 → cut5Replay i = false :=
  checkRange 1824 1920 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked20 : ∀ i, 1920 ≤ i → i < 2016 → cut5Replay i = false :=
  checkRange 1920 2016 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked21 : ∀ i, 2016 ≤ i → i < 2112 → cut5Replay i = false :=
  checkRange 2016 2112 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked22 : ∀ i, 2112 ≤ i → i < 2208 → cut5Replay i = false :=
  checkRange 2112 2208 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked23 : ∀ i, 2208 ≤ i → i < 2304 → cut5Replay i = false :=
  checkRange 2208 2304 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked24 : ∀ i, 2304 ≤ i → i < 2400 → cut5Replay i = false :=
  checkRange 2304 2400 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked25 : ∀ i, 2400 ≤ i → i < 2496 → cut5Replay i = false :=
  checkRange 2400 2496 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked26 : ∀ i, 2496 ≤ i → i < 2592 → cut5Replay i = false :=
  checkRange 2496 2592 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked27 : ∀ i, 2592 ≤ i → i < 2688 → cut5Replay i = false :=
  checkRange 2592 2688 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked28 : ∀ i, 2688 ≤ i → i < 2784 → cut5Replay i = false :=
  checkRange 2688 2784 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked29 : ∀ i, 2784 ≤ i → i < 2880 → cut5Replay i = false :=
  checkRange 2784 2880 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked30 : ∀ i, 2880 ≤ i → i < 2976 → cut5Replay i = false :=
  checkRange 2880 2976 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked31 : ∀ i, 2976 ≤ i → i < 3072 → cut5Replay i = false :=
  checkRange 2976 3072 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked32 : ∀ i, 3072 ≤ i → i < 3168 → cut5Replay i = false :=
  checkRange 3072 3168 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked33 : ∀ i, 3168 ≤ i → i < 3264 → cut5Replay i = false :=
  checkRange 3168 3264 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked34 : ∀ i, 3264 ≤ i → i < 3360 → cut5Replay i = false :=
  checkRange 3264 3360 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked35 : ∀ i, 3360 ≤ i → i < 3456 → cut5Replay i = false :=
  checkRange 3360 3456 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked36 : ∀ i, 3456 ≤ i → i < 3552 → cut5Replay i = false :=
  checkRange 3456 3552 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked37 : ∀ i, 3552 ≤ i → i < 3648 → cut5Replay i = false :=
  checkRange 3552 3648 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked38 : ∀ i, 3648 ≤ i → i < 3744 → cut5Replay i = false :=
  checkRange 3648 3744 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked39 : ∀ i, 3744 ≤ i → i < 3840 → cut5Replay i = false :=
  checkRange 3744 3840 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked40 : ∀ i, 3840 ≤ i → i < 3936 → cut5Replay i = false :=
  checkRange 3840 3936 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked41 : ∀ i, 3936 ≤ i → i < 4032 → cut5Replay i = false :=
  checkRange 3936 4032 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked42 : ∀ i, 4032 ≤ i → i < 4128 → cut5Replay i = false :=
  checkRange 4032 4128 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked43 : ∀ i, 4128 ≤ i → i < 4224 → cut5Replay i = false :=
  checkRange 4128 4224 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked44 : ∀ i, 4224 ≤ i → i < 4320 → cut5Replay i = false :=
  checkRange 4224 4320 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked45 : ∀ i, 4320 ≤ i → i < 4416 → cut5Replay i = false :=
  checkRange 4320 4416 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked46 : ∀ i, 4416 ≤ i → i < 4512 → cut5Replay i = false :=
  checkRange 4416 4512 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked47 : ∀ i, 4512 ≤ i → i < 4608 → cut5Replay i = false :=
  checkRange 4512 4608 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked48 : ∀ i, 4608 ≤ i → i < 4704 → cut5Replay i = false :=
  checkRange 4608 4704 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked49 : ∀ i, 4704 ≤ i → i < 4800 → cut5Replay i = false :=
  checkRange 4704 4800 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked50 : ∀ i, 4800 ≤ i → i < 4896 → cut5Replay i = false :=
  checkRange 4800 4896 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked51 : ∀ i, 4896 ≤ i → i < 4992 → cut5Replay i = false :=
  checkRange 4896 4992 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut5Checked52 : ∀ i, 4992 ≤ i → i < 4994 → cut5Replay i = false :=
  checkRange 4992 4994 (by decide +kernel)

private theorem cut5CheckedAll : ∀ i < cut5Count, cut5Replay i = false := by
  intro i hi
  exact (joinRange (joinRange (joinRange (joinRange (joinRange cut5Checked0 (joinRange cut5Checked1 cut5Checked2)) (joinRange cut5Checked3 (joinRange cut5Checked4 cut5Checked5))) (joinRange (joinRange cut5Checked6 (joinRange cut5Checked7 cut5Checked8)) (joinRange (joinRange cut5Checked9 cut5Checked10) (joinRange cut5Checked11 cut5Checked12)))) (joinRange (joinRange (joinRange cut5Checked13 (joinRange cut5Checked14 cut5Checked15)) (joinRange cut5Checked16 (joinRange cut5Checked17 cut5Checked18))) (joinRange (joinRange cut5Checked19 (joinRange cut5Checked20 cut5Checked21)) (joinRange (joinRange cut5Checked22 cut5Checked23) (joinRange cut5Checked24 cut5Checked25))))) (joinRange (joinRange (joinRange (joinRange cut5Checked26 (joinRange cut5Checked27 cut5Checked28)) (joinRange cut5Checked29 (joinRange cut5Checked30 cut5Checked31))) (joinRange (joinRange cut5Checked32 (joinRange cut5Checked33 cut5Checked34)) (joinRange (joinRange cut5Checked35 cut5Checked36) (joinRange cut5Checked37 cut5Checked38)))) (joinRange (joinRange (joinRange cut5Checked39 (joinRange cut5Checked40 cut5Checked41)) (joinRange (joinRange cut5Checked42 cut5Checked43) (joinRange cut5Checked44 cut5Checked45))) (joinRange (joinRange cut5Checked46 (joinRange cut5Checked47 cut5Checked48)) (joinRange (joinRange cut5Checked49 cut5Checked50) (joinRange cut5Checked51 cut5Checked52)))))) i (Nat.zero_le _) hi

private def cut5Guard (s : Nat) (budget : SkipFour) (ws : List Nat) : Bool :=
  countGuard s budget ws && (!(s == 5) || !(cut5Hit budget ws))

private theorem cut5Guard_ok {s skips budget ws}
    (run : QuadRun dom_63 Projected1.dom_63 Projected2.dom_63 Projected3.dom_63 clipMask (goal_63 &&& clipMask) s skips ws)
    (fits : quadLE skips budget) : cut5Guard s budget ws = true := by
  have headOk := countGuard_ok run fits
  simp only [cut5Guard,headOk,Bool.true_and]
  by_cases hs : s = 5
  · subst s
    have gone : cut5Hit budget ws = false := by
      by_contra hb
      obtain ⟨i, hi, hBudget, hPerm⟩ := cut5Hit_sound budget ws (Bool.eq_true_of_not_eq_false hb)
      have checked := cut5CheckedAll i hi
      have possible := quadSearch_complete (by decide +kernel) testPairs clipPairCorrect countGuard
        (@countGuard_ok) run hPerm fits
      have same : fastQuadSearch countGuard dom_63 Projected1.dom_63 Projected2.dom_63 Projected3.dom_63 clipMask (goal_63 &&& clipMask) (maskP testPairs.length) 5 budget (cut5Decor i) = true :=
        (fastQuadSearch_eq _ _ _ _ _ _ _ _ _ _ _).trans (by rw [cut5Decor_eq]; exact possible)
      have witness : cut5Replay i = true := by unfold cut5Replay; rw [hBudget]; exact same
      exact Bool.false_ne_true (checked.symm.trans witness)
    simp [gone]
  · simp [hs]

set_option maxRecDepth 10000 in
private def cut4FingerprintPages : Nat → Nat → Nat
  | 0, 0 => 0xb554943685592665548b05213d66f652c83f3ef479fcd19aa6b71f370a71af910c92d095580e9b44604f
  | 0, 1 => 0xf3aa6342574138ad3022ff7c5af9b586b894385efac9a4aa525e0eeee3a7a80cacbf6d52403f6bbd748a
  | 0, 2 => 0x7eb42541b0321d0ea2912f0d79b1fb60853b5f0cfad3a11cdd219a7accf7aab05d56d67b37354be72aef
  | 0, 3 => 0x3ccd3fa501be72cece4475198b1bd3103b2b9c376e80dbf534de01a79975aa7c389477262f1bc2c32188
  | 0, 4 => 0xb62adf91eac6cd73459c04f8d27f5b69dade12912136d658d6dee28f777c292d5821b4257e481ceadb87
  | 0, 5 => 0x8eb3d9be562850f7f3af07f73e02a2810117dc0beaae1084e58fa9e0f38cbccb23e8ee6b93a9ebc4685c
  | 0, 6 => 0x4686380584f40974d5de4ffceff7df188852a22d9fdf6ccb424bad961f21b14f5c8070a60addb5498641
  | 0, 7 => 0x7cdb0f236a7afebd6467f0fc69b4b570fe9f93e98d5c88f7a9f7a7d0e4fe1e89a70ff4306e08cd1f260a
  | 0, 8 => 0xac182a33504754f3589d3751982679e25794ec0facd07b083ce47fab2dada7f86e7f7d73cca61dcca11a
  | 0, 9 => 0xf9694f7a626a90e697d38f73629e398c71c6394e4be78f258262ffd6a54174bcdd71da78b2d07de171bd
  | 0, 10 => 0x8ee9a569350e7d7f085b4691bab703be9b1d19e876f9f37b6cb85afbe6cb1b407c78233272001b155c97
  | 0, 11 => 0x6895504a7c267851a94a0b7b0b0a3c47176694eb1929768f9e4d2a59dd2308630db773551c1f449a4500
  | 0, 12 => 0x522c2d1a57a3296b3674ba278bfea302dfafdf9a038f1001a18c8b2bf8c23fdc154c98a12f6aa4ffe67f
  | 0, 13 => 0xf72d1c3557e26fac1d0a02159132f545da4f182d823f07bc586d119e084c6e040e35ff4e4c1470e80428
  | 0, 14 => 0x60c9af1d2daefb9073fc0dff03c0027ecc3c1b2859b3ba39f584b9dee14a5f27017fcc80512e2c893c04
  | 0, 15 => 0xccd62b0b542c69b738104257eeabf464fec5a7f9b8e4d1102edf23d1b3e79529206dd92269ed63b30801
  | 1, 0 => 0xe40931801ff97fbf6be0c9ba119bc7327d8fa63bd06e1a85f8ba3fee86469f05f7c80aeafb5c75c169dc
  | 1, 1 => 0x51b89c79945294c9ed159661e561084423196e2064fdb51d61a3348df9ac4b3ca43fb5d8af2d553b4bc5
  | 1, 2 => 0x9c7a9b33fb1a548195849bb9e99cdc78bbcc51ee947dac9e95278af30bbb988d8be08c736c28fd34bbe1
  | 1, 3 => 0x479253c0f3669f1e0168281d46f2ce692fbc41795d96556d6524a643950f29ab5f5f40a629c33ad01ba3
  | 1, 4 => 0x2c70994d341c5166d6844d218d593ba776d79a1d6519a1dc68adc5147c975a1317808fee8201ead51d9a
  | 1, 5 => 0xf9d06b5737c6effd6949c699e21b
  | _, _ => 0
private def cut4Fingerprint (i : Nat) : Nat :=
  ((cut4FingerprintPages (i / 768) (i / 48 % 16)) >>> ((i % 48) * 7)) &&& 0x7f

set_option maxRecDepth 10000 in
private def cut4DisplacementPages : Nat → Nat → Nat
  | 0, 0 => 0x2405c0400102c14c048010063280081100a0dc0380b0280041b80b0540800000c0000280000100200c06801
  | 0, 1 => 0xad4004028001740001180101e005b285e002018df9da6f53a800002008bf0032a300600c01d4f0020405680a
  | 0, 2 => 0x202b90020070020080900402801000a8404e0d406002022030000010025bc0186e55803da60cb00615800818
  | 0, 3 => 0x140041d9e410cbb81b0000060040480b064986dd8001ac0700101f04f178070080200102400800200000001
  | 0, 4 => 0x1400414864004425ff1be0113780080e02a00d950010012480780709ce68ed80302a0e00480e0020503400b
  | 0, 5 => 0x29040a01204e1c80d81802a01c038000047f00180300006019024000b780f00698e02298815a22a0802001
  | 0, 6 => 0x40f23c7b40d00080101a00c0300102c01000b750020140301aa4f6941600302a0064c8048d405004001
  | 0, 7 => 0x740201200a004008070363ac018000000029d004002e942300600c05c1b812208004138098e2f1009041
  | 0, 8 => 0x8008000031740298149c1a80440859109e000005330080ec4600100200402809016010130090540900f802
  | 0, 9 => 0x1c1b400801022e08030133fc0040c03b0d41a00600207e0065d81e02f47843b5f0020040181f01202c3a001
  | 0, 10 => 0x602802d5d01804c0d00600200400b2b01e0101e814006a04000190d6104000030260040080f00a001eb044
  | 0, 11 => 0x80080e55402e150b40ea168020060864b4038030dd34c020050180000180101c0059490602a00802813
  | _, _ => 0
private def cut4Displacement (i : Nat) : Nat :=
  ((cut4DisplacementPages (i / 512) (i / 32 % 16)) >>> ((i % 32) * 11)) &&& 0x7ff

set_option maxRecDepth 10000 in
private def cut4CodePages : Nat → Nat → Nat
  | 0, 0 => 0x2c5b057e940000096c0a778a00167977829aea800000cf2165f65000000cf98af4a800000350687d1a000002e23cede28000000014abf9a000000005d0fe6800000440165f6500000000062fea8000002f25a7d1a000002e09ae7d9400000d54c15fa500000281cd5de28000005de1e2faa000002e0b02eea80000032816bd2a000000000aefea800000164033e9a000002b7b05eda80000000149bf5a000002f3d2abe680000000007ffaa
  | 0, 1 => 0x532fea8006aa41a261ba500000000013fea80056435c311e65000002e0b58bea80017e23a256d2a00000000142fda800000d36461f6500000000305fea800000b3d4aaf9a000002e2564be68000008a311b78a00000000304fda80000033e5fbd2a000000002effda8000001d201dd6500000000098fea8005641882b6eaa9aabbcbf11da46800000000457f6a00000000360fea8000005e66b9f650000025b2efde2800000440865fa5
  | 0, 2 => 0xb2fe6800000ac92db78a000000002c0fda8004b644a01d6950005f88e895e4a800000000303f6a0000023c11ddd2800000ba0881f950000000019ff4a8000000001e7faa00000000088fea977a252fc47692a0000026ab60ee680000000179ff9ab88bbcbf11da46b552ef2fc474d25000002609607d540000096c25779ad55354bf11d645400000b526b9f65000000a107bf4a8000009d8837b9a0000017991deda80000000018ff6a
  | 0, 3 => 0x10c8adbea8000002fc2b6f6a000d80d70dd799400000b3d2db78a000000a1044d468000009aaf0378a0000011020c7e94000000000a3f9a0000017391ded6800000000573f5ad545f88e8ad349400000d5547df5500000000098fe6800000000be7f9a0000025b17e9d2800000000d83f9a000002608587d54000006c0881fa5000000000e3fea800000d54509d25d548943d8444a5400000abb562f6a00000336dae7d9400564164042e9a
  | 0, 4 => 0x2b7d58bda80000016a2cbe9a00000000095fea800000d360f5f650000034d83f7d94000006b06b9f65000002e23d3dd28000004402b5fa5000ea8748075554000000011e3f5a000000ca014f4a800000ac8313eaa0000035535c7e9400000000653d6a0000000034ffda800000b886b9f550000036603d7d94002ef32847692a0006b8c501a74940000041a263baa000000c391df4a87487b05201c9650000000056ffda80000096c5fb74a
  | 0, 5 => 0x2e83cade280056415a082eaa000003551157d9400000b965faf5a000000ca07be4a8003aa0f601d395000001100987e9400000000d37b6a1d21ec22007455400000188083eaa00167982994e5a80000035c11175500000250478dd2800000000453f6a000002f84c17e54000009aa6b9f55000002cf2ffee680000000160ff6a000003555f07e5400000b77679fa0001aa8568207a940056415a0a6eaa000002609187d540000000155bf6a
  | 0, 6 => 0x2f8fe68002ef2fc08ad2a00000000078fea8bf11d15a26292a001754bf11db468000006b8257baa000000d70dd7d9400000d5537df95001aaae23df5e16e25649aa47634ad548943d8292a94000006c0d37b6a00000000027fe68001ae130185e65000002f81ae7d5400000d37741f95000003665e77e5400000ba0653d5a001592a49ae3d940000000162dfa5000002e23d6de2800000b3cd62faa000002e2194f46800000ac94f6f6a
  | 0, 7 => 0x1069ae7d94000000013eef9a000000004dffe6800000504653d2a0000017397ebd68000008f11af74a000000bf095bda8001ae15a081e65001aaa28c1e5e14000005de097baa0000025b03ddd68000000000a7faad54894220291a540000096cd8378a000000d70787d9400000580653d2a00000000209fda8000001d21ef96a0006508e898e4a80000008801d79500000177863bda8000003505fbd1a0012d8bf0071d56e25649aa6b8745
  | 0, 8 => 0x58813faa80000033e477d2a00000000535fea800000000e87f6a0000027dc4dbe6800000cf3741f950000022043add28000000017c3f9a00000000318fea800000000313faa000002e243edd2800000d542b5fa5d545f88e8986494000004400fdf65000002cf304eda8006aa6c0375ea5000864d70ad3d940000096c04378a00000000483fd68000000005e7d1a0000000044ffe68006aab892d97850000000004afea8000006b8653d6a
  | 0, 9 => 0x35503d7d94002ef328476d2a000001a7b4deda800000000083faa0000028b41ede280056475431369a000002e0ad47d91129ae0f60a4a6544a6b83d844495400000d99705fa5000001b00ddfaa8000000012dbf9a000000a1029b4a800000b96866f9a001aa88e86474940000089a462f5a000002b2532bea80000015a083eaa000000d70957d94004b60f601d39500000000000fea800000130187eaa0000027611ded6800000350477d1a
  | 0, 10 => 0x2b20bcfaa8000008f10eb74a000002a49ae7d97550e90f61111550000029a863bda80000000005ff6a0000017797ebda800000d54311fa5001710bf022b46800000000bfff9a000000ca0adf4a800000b3c653d2a0000033caf37e94000000014b3f9a00000000119fda800000d54085f650000000000cfe6800000b82735f61000002cf34deda800000d54d69fa5000003555a97e9400000000867faa0000025b2f3de6800000d98bbdfa5
  | 0, 11 => 0x1c1b4deda80000000116bf9a0000025b0299e280000000116ff9a000003553247e9400000950166f5a000001ae2efeea800000d54b9df95000003552ef7e9400000a3ed83b5ab89354bf11d942800000000eab79a0000026f9ae7d5400000b832db79a000003555647e940000096d11b78a00000000361fe6800000b834cafaa0000025b11ddd280000035c081f6500000000057fd6800000000053f6a000001129ae7997552ef2fc475925
  | 0, 12 => 0x2e8478dd28000000000f7f6a0000033c8957e975559e5de0a4ba5000000000adfea8000002c02b6f5a000002cf558bda80000000009bfaa0000027dca8be6800000000307faa0000035501e7d95128e905201cc65000000002effe680000000045bf5a000002c58597d966a97e23a2b691a00162cca17e7494000002d2167d1a00000000097fe6b552251d20a4c65001aa88e8956d9400000bce735f510013565b11dcd2800000000047faa
  | 0, 13 => 0x2e82d47d500000096c16775ad54894748445154002ef32801cd650000005903ff968004d57d847734a0000025b2efde680000000026bfaa000000ca059f4a80000000098ffaa000000ca118f4a800000ac8881fa50000026ac10de28000007be2cb78a0000034db587e9400000d99459f9500167a9a994b5a8000008810fb74a00000241c6bdd2800000314063d2a000002f8194f5680000000050bd6a0000025b358de6800000b17581fa5
  | 0, 14 => 0x26f91ded6800000ac89efe6a00147cbf11de46800000d54175f65000002f3ad47d50000002f2573d1a00000241994f468000006b8263baa0000000021efe6800000b892f378a0000023c194f4683d84405201c395000002b0095bea8004b623a01d355000001b027bf9a80000096c1ef38a00000112942f0a8000000000fbf5a000000a1007749400000000c0ffaab89355b01ae4d1400000001593f6a000000004a8fe6800000440489f65
  | 0, 15 => 0x347fda800000001747f9a0000026a994e46800000d54159f650000014127bf9a80000089f11b78a000002e74d5dd2800000001103f5a44a3a43d844c1680017e23a25692a0000000001dfda800000d54895ea500000000302fea800000cf2261fa50000030059e7e94004b605201c795001355f6360ce280000035c1edf65001712b23df9e297797e23a01c925000002e0dbb7e8000000000b9ff9a0012d874807555400000000b51f64
  | 1, 0 => 0xbbcd70783d94000000008dffaa44a110148071a5400000a2d2db78a0000025b05ddd2800000d54865fa500000000225faa800000d362c5fa50000025b0075e1400000000377faa001aa9778256e940000032811351a000002b20c0f9a8006aa328475d25001712b24b69e28000003280ffd2a0000006e861faa80000060a087b6a0000000002bfe6800000001543faa00000000358fea80000000111b78a000002c1c78dd6800000d5573df95
  | 1, 1 => 0x362fea8000008a26b9f5500000144895f5a80000075425779a0000035520c7e9400000ac8d62faa1d2110148071554000006c0c0bbaa00000000360fda800000d54d89fa5000001779ae7d9400000d55581fa5000003550b17e94001940f601d965d54bbcbf11d24940000035c0a4f65000002b00adbea800000648477b6a000002b2549bea800000d54081fa5000002cf303eea8000004400a5fa5d556797791d2d94000004401edfa5
  | 1, 2 => 0xd70977d57550e90f60a49650000025b03fdd6800000ac0653d6a00000336dc17d94000002442b6f6a0000033683d7d94000002fc087d2a0000008a898edab555c49aad81385000000ca007749400000648837baa000000006797e9400000d54651d25000002e5a207e54000009ab11b78aac8bbcbf11da4a800000d55169f9500000000049feaacf2ef2fc47692a000000005c1fda80000023a2a7b5a000003552f37e9400000d553e1f55
  | 1, 3 => 0x1aa8bf0953d940000000002bf5a0000010c9ae7d94000007540ff75a00000336dce7d540000044a11369a000000d4169f468000009070fb74a00000228994f468004d57d86b9745000002e81cd7d44000000011af74a000003555cb7e5400000001577f6a000003551607d54000002fc4fbd2a0000011001a7e9400000000bcffaa00000000029bea8005c43285fad1a0017125b11dcd28006aa2fc089d25000002cf534bda8000001d20a6d6a
  | 1, 4 => 0xbbcca007659400000001593f9a000002c58957e94000000010eb74a44a3a422029916800000d37705fa50000000001efda80000000172ff9a00000000217fe6800000b9e6b9f550000029a9ae7d9400000d55755f550000000000bfe6800000000c93faa000650bf0adb4a800000000257f9a0000000020cfea800000d5516df95000002e5cd5de28000005de477b6a000000bf0a9bd6800000cdb79df5500000336d167d540000035c2a5f55
  | 1, 5 => 0x59efda9b02ef2fc47692a00000228c3add28000000009eff6a00000192115eda800000b82ee379a000000004ecfe68000000002eff9a44a1ec220298a68000000014e7f6a000001100957e940000075416775a000000cf942f4a800000b52881fa500000000282fda8000001d211355a000000ca098f4aae259e9aabbe38a0000025b0abde280000096c1ef78a000002e2560be680000035c07df650000000009bfea800000d54161f55
  | 1, 6 => 0xca029b4a80000035c181f65000000006cc7e9400000d54d81fa5b3d3565b2ef8e2800000d99411f95000001b00bcfaa80000000036bfaa000001b11ae7d9400000000157f6a0000026ac6bdd2800000d54835fa5000000e68957d84000006b46b9f65000003554517e5400000000233f6a0000008e895eda8000005de652d2a0000034d8ad7e940000000176bf5a0000029a97ebda800000156167e5a000003550637d94000005de653d2a
  | 1, 7 => 0xbf097bd6800000b88866f9a000000d70ad7d94005c496c5fa74a000002e0cc17e5400000d55705fa5001aaacf3056e940000035c311f6500000228bcade2800000b3c7a7d6a00000000252fda8000002841ef92a0000025b1a1dd2800000000447f6a00000000516fe68000006486b9f65000002eac78dd28000000f611339a000003554a27d5400000bcef0378a00000000059fda800000001305f95d55712b24d51e140000000004bf6a
  | 1, 8 => 0x59efe68000000001effaa000000e6918748400000bce881f95001b32e24b65e14000004186b9f65000002e217ebd68006aaac8311ea5000000cf85df4a80056416401ce95000000148073e940000035c095f65000002a4a207e94000009f62b6f9a00000000383fda800000b3cbbefaa000002851ae7d540014208801d5551d21ec22029856800000001123f9a000002e24f8dd28000006c0653d2a000ea8d701a5d540045183c6b9745
  | 1, 9 => 0x336dd07d54000000002f3faa00000112994f0a80022528401dc65000000d70b17d94000000016a7faa000000005ecfd6800000000f2b78a000000000dbfea80019405201cd650000026a8aade2800000b822f3eaa00167977825aea800000000d6bfaa000000d70617d94000000014d3f6a0000033c83d7d9577a252fc47682a000003550977e5400000000bbffaa001aa89305d749400000a2c881f95001aa9d501a5e5400000001507faa
  | 1, 10 => 0x17126a9609d28000005a8255f64000002e23cade28000002f2477d1a00000177994e4a8000009d86b9f55000003550957e9400000000483f6a5de5f88e87ba4a800000b3d62dfa50000000007afe680000035c0a5f650000000025bfea80000044a01dea500000182825eea8000000002a7f9a001aa8590107a540000035c261f65000000002e9fe68003aa05201c795000002608957e5400000a6a1e2faa5de5f88e829a4a800000cf379df95
  | 1, 11 => 0x98fda8006aaac9524fa50011e0ca11dd468005c432801cd550011e03d8074d5400000a92866faa0000022d1ae7d5400000000bc7faa00000000410de2800000d37459f95000002cf302eea80059e5de06abaa000002b2558bdab550e90880a455500000000122fda800000bced3fb5a001aa90c8ad3e9400000ba162df950000000020ffea800000ac0bbefaa000002cf532bea80014205201cd65000000005c5fe6800000b88f0378a
  | 1, 12 => 0x5083d807659400000adf4e6f6a00000000519fe680000035c1edb65000003369427494000000002b7f6a000002e29ae7d54000000006a3d1a0000026a915ed697797e23a2b692a001592a4baa9e680000000015bf6a0000035550a7e575559e9aabbcb9544a3a422007515400000b3cc17baa0000035513c7d9400000d36255fa5b3cbbcca11da4a8000009822a5f95001711ef9ae5d140000060a653b6a000003555497e94000000000dbf9a
  | 1, 13 => 0xd541ec220290e5400000000c53faa00000228c3edd28000009aa837b9a0000005a8abfa6800000ac8f2b78a000002f3c40dd280058b328055d6535c1ec220290d5400000d553b1f950000025b0adde2800000000897faa000000005c1fea800000d54261fa5000bbcca11de4a800000a092db78a000bbcca015b5a8000009aa477b5a0000036603f7d9400000b160fdf6500000336cf87d54000000013eff9a0000035501f7e9400000d5560df65
  | 1, 14 => 0x2e84b6de2800000b8a5faf5a0011e11280759540000023a263b6a0000035511a7d5400000001593faa0006b8ca01574940000075446775a00000000077fe6800000bab35774ab89354bf11dc428004d596cd8338a000000ca07bf4a800000b16461f65000002f858b7e551287b08801d29500000000565fea800000d556b9f6500000000558fda800000ac9506faa000001101187d9400000b3c653d6a000003551177d540059ea6a6b8f65
  | 1, 15 => 0xabfe6800000000463f6a0000023c03ddd6b555c42fc474d15000001922207e9400000d54169f65000002e0a207e9400000b3d4d6faa000003555c57e54000000003ebf6a000002a498abda800000001562f6a000002e24dfde2800000b3c6b9f650000035535a7a9400000cf2461f65000003550445e540000000173ff9a00000000019fea800000440455f65000003550e97594004d56c0377a9a000000000b5fa680000000142bf9a
  | 2, 0 => 0x43edd28006aa9ab2d97850004744c061e9a8000008f065351a000003550607e94000009d8d83b9ab885f88e898a46800000000687f5a000000ca109f4a8000006c06b9f65000002e80bbfa6800000a9248af6a001aa8ca01575940059e5de042b9a0013548e864e46800000b88652d1a0000025b1ae5d14000009f6bbef9a000002b01ae7d9400000cda255f658a2bbcbf11da4680000096c0bb78a000003555047e57555c49aa5f8745
  | 2, 1 => 0x23c142d4680059ea2cbbeb9a0000000030cfda80059eb16c15ba50000028b478dd2800000d54185fa5000bbc8e864e4a800000d541e1fa50000026ac3add28000000011e375ad55590568293a94000002f2177d1a000002c5b5c7e9400000bcebffb9a0000000031bfea800000a2c653d5a0000025b11dcd28002ef35c095b65000003663587e940000044a6b9f65b3cd81779ae2d9400000982165f5500000000549fea80000000016bf6a
  | 2, 2 => 0x61fea8000009aad73b9a0000008e863f4a800000bcf576f5a001aaa6abec5e1400000cf3459f95001aaacf5353e9400000d54e85f65000002b23aade6800000000caffaa0000000002dfe6800000a2cb51f54000002b20adbea800000d5416df55000003550a97e540000075446375a0000025b225da2800000d54569f55000003550257e940000000003ff9a000000ca095f5a800000000087f6a0000029a994b5a800000000183faa
  | 2, 3 => 0xb89355b017e8d291287b05201caa5000002b20c1faa800000d55679fa50017126a91acd2800000a6a653d6a001711ef97e9d2ab21ae15a0a4e650000000021dfea80000000017ff6a000003551227d9400000b831e375a0000000018afda800000bab592f5a001aa84c0617a940000023a25fb5a000002762207e5400000d55595fa5000003660957e940047805201c75500000000533fea80019408801d55500000260cb65e140059e60a6b9b65
  | 2, 4 => 0x1aa9b03246e9400000a086b9f55000002e59ae7d54004d59832d9785000002b29ae7d9400000754d6b79a0000005a8adfa6800000001137f9a0000028b5127e400059e6b8bbebaa0004744c064e4a8006aa3285f9d25000002e852cbe6800000cf22c5fa50000029a994bda800000a2d20f74ab89354bf11d8428000009820fdf550000000020dfea800000cf373df9500000000247fda80000096c2cb78a0000000003ffda800000001a6dfa5
  | 2, 5 => 0x2e5d64be68004d596c6b974500000000560fea8000000002d7f9a000002f3cb6de280000089111b78a0000022d9ae7d57552251d21ed865000003552257e975559e6c0bbcba5000003555ce7d5400000ac82efe9a000000d080ef46800000d99741f95000002b03aade6800000bcf1e374a0000011020d7e94000009aa653d1a000002c5d357e940000044a3a7c6a000002c5d167e540000000167bfaa000003554b65e1400000ac86b9f65
  | 2, 6 => 0x3555357e9400000d98165f650000025b225de28003606486b9b650000034dd0a7e54000000002b7f9ab3cbbcd70292d94005c496c6b9745000001829ae7d940034f23a01d92500000000025fea8004d532801d95500000000099fea800000b302c5fa0000001b0324eea9129ae0880a465500000000504fe6800000a2c735f510000018291deda80000083d04378a000bbc8e878ada8000000004f3f6a000002e2122bd6ae25649aad8238a
  | 2, 7 => 0x34dde77e5400000000735f61000002670ab7e40000005de087b6a0000000007beea80017e15a08ad2a000000ca029f4a800000000653f6a000003554a07d5400000b8911b78a0000000000dfd6800000ac8653d2a001712b20c4ba6800000b82653d6a0000000026afea9128e90f60a686a001b326acb65e140000096c3a754a001354ca11de4680000060a65396a000002b252cbe680058b328475d2500000000010fe68000000012db79a
  | 2, 8 => 0xbbcbf025ada8000005ce6b9f55000002e0d8b7e94000006b05faf6a00000112994f4a80000060a653d6ad557126a91d4d14000000000d7f9a000894ca007719400000000d67faa000003550dd7e940000033e653d2a000000220299e68004d596c5fa74a0000000035cfea8000000017a7f9a000002a4baade6800000b8b35778a0000003d8076e940059e60abbebaa00000179819eea80000096c5a774a0000016027bf9a8000000016bbf6a
  | 2, 9 => 0x27bf9a800000b16169f650000000066d7d940047823a25735a0000017c00fee68006aa5de1e0fa5000ea9128075a5400000d54465f650005f856820b9a80059eb174d4fa5000002a497ebda8000002b4477d1a000002cf533bea800000b891af74a000001ae1ae7d94002ef3285fad2ab3d355779ae2d540000000114bf9a000003553587e940020d35c261b655de5f88e898a4a80000096c26378a5de5f88e844846800000cf3705fa5
  | 2, 10 => 0x17795abd68000003283bfd2a0000023c095dd68000000014f7f6a000000000b1fea80000075431379a44a3a43d807619400000b82eab79a0000005a898fa6800000000d37f6a00000000015fea8002ef3285fa92a0000000001afea8000000005a7f5a000003662f37e9400000000373faa
  | _, _ => 0
private def cut4Code (i : Nat) : Nat :=
  ((cut4CodePages (i / 384) (i / 24 % 16)) >>> ((i % 24) * 58)) &&& 0x3ffffffffffffff

private def cut4Count : Nat := 1024
private def cut4Ids (i : Nat) : List Nat :=
  let code := cut4Code i
  ((List.range 6).filter (fun j => code.testBit (j+8))) ++
    ((List.range 4).filterMap fun j =>
      let w := (code >>> (14 + 11 * j)) &&& 0x7ff
      if w == 0 then none else some (w - 1))
private def cut4Budget (i : Nat) : SkipFour := (((cut4Code i >>> 0) &&& 3), ((cut4Code i >>> 2) &&& 3), ((cut4Code i >>> 4) &&& 3), ((cut4Code i >>> 6) &&& 3))
private def cut4State (i : Nat) : List Nat := (cut4Ids i).map quadWire
private def cut4Decor (i : Nat) : List (Nat × Nat × Nat) := (cut4Ids i).map liftedWire

private theorem cut4Decor_eq (i : Nat) : cut4Decor i = (cut4State i).map (decorated testPairs) := by
  simp [cut4Decor,cut4State,List.map_map,Function.comp_def,liftedWire_eq]

private def cut4Hit (budget : SkipFour) (ws : List Nat) : Bool :=
  let hash := bankIndexKey ws budget
  let d := cut4Displacement (hash % 383)
  let i := if d ≤ 446 then ((hash >>> 12) + d * ((hash &&& 4095) + 1)) % cut4Count
    else d - 447
  decide (i < cut4Count) && cut4Fingerprint i == hash >>> 25 &&
    cut4Budget i == budget && ws.isPerm (cut4State i)

private theorem cut4Hit_sound (budget : SkipFour) (ws : List Nat) (h : cut4Hit budget ws = true) :
    ∃ i < cut4Count, cut4Budget i = budget ∧ ws.Perm (cut4State i) := by
  unfold cut4Hit at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨_, h.1.1.1, h.1.2, List.isPerm_iff.mp h.2⟩

private def cut4Replay (i : Nat) : Bool :=
  fastQuadSearch cut5Guard dom_63 Projected1.dom_63 Projected2.dom_63 Projected3.dom_63 clipMask (goal_63 &&& clipMask) (maskP testPairs.length) 6 (cut4Budget i) (cut4Decor i)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut4Checked0 : ∀ i, 0 ≤ i → i < 64 → cut4Replay i = false :=
  checkRange 0 64 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut4Checked1 : ∀ i, 64 ≤ i → i < 128 → cut4Replay i = false :=
  checkRange 64 128 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut4Checked2 : ∀ i, 128 ≤ i → i < 192 → cut4Replay i = false :=
  checkRange 128 192 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut4Checked3 : ∀ i, 192 ≤ i → i < 256 → cut4Replay i = false :=
  checkRange 192 256 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut4Checked4 : ∀ i, 256 ≤ i → i < 320 → cut4Replay i = false :=
  checkRange 256 320 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut4Checked5 : ∀ i, 320 ≤ i → i < 384 → cut4Replay i = false :=
  checkRange 320 384 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut4Checked6 : ∀ i, 384 ≤ i → i < 448 → cut4Replay i = false :=
  checkRange 384 448 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut4Checked7 : ∀ i, 448 ≤ i → i < 512 → cut4Replay i = false :=
  checkRange 448 512 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut4Checked8 : ∀ i, 512 ≤ i → i < 576 → cut4Replay i = false :=
  checkRange 512 576 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut4Checked9 : ∀ i, 576 ≤ i → i < 640 → cut4Replay i = false :=
  checkRange 576 640 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut4Checked10 : ∀ i, 640 ≤ i → i < 704 → cut4Replay i = false :=
  checkRange 640 704 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut4Checked11 : ∀ i, 704 ≤ i → i < 768 → cut4Replay i = false :=
  checkRange 704 768 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut4Checked12 : ∀ i, 768 ≤ i → i < 832 → cut4Replay i = false :=
  checkRange 768 832 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut4Checked13 : ∀ i, 832 ≤ i → i < 896 → cut4Replay i = false :=
  checkRange 832 896 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut4Checked14 : ∀ i, 896 ≤ i → i < 960 → cut4Replay i = false :=
  checkRange 896 960 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut4Checked15 : ∀ i, 960 ≤ i → i < 1024 → cut4Replay i = false :=
  checkRange 960 1024 (by decide +kernel)

private theorem cut4CheckedAll : ∀ i < cut4Count, cut4Replay i = false := by
  intro i hi
  exact (joinRange (joinRange (joinRange (joinRange cut4Checked0 cut4Checked1) (joinRange cut4Checked2 cut4Checked3)) (joinRange (joinRange cut4Checked4 cut4Checked5) (joinRange cut4Checked6 cut4Checked7))) (joinRange (joinRange (joinRange cut4Checked8 cut4Checked9) (joinRange cut4Checked10 cut4Checked11)) (joinRange (joinRange cut4Checked12 cut4Checked13) (joinRange cut4Checked14 cut4Checked15)))) i (Nat.zero_le _) hi

private def cut4Guard (s : Nat) (budget : SkipFour) (ws : List Nat) : Bool :=
  cut5Guard s budget ws && (!(s == 6) || !(cut4Hit budget ws))

private theorem cut4Guard_ok {s skips budget ws}
    (run : QuadRun dom_63 Projected1.dom_63 Projected2.dom_63 Projected3.dom_63 clipMask (goal_63 &&& clipMask) s skips ws)
    (fits : quadLE skips budget) : cut4Guard s budget ws = true := by
  have headOk := cut5Guard_ok run fits
  simp only [cut4Guard,headOk,Bool.true_and]
  by_cases hs : s = 6
  · subst s
    have gone : cut4Hit budget ws = false := by
      by_contra hb
      obtain ⟨i, hi, hBudget, hPerm⟩ := cut4Hit_sound budget ws (Bool.eq_true_of_not_eq_false hb)
      have checked := cut4CheckedAll i hi
      have possible := quadSearch_complete (by decide +kernel) testPairs clipPairCorrect cut5Guard
        (@cut5Guard_ok) run hPerm fits
      have same : fastQuadSearch cut5Guard dom_63 Projected1.dom_63 Projected2.dom_63 Projected3.dom_63 clipMask (goal_63 &&& clipMask) (maskP testPairs.length) 6 budget (cut4Decor i) = true :=
        (fastQuadSearch_eq _ _ _ _ _ _ _ _ _ _ _).trans (by rw [cut4Decor_eq]; exact possible)
      have witness : cut4Replay i = true := by unfold cut4Replay; rw [hBudget]; exact same
      exact Bool.false_ne_true (checked.symm.trans witness)
    simp [gone]
  · simp [hs]

set_option maxRecDepth 10000 in
private def cut3FingerprintPages : Nat → Nat → Nat
  | 0, 0 => 0xffc6f128aec8fa8adc9178cdcc14f851265ba092d1d6beadee3de87cf745227fd9c8e9941a2d9a7704fa
  | 0, 1 => 0xac8364eb361aebb94ffbe0ab0dcb65664d6d0034029215b4d4e70c4f962bb47d0cf82da8790e47d767fb
  | 0, 2 => 0x8c46262c1fc16f78838c5c290d113d775b067e2e2b47a2274ade54cfcd1e99af5f864efa9b85a53aa25f
  | 0, 3 => 0xe6f2fbd0ad3142a2e3109cb6e733661fefa0f82eef51567aa9d77cce3bacd8971f124aa6819feafc579a
  | 0, 4 => 0x3215d8fa1945921558342b7846d7cb882921b8c909352b728ba228d9093ddb097dc585065dd3e5025322
  | 0, 5 => 0x6c9c36c2a4292b87d8d0fcec3ac542f37dcbe8bc004236173778f4918a8ca7367243abfb495fc2b7e129
  | 0, 6 => 0x203f6c7dcba6840243a587a578b62f2cea529047bc0396e9e1c3ee901b2bf082e705c7413af96e13b901
  | 0, 7 => 0x7c69ee3dd86406545fbf23946c075c9e19b8a1c820519fd181f174e494527ebd0f0c5775c630f21db12
  | 0, 8 => 0xba5c7523f607a9bf30ae13ba2990be04670cac2107b4cd78f33bac6db437af8ef14531f4fd99d4185c3
  | 0, 9 => 0x363c1327e549810b140d0362c3738afd0bde5c43811462d92492281905fc77476f7baf1ff222d828367d
  | 0, 10 => 0xd7e8f17f8a0142ab8cc9c7771f133e09da73426c5696675bf9e6761ace535ed56274a1d8bb78a0bd6814
  | 0, 11 => 0x61ac980be3107130d5c300a75527141367328fb0419950e69bc2e748bf6d408ff2f9c15365520508a919
  | 0, 12 => 0xba918a84b2ee9f1cda4f5f43dd80ee717ce5887dcef4b849a9b291700bd1172e9a6f592e5ab973dd6bdf
  | 0, 13 => 0xf86bac9726b70ab693baba4bd54952dbaccdeba776c5ff37d682723a0a9fd63005af981dfc3b3af150de
  | 0, 14 => 0xd49dc0f224015e48dede8cc31f402cc5ce2dc7f6879360b4b1809fb20e03f697bb6b4fff0b4854b4b344
  | 0, 15 => 0x6395e854c63517666b58f713c77a8dfb19038d6e32f8f0ccfeadda46f4f861f2ff81f1445f4a964b4f77
  | 1, 0 => 0xb4d74b56df0c6007e420547fd4add44bc020248aefac43cd0bc2ca04d302ba0724c158a8264f99920887
  | 1, 1 => 0x27914c8072878c270ba9b04486d3fcef6b21163c5bc74766402e5878e71b05dde15014919617c9d873
  | 1, 2 => 0x58abece7e7ae545b3aa7dbcb338fdcd945b04a1f06a5e7fef7f9cf3852baf4cfda42dc85081fbeb9491d
  | 1, 3 => 0x90f3e59572b15758d73d63733dc97dae50c1d81c2167d7d37e375eafd064b5750af81e12af2db2c841ab
  | 1, 4 => 0xf051708da662fbd1420e890c25ab6be6b644f866d8a38aea2229783680daa707b5f5b687323b633642b8
  | 1, 5 => 0x14d19e8bb643a9371c0c3eb1c5e8a5014d69a4ba72d4901a23cf7c17c882e85ededaadb29d52304281bc
  | 1, 6 => 0x9fe264e7b6a568518a494664869baf1a0c1a03180b8b86e9ea9a29413e4e5776a394bfea7731bff0d387
  | 1, 7 => 0x3ec142409b4ef377ada9a94b16b9787bcee74fa3a3100235db7ff1bde1825e21caad0bd9188442719a00
  | 1, 8 => 0xd3d403d523d72330da346ede7f56582683edcbb5a11d5df4e66573ba0a2c83d82f2a4a1b5bc7373f31b5
  | 1, 9 => 0xe406f56845b75321bb039b25bd22c7a5dafd8a8d359fd5e070b276026a723a73a835076301b5dfec70d5
  | 1, 10 => 0xb9175ae53c0a121a948d289f832bbd9d1bb37854d43ffdbc6ff34c3b0da14c20638a3889b58dd221fffc
  | 1, 11 => 0xdbcc9f9470c13de288ea0108fb04d892590df4b8ed5e561960a97371ac02c9d1a89cfe91d875473819fc
  | 1, 12 => 0xf7a0419ecbce1b02071049b5ce5de32b4edb0834801bae2cf019e3139f2413a1aa21edc3ea80a2fc35c9
  | 1, 13 => 0xb3dd029fb89b8ce064cad632644087530b4c6a6b21a351387bbd177e0464c79bfe84522e34da001d6257
  | 1, 14 => 0xb0935b5b321f53adc814faf1f540695f9b14509b1614edc7de0d8fc056df83330e0f144cc7741c30d1f
  | 1, 15 => 0x58b44355a1d5beb2648474d89527ec540784c414648b280c24775ae37cb3602adb194e2aa3bb1b42b8dc
  | 2, 0 => 0x55da466d108f856c6058b79131dce776bf376c001f880a0d10c9123e1cf549d1dff741a9bf52a5f9d62
  | 2, 1 => 0xbdc15286129e9bdd04a1fb06f4a6167e493a47af8f68b7397a6a0cfff459279f54bf5bcd5c09f5b5f69
  | 2, 2 => 0x995293580434c611d5df3b702bc66c07ebc45f6650ace503a84a4e3b7f24dede169d72d1d12eb66a3d72
  | 2, 3 => 0x5806c221c7ad0e421362d6bbf91a8933989ca128455a3f78ab3b056541a65fbb6f99d3e12dbfa331e05e
  | 2, 4 => 0xf4cb31e4e62e55d53292e7679524d69e657109386683d24371a91443753c9ebf89f9803dec99ae74ccf7
  | 2, 5 => 0x790603d1c799c9eacc28ca221d98710a5fe859dfe549d7d20bc2390bad6f3bb59828603ce55852033f94
  | 2, 6 => 0x4603f77b9ec28dc4c60b87386b58ee000475062647ee214a4ceb023c408ca3cf202399d185eeee67afc4
  | 2, 7 => 0x485a0409ec0b3c038013ca6db36cfbadf2d7e92d579b1d2380ed2c8e432b89453e05ffea8f342ec39b5f
  | 2, 8 => 0xb5ddbd25f2d76e5342d39929783552df728ded2bb653f135c0882b22a01f8838a0e2f4d813ece9272d7e
  | 2, 9 => 0x9432cb40a8a63f0b08552c5e6a03684f0f824d0dc8acda22f8be75f93c79d09d9da44a7d74e811e65378
  | 2, 10 => 0x53b885c3be02635b497040ed77be5d2da17142811caf7146b6f43d957e6f453bfe61d5a9ae721c77bcd6
  | 2, 11 => 0x39b690590b41becd7bc828726b572b9ed38dc90fd4467629be169b0b51ea422618a9aae76eff180c804c
  | 2, 12 => 0xaa928e2c3e1da96b43479b8311f1d30a230d8537b6926026f2b64701338aecd2e81af2df3e2e968cc19d
  | 2, 13 => 0x4e956ad9e071a3068032fe176ad6d0e4ebb768c60daf3b0cf6043a071cfea7734951edb51cfd4b5eecf7
  | 2, 14 => 0x5220046aafa01ab8268741023a316f5b6a2ea055735ccb30015e3d23993a9e2a6c5b2055560598da31ae
  | 2, 15 => 0xb0875977902dd8f4b0fb006d69e449c9d965f6df8fdfe2cc75fbf28a324ebc0e75ab08a47af25806a88d
  | 3, 0 => 0x9696aba97bb28e6128e0b0d1c0c8f8f329ae751ecc5d20611b08260133b55a97f343f32e9464f0b8ed63
  | 3, 1 => 0xeb8e2504a5fbffb68010b7950c8e164e63dad85fc0e1877d4690ec028ce8ac991bc4a5a431b72f81ccca
  | 3, 2 => 0x44523da1d806858cd3c9f54c1a9cb7cb03bfdd91999ef0c8205ed2180e1187afc0927052c6c549eca05a
  | 3, 3 => 0x15cc4cc8458013079d7f43a7b1703ec5f65f5c14a6d701388a55a1267c6c34c8aa193a6a6ebde221b341
  | 3, 4 => 0x4245e19211495b172dd2b6e5d518386cd8da0e06a1757026834ae0ab7cad5fdb6abe35b5065f3e2522ef
  | 3, 5 => 0x3f278c363a772cf3ce3dac7b0c6e6471fc5ffd94b78f973304128742e079584604e26ffa8177fd672b40
  | 3, 6 => 0x8418b00dd8d17e91527f0ce0657eb00abecf21740eefb738a2902b12889d7acde663acd202b8e480942b
  | 3, 7 => 0x305ee72b859e8a53be3ec336cadfcd4d9939d0aceb839bd402bbc90fb98b9f6571d3c79789eb886536c0
  | 3, 8 => 0x732dd903b09289321a13dcd3054ca3d979a03193d4a6ad9d6ef4aa7fba482c016e8369209deec32ae2bc
  | 3, 9 => 0x9367154fa59ef515d068746eda8d87790066e84cf2aa36d7c818c1000dd0720f52191529c2201f4c317a
  | 3, 10 => 0xe7ff3d88718acbf4cd2690ac95d3422e1ebbea494e97297f145d6615c1e49d114d85405533af0dc3924c
  | 3, 11 => 0xe55600196d4f9adf463c2b8ab5c0c3c8d20fec3060f3c8495a62d5493f460830c6a50a652885ca104877
  | 3, 12 => 0x1e9ebb4d6ff42485001dfc2ebe4d4f68181ad4c8a12125a073c4e00c12a224a8034572963a07d533804d
  | 3, 13 => 0xb708e6c0ebe5d6bb67653bcc2b6594bcb815003213f584f7de442e1cab65e6e4d4407bb5a3d5ee5901
  | 3, 14 => 0xb055e4c2a1a5623cd0f9c458dcb4c844621de737fb2abb4a1f6643a0d5492d31233e196c924f1c99d630
  | 3, 15 => 0xa9b0a3595b9ab44fa31806474eb02d3947923ee488a4531ed9522ac64ae2252f66578f3c9e61aa258254
  | 4, 0 => 0xdd4443a0d5b98c66cfd8945a35d5c0abe948f268786e3a1ede215ee8df46302e4720a4dc36b755b22815
  | 4, 1 => 0x6463767316e7cb737ea003c848726035dcbd8b5ec381f8ba41cc242dd2ab812b992cdc7f9a2a409528c4
  | 4, 2 => 0xeb30a513f3091d96bef117bf71aaf065c1bc349e5b73826d175b3716ddf460da53106d71baba207e138b
  | 4, 3 => 0x73d7b91bf36eec78b47b8d6583098ef2c9ee4730a2ae1ad2537c5cd315232fdcf73ee98e442d7f84f017
  | 4, 4 => 0x17a7006146efeaf8f188c99368a5820328592306aeaefbf0a187c100ccfc240d776ec8206fa38d8842b1
  | 4, 5 => 0x80030e3fa230d340f2d77961570afe7a212782f9a4a3f3c44500bfac4efd8bab88ffa1c351d49ee79de3
  | 4, 6 => 0x47f7c24ab909f7f8e4d35cadccd5a18236bc5c5ebee8e4dbd4e2b2cda31384a57dac59d9042a15304ca3
  | 4, 7 => 0xa9420517160a55b9bc8ee5384ade4955ef20b96c1c88b8766dbd2dd0c6b604fd72f684e4604f6e7e4301
  | 4, 8 => 0xda8c340362e172a38768cb26728ef52efb582b1770b03f13b2716da4c1645919f8509164fbab79790f78
  | 4, 9 => 0x8d0cb0e2026c02057183da0529eb6ad632ac3a468b63c6522b9ddeb1d2742dfab5ca64fa8872abb51882
  | 4, 10 => 0x11419fddf0226e329678d9644ffbcb1295c1afc6794a150236d0407d3f4f9727a6f9a9b285197df070ee
  | 4, 11 => 0x43ac80b8a8bbaf6b8ecc2bbd5b0d3db9d33ddf50161a77fb424eedf54ad70f8fcfd0854baba7fc467502
  | 4, 12 => 0x28d2ebf8eacd3132fb2b750ddbd4a0a16cd49066ad6b3b348992ee038f3ff019b1507fa34f2a6d45099c
  | 4, 13 => 0xd52c5d846ad2a5c0904508c705372e108802212995cc8df3ad3760966677283164f987c846cf817e4385
  | 4, 14 => 0xb89fa6e06704032f0ed254094322bcd7b091531bf5c4719ca4e3e03d4ec1d2e506fb9b8fe784e6c970a9
  | 4, 15 => 0xfaf84eb08eaeccac1ca7a62e1531df7d89d747e039f561a7402d3ecb8d9ed1bf1d94e3b2ab9f10834e62
  | 5, 0 => 0x81ab48c89e006a9dd0adb112731fc2c37098dd37d33983f284a4193d3a56e0ef7a5afb7e8ecce146a93a
  | 5, 1 => 0x6ef0783c9db31e9ec23c1e6fb56afa67c60641f9cf995bd3b563d78ebf829b338d17fff453c66775a4ec
  | 5, 2 => 0x7a9bd224861342dffa7d3310b1f3503507cfb820e1f922b3c3f7402a7fb3fc46d3253941bd5053ef3580
  | 5, 3 => 0xeb130c52bcef0d8639e407ed070c114b6070f5b6914306851b93431983e945ae2fdf6bb6173e90f1af89
  | 5, 4 => 0xb0336ce252ff45cb927c297b395a724e3a262d0b82552d0d5a107c99b4c3ef87fb3108d726a6ad6a2c29
  | 5, 5 => 0x12702700f6b0cc4824eb4004e2b56d65be9df1eb03ebc2394f9d551d074b4a92dd3d3b7286cccbf08a5b
  | 5, 6 => 0x3c2dce35988fee3fdcdd6b4aac027c7c021b09eed8d76b2b7137bc8337eebf1686bdb5c71c3ee1417de5
  | 5, 7 => 0x84e855c491cf3b81fcf46584e5cb734f0c4789dee76747a396fb65a551768e338590ec197b75e1e6c141
  | 5, 8 => 0x36838a6a821e79c45e2c3cfc7984f884d47ba71ab230c1efc9ca40003e9f3c9a57f313a1c4fcd9017236
  | 5, 9 => 0xfc653605acbd84f7620516a562d57cf8fb57402c20c69da85fc7aeefa8e20677d80f61922b654fd9accd
  | 5, 10 => 0x773a46410dece2f8f07106046a11ff8aea13a19c98203b0ab1831d94aca05b223873201d2563ef9c88b1
  | 5, 11 => 0x993ecaf7f5381bb005ee960a5f78d04420b28eecb9a3236173baf70f2328faa1f2d31ec7f7d003130ffe
  | 5, 12 => 0xda89de198f1175f493415f4f75a31fbbddadd309a462ccee5df28035ec412b10663766a764ff0def7231
  | 5, 13 => 0xf1f60778df08c73d624c0e28879dc8dbe938bedfde95ed4e3215e6089efe561bb043591b4cc808e6c364
  | 5, 14 => 0x98fed35f33e2c15432328645f47c79db03ed95719aa4640625f644490181178a3ac5f9677cda0007be07
  | 5, 15 => 0x80cd9eeb62c1e98f7edb3c905baffd0ab0a887581299fa8ed7c02e827a156be66a6c3da44f7bc334e706
  | 6, 0 => 0x3d3b6f3950cc2817a8f55051e49b2b5601d31ba54bb93033854e27a302337c0f0a284087273d5e0cf0d5
  | 6, 1 => 0x495f11b8a7b5f7945fe2c093f35edd685d9ee5e8160e13635ae514907f192956aa99aa255bf1caa4fa5a
  | 6, 2 => 0x8430c0ae0777e09c57b79d1713c749de28193a6218475ef9a12f2e9f094ec75eee1bb3b2d0b223958cc3
  | 6, 3 => 0x429d2e562c89d7e02a30490df1225158e01fc570c8ca20b270d29101d298cdbc51ce6b7864ee6f8ff2bf
  | 6, 4 => 0x956cd5a8f5d71d10889d19b6afe6f757b0fbd930f6823840434f22b136f8142bb06f13a8c8731622b81
  | 6, 5 => 0x46396bf307efd6e5152a08570db07bb800d021d91b93ebef3bd064f7d45434cec8b633dc181e14e89e7b
  | 6, 6 => 0x6b42dce03fd4772373a563e9349267fbb868f2bb16a78b29ebb3e90dcc3e64eb09c62fe93718e6983a29
  | 6, 7 => 0xef28cf08cedea4ced503b923b636fa90493a2b46c009a9507ea79a24c4782a410fb2f4afb5aa8b6f82e4
  | 6, 8 => 0xc5623ed793c266108c169df7d200430379334a81f41ec37d076aa51e70ed0caef782c67f36c3f009b681
  | 6, 9 => 0x6af969eaa1eeafcc9bb7434a3bde1fe456518ade72987f100bdad942eca43d1e2c14d679d92a7c5f9ab5
  | 6, 10 => 0x1c841fedba1c96cd64dc3a60796d8f695d385925c1177320106110d986cf7080da43a78f5eba9952d87f
  | 6, 11 => 0x79705b9e7928b2611e540bc2d0de9caaca89180c01d636c246be617551a580a5ef23697905d42b2a8638
  | 6, 12 => 0x8b6f7f7aff5ee0e460d880f86ab8ee1b5521fc839cc4052ff15bb1459036bef02cf128025769412dac62
  | 6, 13 => 0xf43d296018fed67f96901167525a2fc855157d15a9056aa1b7222758b50de38695e6e50d7ff8cc6bd42d
  | 6, 14 => 0xc8fe8c15374aa123aec29a4cd001cac9e0de
  | _, _ => 0
private def cut3Fingerprint (i : Nat) : Nat :=
  ((cut3FingerprintPages (i / 768) (i / 48 % 16)) >>> ((i % 48) * 7)) &&& 0x7f

set_option maxRecDepth 10000 in
private def cut3DisplacementPages : Nat → Nat → Nat
  | 0, 0 => 0x2f8004014008807002a64876d00200a0038053463000400000302b805001401a000802c02004a02900141400050010004004034
  | 0, 1 => 0xe0030094007000802c024009001815403800800180340110c40072970002193003803405800e00b49b112ebdc0098034004008
  | 0, 2 => 0x238a5c12a001042803802002a001242825d6fc00d00f00220020008018026002028805c00400200080014500361a4800001664f
  | 0, 3 => 0x8041c3405d0013d2c00200a0068110070014020a158a24515004817c02e0026ba0002a1409e0222c640020070178022946012
  | 0, 4 => 0x3078030014002003008c0272ac015801c02200600100080020000028014df00232ab800c044e546feb6e0042022012b31c022015
  | 0, 5 => 0x9807400c00401f1c9802802e00e0010000001002007800340f002801c00605c0113be807c007019008410401801981bc002003
  | 0, 6 => 0xe80ac00e06a027008c162552999816000c010008803c0140190028028006045000800c0a0013054800400ab75001800c008000
  | 0, 7 => 0xd80c81a2039004807000200e01c5f3c004046001000401775e27f80100160320009ed145906a00280140252d20150000004005
  | 0, 8 => 0x19000802800100200340020030018098074001000008400e00c002802c00f5bf03501a000c01a0000000000001000ad3000801e
  | 0, 9 => 0xab8801000458b049000830276e000001aefa0e3001134803c00403f035400a06c000802800400c589800400c0030078080012002
  | 0, 10 => 0x1807000200a000813802000700180340f60242938096b20019016001804a01c005504401e0070070004070026022002a21a011
  | 0, 11 => 0x801001400406d85b405000107500cc4fe009004800c04404000d0010056000001800807114601d001001000a007805800c01e
  | 0, 12 => 0x90000148023006001401e003041006c0ca006002802801805201e024828000d004000405e006000010003c0010128010014001
  | 0, 13 => 0x200000040010018004000006003801401c052005800008a02000080cc00200c00000200000310068ea996a012844000800c018
  | 0, 14 => 0xc8100d74000000008000001500d00f00ba03f00c8104be0047009000c02e005001801211e6b20038000010040aaa8008072001
  | 0, 15 => 0x6300c40ce00200a805c01400a0834da801601a001810e5e61590025eb405c00108680000138e9003800001a00901e82c4002007
  | 1, 0 => 0x18c006087007344006735000a0088076005004800000207a003000800400301d800c00600200100a0000004028802000a002
  | 1, 1 => 0x10004002013010802c0e800400528663160000070050008020046800800601601b80040020160003e5420200100e002800c005
  | 1, 2 => 0x16000c002f35000800009811b000803c01e0230003048072009002805406a00a000000257c62b00100080940050018010004001
  | 1, 3 => 0x5819440200000703280fa076000d39c092027adb8120ac600b001801005080000ada96c94016003803000600200a00341ea006
  | 1, 4 => 0xb800400200b00186a0004003001000803001a04700bc00204d017258800400c05c8006fe1722be180011c0001b4f813c01a012
  | 1, 5 => 0x3c00b000a001002003015c01603f003c0000017561af279c00c01c800cb8e007001e12800a001002800c04c0c800d1e3416cea0
  | 1, 6 => 0x3180340cc00f00280010d322300c80000eedc7000001402802a00100000200e400000d40040210079aa400800700d00f400a00f
  | 1, 7 => 0xa000000803800200e4048853021805c14539a00b000400c5133950044032003000cfa59059657b3aa1400001d0008030238021
  | 1, 8 => 0xf00641e989600280100020020528000004006a34d6ac096001009b1a8016000020807800800b02000140bc1f200a005801e01b
  | 1, 9 => 0x8803000a00200261a018a0100099a2800202f00a55a800804400080044b20000018000006002008800000e0020110028010a70
  | 1, 10 => 0x600d005406a05a009c0158800012d2c01000700b00100274fb005bb580ea008048800401a0020b1000400a7228fc391c052003
  | 1, 11 => 0x1e57400a00e5c9002001202b00d03f54a80035fe80140033b70048038002c7b00000260ee00b001c76c0037260013b140d504a
  | 1, 12 => 0x5800404800100c20b000001500a810c0000000420e5c00801600380040000050028006ed200100b8004040aae0011414000013
  | 1, 13 => 0x6ea002404a0aa00e000411000a0388260000043008003d97001948f801800c00a005802ae00001007001400401f002995c068000
  | 1, 14 => 0x1dfd0013155002ceb95925e10078010c4c003462e2e403000200080a0056004008504303801400000a003c0010008024008001
  | 1, 15 => 0x1b0004042028680410ee860070018038016008048802001801ebef83f48d2000003001401a01874ae64405001000100a8002001
  | 2, 0 => 0x3004a34e02c001800402a0004f5586c04400671b93c04bc0850060024002041009807801001200381a800200000c8054006001
  | 2, 1 => 0x4400c02604580bc01000105380052b0003043802c00000a007800400f44400400d410c005001002506c06600500000a2004
  | 2, 2 => 0x11c5c000c0010238019ea8007000d6540a400000d80100080016d700b0030002019013800e0060348038000003004001011a01f
  | 2, 3 => 0x296c0004118000000400200b00b803c0967d801fd97c05805104e000803605d1e4000c03e063879806801802b8dd804990e00d
  | 2, 4 => 0xe0054002012002000404600001b8004016015322013001c00300094a000a000000604405a00901137783aa07cc640008007820
  | 2, 5 => 0x801816000505100040f000f902801400408d001800415c01d017000800001f006006801c84f00a80dc016141019196400200c
  | 2, 6 => 0x802c0010008004006000275800403a02700b058c00a00055adc2400400700001b000a081001000400e0170008048036014
  | 2, 7 => 0x80054048020000811d07c003002804001a001b07801000400200000ac0a97d800680fc00a01c001000402b687006b44a904032
  | 2, 8 => 0x3ca912d3a00b006000c00400d01b822c000014060001806e00742700cc03e08700a00140040000178000002a10001022013000f
  | 2, 9 => 0x4b000800a001005000c00a0080af038c30600100c80440d4007000805000800d0189462a1200300080c403a01d0038111304003
  | 2, 10 => 0x8014002400800c80ac006007001001c0020049fc800800c01704e35e0008018009005c00800369b806c004019009803208403a
  | 2, 11 => 0xccd80200050333f90bda010000004c01e00300a000561000501201addf001344680780800006eb003c00201b006801800e000
  | 2, 12 => 0x3550070e0400100f8148014008004001802e014007001000800503d81ec0e00090bd000800000100b8052dd400a0cc2340006078
  | 2, 13 => 0x2006c03c007001804a00400100600d40e800100001e00f0003003006801e0cc01c001000200304e81cc00e0138d301140f75fe
  | 2, 14 => 0xbfd00f2c9c00a01700569da0050010305074009009805c00000c000809408c0030020030019309b7985b400600e032806400a00c
  | 2, 15 => 0xe80d00228da01b80040d2003015807c00600403ea8bae76df510a02b001201500200a4018e76000d5b800c011003800c00e009
  | 3, 0 => 0x2e26948005054001005c0020420000000a8d71d002003e0125e600e05d000100001c001f1d401dca7400c0012b10028026001
  | 3, 1 => 0x4000000600300c802000c006001800009c00b001800800603e9d6803c02400a00f02f000adfa02280ac00a00100c802c01e003
  | 3, 2 => 0x10044072001007d62c00400000900c40380029d1013000a00f00280361b000200c003c01a001004001000200102e000667a583
  | 3, 3 => 0xa198110042003085800c002005003000401e003002000000401800280000000005bf0004006028012000411400100a33cc02201b
  | 3, 4 => 0x34010014005000401003d011000403a0000ea000402000b006008c030002002001c02400000200a800400c0068004000031
  | 3, 5 => 0x278018b5600f0038000002001002000ab320398f5002e94e00400582b01e400000985d000601da17800400600700d813c004001
  | 3, 6 => 0x1c77008a0060000004c140090008034000006009805c04200e004800400c00800f80001700000008008012000001422812801f
  | 3, 7 => 0x8d00985680ac12b000000285121400882a2f8c05002f003001009e
  | _, _ => 0
private def cut3Displacement (i : Nat) : Nat :=
  ((cut3DisplacementPages (i / 512) (i / 32 % 16)) >>> ((i % 32) * 13)) &&& 0x1fff

set_option maxRecDepth 10000 in
private def cut3CodePages : Nat → Nat → Nat
  | 0, 0 => 0x35c1ec30beca0028b142f56800564907fad07b05201cba500135506f73400177815eea8000000b5fb500086a477f6acdb5742ebeca174148073d948e8ad131db50001de01df65001354167eb4002240e9f568004d583dbc56aa9aa895f950008942efed40000003afe680044d5df7cd00015a12bfaa0012a08ef6b4002aec40fd68005d089bfcd0001de263f6a
  | 0, 1 => 0x113cd73eaa0009307bfda80058b15afd280000004ffaa000d3c3df6d40012917efda8002e944bf4d0005c00a7f9a8a20a4039f2b459b01ae7d57555d0ac8fcaa2505201cfa50001ec087f34310148073e943d82900edd2b832fc2b6f6a6b85f856ded4000bf0a8fd68004a8053fcd36035c1edf65000ee1b06f340017783ffda8bf11d089a8d6aab3c111795
  | 0, 2 => 0x14d4c07ed4000c007beda80011d021fad000ac8047faa00104112ef3400336b607d94003df1897cd0001800a7f6a8a3134bf5eb4002e258b7e56e2225440fcaa6323a263b6ad9959177bf4a001d518add68006790bafb2800b823a7d6a15a11003af2b678148073e940036005dfcd00083c1efb9a64889474f8d400071888fea80059e07ffb50009820b9f95
  | 0, 3 => 0x1710d47eb571224098de280022526ffb56aa0f6175f656c0508257ad40019b0adfda80017e12bfb5000b3d576f6a00019030f6d40022007bfd68000004dffb5000b3d13ff9a00000106ff54894d707b7d943d82904b5d536028401dd6500135416ff340003d837ee68005d023bfad2ef1101e2faa35c2603dbecb2d9779ae5d56cf07b0899cd000bab1e3f5a
  | 0, 4 => 0x864bf7ed40000061c7e55c197e23be954d59825a5f5500110014feb40025b0077e54003aa00ebca80035c129f651d22b43df2d40000046e7d54001180537b500044a193e6a001b326abf2b678d70293d940059e4c7fd5000b3d527faa0006b812beca001ac0077e96b20ad1317d500015a083eaa001590937ed4002cf1e9f5a8bf04400ebaadc1b3c6b9f65
  | 0, 5 => 0x44a3a42268b5145779ae7d5400225035f5500046e477f6a00026814ff54000000a9fe6800118213fb5000694177f6a0016790eff54000bf029bdaa5b3605dfbcd0008f029ff5a001354147f34001ad088fea8003eb0f7dcd00041a263faa0002b4117ed40005087bfe680055d0537b5000a9201dfa50001100aef357126a8b2de28004780537ad07b0c811335a
  | 0, 6 => 0x1458bcfab4002532d47d52e23df021bc52ef35c1edb65000002a1bf4a003554b65e5400516982fcaa2541a01dea5000bbc26ff5400044025fea8005c133ffb5305052096baa000000147f34001b0010fe6acf1e902beb54511d20a6d5ab8935512ef14001f3861fe69b01ae15afb28005f03a7d5a0016b9a7fed4000d0810fd6b3c8e9130eb2e765de255fa5
  | 0, 7 => 0x1aa8083f2b67ab20adbea97797e1317b5000182097faab3d35577d734002f3810fe68002f815bfcd000ac8cdbf6a9aa895103f2a0014a97edd6800220088bca80000003bf5a001aa812bf4a474220299d680007b089bcd0009aa193f5a000d806efd54000000a2fda80045144bf4d2254405f9e650002b412ff5400251451fd68004c16c0fcad4944a866eaa
  | 0, 8 => 0x15903fff54001b0011feaacf2250f7d55000ac061ff6a00083414ff54002e09ae7d96cf2ef00e7d280044a50bd6aadf3548ef6b41ec308076e940026323bdb53833285fbd2a00005409ff54002bc4d5fd68005639abfcd00023a1e3b6a0002c814df356783d8076e94006790f6fd28000ba06bf6a44a17414dcd40006e829bea800000619fb52251301efaaa
  | 0, 9 => 0xd545f83db6ca001b0022fda8004a2907fad4516c06b9f551d22603df2d400000025fea80055d69ffb56aa5de1edba50001ec087734002e8225fe680044007ffad00066c263f6a00135582ff3400336dc47d54000dd15bfd530523a0a6b6ab3c6b8ca3a4b5742e859bda8005c4095fcd5648a26b9f550011e112feb5aa83d8293e94003eb0f1fcd0005de1e3faa
  | 0, 10 => 0x9ab07912ed1400112909fda9b022500ef52cb65de26379a000460447ed4bbd1297eb9ab4c4d5156fcaeaa6c01edba50002f00aff5400336a257995128e9053e35000162057faa0011448c7eb400000485fd69c197e23bc956aa8a23a5d5500167979f754bbc148073e94000002b5fad4d5950477b5a00179e60bf2baa9f607b6e54001800f7fb500002a053f6a
  | 0, 11 => 0x34fed40017981afea8006aaba0fca8007be177f5ad5567977b74baaa288ad7e54004d502bfcd5c1b3cee379a000000e0bec2002cf237feab3b09812afd2800ba0d83f9a0019b43dbeca001ad17efda800126053fb5000520261f640015743dfed400044069fdab555645e6fd280012a01dfa50011e1416eb400000482fd6b554510bafaa80000142df95
  | 0, 12 => 0x3a43dfad4001f387bfe68004d5035fcd000ba06b9f55d545f84c3ecb679128077a96cf45135cfaad9e328477d2a001582247f35aa9128445e54001690f7dad00023a3bfd2a000e0c77fed46b8148253d940059e035fd55e7bb7355f950015266aff353565417ebd680069b8a2fca800ac0477f6a0007344c3ec200177822bda9ae0ad131dd536013001dba5
  | 0, 13 => 0x44a1ec03b74a00000117fd6800225309fb556015a262faad98bbcbf3eca0023c07bdd6800194053eb500068ecdbf6a001591417ed40010685dfda80022539af30800ac907bf9a82089506ef340027dcd5fe69778e900eeb28003281efb6a000003343eca00131a0dfeaacf225329eb56aaac9355f95b3c89474f8d5aaab201a7e940067612afd280060a11379a
  | 0, 14 => 0x12d8b1feb431014820baa80056f8f1bad0007d8d83f9a0014d412ff5400228878fe68d707b0f0db28007d8477b5a000000187f35aa8148207e94002c04dffb5000b10b51f6400130577bf2baa91291d7996e22ef35cfaade7b8935778a0008946eff5567977994f5a8003580537d52ef2fc47692a15a0a4105d540019220dfea80041e5c3fcd36044a11369a
  | 0, 15 => 0x8950bfd34001efa25fa6b552ef052fd28005e6263faa00167814ff54001600adf9a800109131db500089e0e3f9a000374257f5400000119fdab3cdc4130fca800cc0175f65001710115eb4001c1b60eda80032b15bfd50000ba07bf6a1d21ec03baca002b2237beaa6aaef35cfaa800cf2255fa5001581b07f54001ad05dfda800324095fd500008808379a
  | 1, 0 => 0xbbca17ed4003555607e96e259e329ead0006b44f7f6a000ea9b06f34001600077d940067944af52dc49aa47774a0011208efeb4000a104af5a8002ef165fcd00070e62bf6a000d3c8efa55aa9b011d7d94000008c3fad00005206afaa0001ec1ff6d400226ae7fe6b4dc4f15afca8009aad3fb5a0014583dff340029c91dfda800000179fd50000c801df65
  | 1, 1 => 0x6c03a44c72d4002cf535beaa9a87b0f15d5000b16055fa500167858ff548951020d7a96a4a2500ef5280083c49bf5a000e28d0feb40023c0addd680056fac9fb5000164177e5a46e2b4107d559a0bf0597d940059e343fad0006b81efbaa0003a414fad40033011d7d940019431aeb2800cec261fa50002602577553548e898ed6800098041fd50006c01efbaa
  | 1, 2 => 0x507f34002a4a19fea800000da2fd28001300ebf9a9ab304173f2a003553ec7e540059e041fd5000000833faaa2d3ee6adf3400141044dd6b555c444afcad6496cbbf79a0010781bef140011b829bea800451041fcd000188082faab893544c6f14003550227d9400225231f35000888263f9a001aa97c3f2a002f39a8f5683d8440533cd0005de1cf79a
  | 1, 3 => 0xb7ed5712b24d5de28000001d9fad0006c02afb9a00049856fed5aaae259e7e54000003d3eb50000c215bf6a000fb074fab4002e203ffd6b552ef110fd280018817bf6a96cbbc4aef34001b035cfeaacf4b65df3cd000d36d71fa50002b44aff54001128effda800516131fcd000648263eaa000094117ed51184c095de680060a040fd28006c098fbaa
  | 1, 4 => 0xc6112fd540002f829bda8005c424dfad00000010f78a0005f8b4fa35712cf0e9b56b5f91d230fb2dc49aa1ef38a001aa8b4beaa001ff0effd680069b0bafb2eaa9aa1edf950019e531bf4a000000a1fe6800360189fd50dd0f60a6baab3d35403b72a0023597efd6ab20ad0893cd2254402b5ea5000d3c14fed40008e8b0fda80044d2b9fad0005de2abf9a
  | 1, 5 => 0xcdb7102ebeaa000a104afdaab21ae088baab836f65f9f6500173eb07f35712b207bae68005e744bfcd000890567f5a35c0a412becb144ae11df468002ef0537d566d8a2175f55d5535456bf2b7126a97e9d280002003dfb567915a261fa5000c90937ed400000050fea8005c1b16fd28008a2057f9a00159014df55aaaf3d9e7e5400000b07fb5000000d8bfaa
  | 1, 6 => 0xa0814fed4002b2029feaacf58b6c0fd2800ac92db79ab3c650bf7a54000c5029fda87487b0898ad6aa6c0261ba544a3a456f8d59b5a785d7d9400225440fd28002fc223f6a000cc02efed4003555357e9400451505fad0000ba12bf6a001144ad7eb4002ae898fda8004512f3fad00089e01df95b3cbbd12dd54000d718a74957782904b5d56aa5de0a4fa5
  | 1, 7 => 0x44a5f814dcd4001ef820fe68001420bbe95000504263f6a0011ac8efeb4001f602ede287487b0536b5000ac8097faa000be014ff340003d86bfda80005e053fb50006b88dffaab3c65003baca00192137fda8bf0440533ad0007fc5fbf5a000c90d73ecad3456859eda80034d2fdfb55c4ac0262f9aac8ea8d72eaa001c1ac0fdaacf225089b4d46b23a46375a
  | 1, 8 => 0x112112ff340017517efd680007b0addb50009aac93f9a0003e877fed559062029baa977a250f7d55000000053f6a00113574ff3535474829b568000005c1fcd0005e6897eaa9065f88efa340017991deda8004d5231fad0004f6477e6a0002b4447f555602e83fbda80000008bfb56aab885f8f550004741776b567aae85dbda80041e829fcd00087c167f5a
  | 1, 9 => 0x17102dfeb4001748adfe69b0225440fd2800b8201dfa5000d80cffed567a6a9ae6d56b23aa15bb4d000d54651f65b8935577ef14001128abfe6800225163f550009f6d83f9a001740597f353547480775563c11d0533ad0003143bbf6a0004740d7ed5742289ae7d56a4a254337d53601d21ef96a000b50149ec800223098fe680003700efcabdf7b00a5f95
  | 1, 10 => 0xba573ff340025b0adde68004b66c1bcd00044a3a7d6a7d86b83dbeaa0013187bfea800360093fd50007be5faf5ad54bbc2ebecb590bf11df4a8d707b0527b28e90f60a696aade5f88efa540029a07beda80007b053dd500044a0a7faa00159174ff34001ae358fea9128e9089aad59e35c1edf65b3c6502efa54000778e5fdaa279ae15afaa8005a8895f64
  | 1, 11 => 0x2ddbf48002e235ffe6800000235fad6791300a5fa5ac8ea874eab40025b0e9d568000008a3fcd6aa5de895ea5001145ad7d34001c1aeffda80000045bfd511d0f617792a0014d03dfed400106a0cfea8000dc0f1fd50008f0263f5a0000000aff546b8568987d96cf4d5329ead000ac8897faab3c894d73ccb710bf07bad680041e649fcd0001ba263faa
  | 1, 12 => 0x1590777ed4002aeaeffdaa28a2535cf2a8005f0177f5a00162d12bf4baa86e87b6e94748dd0f7cb5225440111795000894257f54002b244dfe68004480f7fcd000706897f6a001712e0ff34002e2194fd6800061053fd5000000b9ff9a000d80447f5400000539fda80000048ffb50002b801df558f04741feeb400177829fea8005c46bdfcd0005e6467f6a
  | 1, 13 => 0x880bf3eca0035f91d7d94003f25dffcd564a9206afaa000d684afd55aaa6a9697d55ad2ef2fd7b54d59502b6f9ad553544c3f2b4d4d707b7d94005c19abdcd3050f60a6baa6c026014d754002b28ddfea800358279fb500089e5faf5ab3c65058fad40023c46e5d540042315bfcd00000128bf5a000f280d6f340026a858fd680069bac8fd2cd5982175f55
  | 1, 14 => 0xac82b414dd540022417efd68000780c9fb50004f82b7f6a00179c5aff35aaa6a8293e563c11d0f79ad000a6a377faaac8f280d6f340002201ade6800225045f356cc5de475f6500065056fad46b85687b7d951284400ebca8005de2aff9a00012824ff54001410adfdaa6a87b00edca80000094bf6ab3d5bcca7a54002c5451fe6ab20ad00e7d28002fc2cbf5a
  | 1, 15 => 0x11e014eeb5679b02efaeab5511d088baa8001ba193f6a44a1ec30f554f7cd70293d54004fb8a3fcd0008b6377f9a0000027ddf340005885afda8003a55a8fb24d56b82b7b9ab885f856deb55608e83fbda8001ae110fb2ecc5de0a4fa5000fb1f57f35b31778ad7e965b2ef35cfaaa2505201dea5d542b42ebeca001128b2fe6acf2ef23b7b55640f60a6baa
  | 2, 0 => 0xb3cd80ca7ad53565b2efde2912a1935cfb28000f608bf6a44a86474f8d400112898faa8002c01dffb56aab3c3a5d6560a6b8149ecbaaab218a7d966ab60157f4d00044a867eaad5559074baca00228835fe6800225285fb5000ac8573f5a0003746d7f540000009afea800360279fb500089ed73f9a0007a40afad4000003ecfe6b555c4ac87caaef23a223b6a
  | 2, 1 => 0xb8967a6aef15591d50075e540059e027fd500005209afaa000ac8b4feb4002b04d5fe69f607b00edca8002840a7d6a0017108c7eb40022797efd680053500efd280044a463f6a000f60149f2a0026f829fe6800225419f55000000fcbf9a000fb056ff3400192219feab5528223af32800ac8223faa000c9112fd54002e207bfe68005c4053fcd000cf2d81fa5
  | 2, 2 => 0x15bc14fed55926ab60ee6800219053fd55c444a866f9a35c260149eca00177994f5a800448889fcd59e328263d6a44a8803dbd4a002cf3dffe680066d44afb2eaa15a0a4fa5b886b814beaafb0d707b6d5400225285f35000bce0a6f9a001aa8323eca001b002afe68006aa60afd2de79aa477b5ab82d81ac5f540026a878fe680003f00efb2cd523a1efb5a
  | 2, 3 => 0x6502efa54002f3829fe68004c10527ca80015a043f9a00162e6abf2b7126a9a1dd2b663605defd2800000567f5a00108d1bff34bbc8e83feda800360440fd2800ac8d3ff6a00022014ff5400000011fea800305053fd559e60a057baa8a25f856deb40036635a7e94004400537ad000d54221fa50000003bff345f88e8adb4a8003ce053fcd0001d21e3d6a
  | 2, 4 => 0xd5417414beca002a4b24fea8006aa0c2fd2d4944a881ea58f047456eeb57126acc15e14005e7bb6fca800328477d2a000d684c7f54000440077e940007b0c9fb5000000d7ff9a00167876fad4001af2f8fe6b55360130fd2800000dedf650011443dff340027eca8fe6ab20c4053f55000bce2c7f9a0012d8d72eaa002cf029bea9128dd0f7d5500015a06afaa
  | 2, 5 => 0x44a8343df554003554487e540034f44bfb50006c0837eaaac8ea88eeeb40026a942ed68005c40537cd00005208bf6ab3cbbcd736ca0010c8e9f5a8005c1771bcd0006c098feaa00089414df540021f17efd6800000063fad000ab0262f6a00107856ff35145128077a54002ef24dfb56aa9065f9f550017100d7f34001b0194fda80017e04b7b52254400a4ea5
  | 2, 6 => 0xbcd12ff5567912829baa8000005dffd500046e6b9f650003683df754002cf488fd68003055dffd5000b3c881fa50f611014e7340017487bee6b5507b0c2dd280044a0a7eaab8967ac59f2a002e24b6de2800000d54fd259e5de652d6ad54d8112bd4a00000179fd68002ff021fcd5c42fc166f5a0001ec1bff340003d863eda800225315fb55c49aa0bb78a
  | 2, 7 => 0xd557102ebeaa002cf025feaa6aaef2fd7ad000a2d3eef9a001209b07eb5aa88e87b6d966ac1e44bbc50005a89c1f6400091c8efed5b317797e3d94004830537ad5c4342477d1a000d302efed4000d701a7d94005c469ffad00043201dfa5000894d0feb400056838fe6912a1915b7d5000a2c2aff9a0013f66aff345f88e859f4a8000250457b5000b89583f9a
  | 2, 8 => 0xa2d354bcfab53565b4a8de2800478065bad0005de0bbf9a0011e03dfeb4002b2383fda8002ef04bfd5000ac8057faad363a456baca003000157e97552ef2fc7b2d645de2b6faa0005f8ad7eb40011b8077e96cf1940536b56aa890261f950002c4226f34002cf305eea8005e7ba1fcd0000004fbf6a000002e7ff348dcd70ad7d94004d5707dad000020033f9a
  | 2, 9 => 0x1aa81fbeca0008e919fda80008804bdd50009aa313f9a00000010fed5742e24d5de280047807ffad000754bbf79a0004604afed4001ae2efeea87482904b6b50009aaacbf5a9aa6b83db6ab710bf11db468000880f17d559e5de5faf6a000d3c1ffed4bbc440837e9512a2024cfb280083c6b9f550016782d7ed40000006bfda8006aaabafb28005f01efb9a
  | 2, 10 => 0x167a545f34002b202efe680059e04b7d52ef44a6b9e65ade6508efa54001a7a25f9ab554516c0fcad9e9ab305b950000680cff55711b017ebd68005f0b89fcd6cc9aabbdf95b3c6b83db6ca0021f059dd68005e716bf4d00012a177f6a6c06b8253eca0023c109dd68003e2095fcd17e23a0ffd2ad544744c36ca000a1029fdab3c97e130fb280005c0aff9a
  | 2, 11 => 0x1678c57ed5b31778297e94005c123bfb56aa96cbbd7950012d817ef35590d701a7d940022507ff35000bce5a7f5a00000235feb4000b485df468002090f7db5000b8846bf5a000e34e6bec35bcbf11db4a8005cb44bf4d4b65de0bf79ad54474149eca002e0811feaacf1ae162fb28000f00a7faa00098cd73ecbaa91297e79940055d5e5fb5000b3c67ff6a
  | 2, 12 => 0xd708efed4002b24bcfe6800169157fad000cdabbdf650005f81bfeb40004a859fdaa28aef2fd7ad0008901efb9ab3d62eb23f4a8942e844d96b5536044afd280046e5faf6a0019b456beca00141142f4a80021935cfb2800000acbf5a00089412fd5400000184fda977a7b231f350008a249bf5a00162c8ebeca002e2282fd6800153131fb56aaac8175f65
  | 2, 13 => 0x145803bf2a000000c0fda8002f8131fcd00044a1e3faa000000777ed400160118fda80041044bf4d59eac8bbebaa000474597eb400032029fda800324053fd534f23a17792a001aa8c53eca001d50adde68002ef5d3fcd36035c111755d5567912bd4baaa288297e575545106efca800aaccdbf6a0002c84bff3579ecf0b5fa697787b0535d50006c0ba7f9a
  | 2, 14 => 0x1e0226f34002ac11dfda80035c0b3fb5000aba897e6abcf67977df34003550787e940015c0f7dad00060a263faab896797c57345f88e918f4a8003603fbeb500000158ff9a001b3074baca002eddc47e574dd9e15afd2eaa44a261ea5000001c3fed4d81128e9f1ab3c8980527d280089a897f9a00162c14bf4a00226837fe6800324629fd5000176043f9a
  | 2, 15 => 0x12d8b1eeb545a85b607e540058b9aadca8001ba01dfa50000001b7f3567977829eea80000069bdb532463c895fa58a289474f8b57123c11ddd28003df0457ad0004f6477f6a0000009efed40012d898fea800095089bcd4d56c01efb9a0019b66abeab356608ad7e54003df0f7dcd0009502b7f9a00167979ff540026aac0fd6acf35a5df7d5000b8803ff9a
  | 3, 0 => 0x15bc03beca3a44c029b5ab5545144afcaeaa0f6111795000001667ed559112844da6ab20ad089b4d000000491f658f05f88eea34bbc14825eea8002ef41bfd52ef08801d795000cd977fed40002c83ffdaae25643157ad2252fc01de651ba1ec30fd5400025029bea80017e157fad17e23a0a7d2a001a6c14bf4a00000564fea8004786c1bad00044a097faa
  | 3, 1 => 0xb3cbbd12df54002e0994f5a8004a8061fcd000af6735f61001afc8c3ecb712b21a1bd68d707b0c2db2eaa9aa175f55000001e07f34002ae8adbda8006a6b88fca8006b05faf6a000880149f4a0010c8adbea80056433feb56aa2fc1edf650002b4327ed4003551427594005492fd7b50008740ff75a00046003beca001410077d9400000657fd5000000c79fa5
  | 3, 2 => 0xd54bbc3dbf4a0018291dfda80059e165fcd0009aa6a3d5a0015582efed4000ca07bf5a8000ab0b1fad0008900a7f9a000d60257f54002f8564fe68003040537b5000ba02b7f9a0012a112ff359003d8616e940056446ff55000ac8bbffaa001a6d12bf4ad8074844d568005c5a6bfcd000d98261fa5000650226ab40026a9a8fd680000004ffcd0002123f375a
  | 3, 3 => 0x9ab30455bf2a0002203fdd680059e5f17cd45144a6b9f552fc2b414ded40022007bed680026300efd280044a1efeaa0001ec107754000003eafe680059e285eb5000b822c7faab3d590ca7ad46b8620293d94001a1131fad47850447775a0000fc1efed400170a25fa680011d14ffad000156177e5a00000088fed4d80d71427496b23aa0533cd5c444a881e95
  | 3, 4 => 0xdbcd81ac3f4a00074837f568003830537b50005de43bf6a000ea912ed34002b0095bea88e9091f9bad5352fc1eeb6ad55590222f2bb31778987e95b01ae0f6db28008906b9f55000f5814ff3400220225f96977a25089b4d0008a02c7f9a0012a0b4feb4000bf03dfda84c07b0535d5000b06a0bf6a0002c414ff55aaaa4a257a9400564021fcd0009ab339f91
  | 3, 5 => 0x1e03276d400141225fda80041e0537cd00046e897eaa44a26014dd55354148073e54005c4891bc5000a82897eaad54bbcbf3ecb9e44c0957e951291d131d356aa44a5f9f659065f856deb4000d70ab7d54005e70f7fcd6aa9aa5f9f5544a1ec257554001c1aefedaacf0e90536b500060a083faa000000cffed4002b7918bda800194089bad000a6ad83faa
  | 3, 6 => 0xf611014c735aa912a0d7a94005c4111fcd000a920a6faa0006843df6b4002f85d0fe6b662ef0bafb280063c895fa5b3c650226ab400226839fe680054915bf556aa8f04757550014b228ff34003664b67e54004d5433fcd00023a43bf6acc02601fbeca8943d829aeaa6acc12fcfaa8002842b7f6a0001ec12ff54002a4a207e94005c1315fb50002fc256f6a
  | 3, 7 => 0x16cdb03f4a0034c4d57e55b01fd095eb50005de3bff6a001354257734000a4829fd68001c815afb0eaa44a3a5c6544a880222d2a002b7c78fd68005d00f7dcd11d1300a6b6ad555904c3f4a000ae029fd68004d50c9dad000b88cdbf5a0015969aff55aa9ae0ad7e94002ef44bfd5000b3c042f9a0008dd12ff540002e829fda80069b44af528005e611379a
  | 3, 8 => 0x9ab2a0d73eaa894bf11df4aab245189b7cd5c45de477b5a000d7025ff54002e2383fd680058b0bafb28008f001d7555de47484f6d4002e818afd680000031afb2eaa7be0a5f95d55144149f2a00050029be68003ec1bbfcd000d4c2c9f95000002a87f540006e861fea8005d089b7cd6aab3c475f657be1ec14d73511977895de680058b328fb28009822adf95
  | 3, 9 => 0xb892d97c6f1400131895fea8003600f1fd500015a0fff6a0000002c7eb40004c095fea80018a15b7b500015a083faad5447484becbaaa3c11d7d540041e41bfcd5c4ac8bcef9a000174297ed4000bf160fd68004d542ffcd000ac0177f6a000374257d5400112844de6a3c17e23be8d0008a2227f9a00065003becbaa8bf0293d948e87b0535b5000b88c17f9a
  | 3, 10 => 0x3bc117a544743d844cd68004c10f6fcaaef2fc256f6a001458257f34001b1029bea800000b15fcd000b9d713f5a0017102cfeb5079128e9f16a28ae935cfaa8002fc0c7f5ab88d80d73eaa002e085dfda8bf09812b7b500070627ff6a0015bc587ed5802cf0157e940036015bfd50006b80a6faa0006502d7ed4002b00adfea8003052fdfb50003283b7d6a
  | 3, 11 => 0x1a6e27bf2a000748b1f5a8000a10f7dcd66d130175f65b3c1ec14d754001778e3fea800564013fcd56475489769a0016ceb23f4a00241a25fd691b97e15b7b559e32816bd6acec2b44abf4a0033cd607e961d05d07fbad4d544a6b9e55001590257f54000003b8de68003ec143fcd07b0f00a6baa0012d8446f34894bf07be9a8005c4285ead4b65de01d795
  | 3, 12 => 0x3e7f3567a6acc17e540059e5f1dcd00000167bfaa000c1474fad5aa9b00445e5400451315fad5c4164177e5a2fc2b43dd6d57126a829de280035c1d3eb500096c477f5a0008dd193f4a00000575fd680011d0f1fb547823a1ef75a00114478feb400112895faa80053523bfb50007be5fbf5ad55590bf3eca002ac03fbda800037053fcd000000067faa
  | 3, 13 => 0xe0dbdbecb35654360ee68002f3315fb53601301efaaa0005f8487ed40035515c7d540046b5dfbad0006b40a7faa0003a4627ad400227a25fe68005d00bbfad6aa23a175d25ac86b8569eca0027db60be680000068ffb5679ac0261fa50015240d5f552d9778e9d56b368ad0bafb280000054ff6a8a3134d73eaa000e68eb7d86cf4d59517cd00000058ff5a
  | 3, 14 => 0x1679ac7f540025b05dfd6a9a87b0535d50001ba0a7faa000c918f3f4ad80a1098f1a97791d12bdb5000a6a6b9f65000864937ed5742e217ebd68005c46b5fcd0001ba1efbaa0012a1b07f340008e8abed68000dc0f7dd522524c177d2a001590a17ad40013d97ef9a80000014ffad00096c1ef79a000894327ed52d9778adde680017e189fb50009411e3f5a
  | 3, 15 => 0xd804aff54001d50e9d56800564131fd5000d54461f6500135627ef15355b00adee691297e23be1500041a01dfa5001679ae7f5400160059f9a80059e111dd5000648837eaa00154131ff54000003e2fe6a6aaef23bdad00046e083faa0011e003beaa003552c07d94005c4285fad22524c491e6500086506ff54002e82effe691ba1915b7d522535c261f65
  | 4, 0 => 0xb982efeb4001b0026fea8002250f7fd5000941147f5a001704a17ad40022403ffd680034f695fb5000a6afb3f9a00012803bf4a00112840fa69779ae052fb2a25440865fa5b3cd80d73ecb79ecf1a8f568002c015b7b500034246bf5a0006503df2d4bbcbf11df4a80044d5dffcd36013011339a00016414ded4000e697c7d8512a202fcfb2c7823a46375a
  | 4, 1 => 0x260257d546b86e87b7d940045166dfad000ac0bcffaa0000021d6eb40000007bfeaacf58b8a2fca8006b0177f6a44a8808ebcca0001702dfe680031224dfb56aaaba175f65000002e2ff34cd99905d7d975507b0525d28009061eff5a0012d82eeeb46b84c0445d54003df5dffcd6aaac8475f65b3cbbcca72d40036605d7d940015c1e3fad6aab88475f55
  | 4, 2 => 0x7343db6c2002b2516fe68001cd088ba8aef110097baa0001ec3cff546b86e87b6d940051f2fdfad6aa1d22b5d6596cbbc3de7340005887beea800451505f2d0006c0d6bfaa00089430ff54000004bcfe68002d4088baa000000223faa00140dac7f359e48e8987d94004d5021bc5000b3cc17faaa6a6b83db6ca0028b029fe687482900eeb29ae0880a5755
  | 4, 3 => 0xd603df75400000427fe68006aa6b8fd2a2523a263b6a0010d42efed5aa9b005d7d94002630537d50008a2377f9a000e0c8c7ed400112a1dfaa8000001e1fad000dbcd81fa5d5489474baca6b85687b6d9400360581f3500060a6b9f650006b8173eaa00160059fda800000045fb500044a083faaac81ec2267340030e4d57e56b22f323bdb50001de11375a
  | 4, 4 => 0x1079b07f351460f037de291287b08994d000432833faa00025414df5400093098fda8004516b5fcd00090450bd5a00098c2efed4d803d8076e940053544bfd5000cf20fdf65d5567a6abf2a002b7a82fda8000ab0f7fcd5641d201dd6500000041bf4b59112a207a94000c605dfcd000cda0a5f65000b0014ded40008e825fda8005646b1fd52250f60a6eaa
  | 4, 5 => 0x12d84c7f3400174837fe6acf34f0bbdb5000b5367bfaa000bbd31ff5535512a207a54004df60bfcd000af05a7f5a000894107d540023c461fd68000880c5fd55c488017774a0012a054ff3400177862feab552250f6dd2a8223a263a6a0015cca17ed4002e20b5fe68005645f3fcd0002d2583f5a000000917ed43a43d80765940005d06ffad000052083faa
  | 4, 6 => 0x3683dff540000052cfe6800679088bcaee36b4bbdfa5000d7014ff54894d707b7994000980c3fd5000b07593f6a0013541ffeb4001ad098faa912926053735000000263faad5579e6abf2a6b83d8292d94004d5479fcd0e90f618796acf31444c3f2b67a28994f568005e7329ead6ccb3cbbcfa50014d0327ed40013197efda800282131f3559e5de462f6a
  | 4, 7 => 0xa2d144d73eaa001a787bfda80066d0b2fb2800b3d4d7faa000ea814cf340035535a7e94005e705dfcd0009ab20f74a6c011014cf34003660957e969a87b0899cd4d56c012bb9a001678d47ab5355b005ded68003ce0537cd0000000abf9a000c6d0cff540000041efe6b662ef0f6dd2800c80185fa5d55590569f4b355b0029ae68005c41d9fad0009d9357f9a
  | 4, 8 => 0x50803baca001128b2fa680002902b7d500089a477f5a0002203df7552d97797ebd68000c4041f5500041a3a7d6a0003744c775400220225fd68002ef285eb500060a01dfa5000f7c507f359b5b005d7d940031b44bfd500041a377faa0003503de7340025b0299e691282904b755000ac8b51f64000a2456fad400000560fea80051689bfcd000a92bc7faa
  | 4, 9 => 0x96cbbcbf6eb4002cf44efe68d707b088baa800a86895fa500135430ff340000035efe6b554d523afaa800a6a11379a0008dd07ff54000e697e74840011d065bad59e3283b7d6a46e8c856bf4a001069ae7d940017e05dfad0007bec17f9a0000006eff553548e83fed680011f0537b5000a6a263faa000d8030ff5400106829bea80056439afb08000ba0f7f6a
  | 4, 10 => 0x19031fed4002608ad7e54003360b3fb50002841ef96a000f7ca4feb40017491ded69ae2ef15bdd55c444a3a7c5a000d816a3cc8000588adfeaae259e5df7cd0002fc27ff6a00113403bf2a003550c47e97555640f6fd2800b52c93faa4f64748c7cd5aa8748987594004c1052fca80095001df957be89414dd348943d8077a940069b0527d28003280a6d6a
  | 4, 11 => 0x96cbbc3def34002c5994759400336089bad000d54425f650011448bfeb40008e83dfda8005dbb3cfca800b3c67fd6a0015903cff54c918f2257a94004b6231fad000000c0ffaa00158228ff3400220360fd6800451213fad000d540b9f95d54a088ebecb67ac59947d94003ec295fad000000187faa5de3a4226ab40011b820faa8002ef035fd55c444a6b9e55
  | 4, 12 => 0xac06b84c3eca00228864fd68006aa02afd2d9e3280a7d6a000895103d4200227859fd68000c0045fb500084e98ff9a0014582efeb55911287beaa8006cc23afb2b6008801d795000d6177ff551448e898ed688e918131db56aa0ba0a4f650016790cff55712b22f8be680030b0f7db522541a6b9f6544a8804c3d4a0000035afeab5507b0c8fb2800504263b6a
  | 4, 13 => 0x4aff5400192061fea800000a69fb50006b011379a0001ec30775400177815bea8001690537ad69b15a175f65b886b84c3eaa002f3dc1fe68005e744bf4d0000011af75ab3d354ca72b400296037fe6a3c11d00ebaa800ac8693f5a8a307912ed15aaa2897e7d57555e7b88fca800b16261fa500000003bf4a00112942f1a88e8ad12bdb50009aa8dff9a
  | 4, 14 => 0x15917c7f340027c05dfd6acf2ef1317d5000be1357f9a000570ad7eb41ec30829aea80017e053fb50004c6837baa000f5812ff34001129247994005600537d50000c811375a000b1056bec94d4bf07bbda992225089b4d0000bc0a6f6a00056c56feb40029a829feab5559e0527d28e913011355a0011441ffeb579ecf194f56800564795bcd60a052081fa5
  | 4, 15 => 0x1354b23eabaa83d8786e95c1aef2fd5b56aa5de461f655de3a43df2d4001ff909fd68000980c9fb5000880d3ff5ad3714456bf2ac1512829baa80030544bfd556415a0a6faa0001ec30ff540025b17e9d68000e902beb556435c0a5f65000c904c7f54001efb60fe680045144bfcd56f5de476b6a2fc2b43dded4002a4984fda800000a65fd50002b8263f5a
  | 5, 0 => 0xb8945a6aef155905687baea8002f323bfb500000176df95000d8177ff555251297ebda88e8980f7db559e6c0bbefaa9ab3043dbf2a000000fcdd687489800eeb28005f0477f5ad543a43db2cabbc44073de68000000c1fd53602fc2b6f6aba1710d73eaa00228a0dfe6b340ad0b2fb28005a8a657540008348efed4000bf063fda8001ae06efaa800000023f9a
  | 5, 1 => 0x64889506f55400112969f96b553601d2eb280044a5fbf6a000002047eb4002609697d540011d1bbfb50009aa583f5a0019e48ebeca002e258b3e540020d0f7fd500048e897f6a0015604c7ed57126a8adde2800000830fcaaef35c2b5f6500135484f6b489493044d9680015c15bfad0007ce1efb9a6c03a403baca002cf4b6de6a8b4fb8a37cd2251d201dd65
  | 5, 2 => 0x1ba3503def359e5318987e960f225440f4a8001a01efb6a00162c222f2a001128077e940030502bfd5000b822c7eaa0000011bff55679b02efeea8bf11d0536950005de187faa0015bc3df6d40025b0aade6b3cd9e130fd280023a28bf6a000002e27f3400144898f5a80055d44bfb559e35c2b5f650002541efed43746a07bce6ae22252fd72d11d0f6193d2a
  | 5, 3 => 0xf611003a72a002b00077e96cf11d131db5000d54165f6500159058fd55a6c568293e966acc144afca8003282c7d6a000894447d540007787bfdaacf04400ebcad9e5de056faa000001efff3400000360fea9128e90f7c356aa1300fdf650000000d7f54000003327d944c07b0c3d550006b8257baa0011e230eeb4895100987e975559e0f6fd2d9e5de652f6a
  | 5, 4 => 0x5087a7ad40027dcd5be6a6ab60285dad000a2cba7b9a000000257f557108e898ed6800095053fd569b6b82b5fa5000be0d0feb5aa8148223d94003d30537ad0008a2b03e5ad541ec14b74a00112815fea8003365c5fb56aab881edb950011e03df6b5aa8bf0ad3d94006400f6fd280006e0d3f5a001711607eb4002cf07beea800000041fd5000000fa3f5a
  | 5, 5 => 0x6c05083df2d52d97791dcd68004b644bfcd00046e3a7d6a0019b4222eab710d70ad7d575505d088baaeaaa6a1edba58f08948eecb40003d878fea8002ef12bfd50001101e3faa000bbc117ed40009307beda80004404bbcd0006c098ffaa0004f856fad400000533feab5faef230fb2dc49aabe338a00089458ff5400285b607e54005490bbfb50005e601dfa5
  | 5, 6 => 0xb3cbbc2eded4003551267d97555646c0f52eaaac80a4fa5b3cbbc14df540029a878fea8002370f7dd50006b811379a5de5f83dded4002cf095fea8d70ad0527b2eaa9aad81f9500114582ff35aa9128ad7e940058b0f6dd280046e263faa000000a57eb4001ad0e9f5a80045104ffcd000cf2bbdfa50011e0197eb5a6d1b8ad7e94002f80f9fcd000ac8082faa
  | 5, 7 => 0xd54fb03dbf2a0026ab5cee69ef9ae052faaeaa8a21edb950008941ffed5aa9129267994002630c3f550004121eff6ad542b43dbf4a0026aa63fe68002f800efca800a92bbffaa000894c57cd400000038fe6800549a86fd2800aba11375a1881ec14d75400059010fe68006aa8f0baa80039a1edf61000000c07ed4260220299e68005c1329fb50e9052082d6a
  | 5, 8 => 0xd8112ff54d804c07bfaa80045a053fcd0006c0097faa000001ff7eb40017c1ae7d55b032444bdd50000005e7d5a00137defff348941481abaa97797e0893ad000b3c223faab3d14577df353564197edd28000001b7fd5000a2c573f5aac82b42eded40017787bfeaa8b4d523bdad00018811379a001aa9413ccbaaacf4d56e5400549131fd545135c1edb55
  | 5, 9 => 0xd80ae7eb4003550b27a5755360052fd280044a2b7faa0011e053eeb4001a783feda86e87b00edd29ae0f61113559aad8112f735aaacf3607e96b21ae0f6fb280018826bfaa00042414ded44744c044cd69129ae130f32800000c93faab3c6b8222eabaa9922257e959b1260bbe950004400a5fa50004740afed48947487be5a8000005e3fd500005c0a6f9a
  | 5, 10 => 0xb893543def14d804c044da6800225433fd50001301effaab3cbbc3dd754000778adfdaab222515b7550007541ef39a0015602eded40008c044dd680054983dfcd4d56c05fbb5a000d70d73eca0016a07b6d917791d15bdb5000a6a2b7faa648894d73eca002cf014fdaacf2ef0899cd00088c2b779a44a2b403bd4ad806e84afaaa289ae06efaaeaa6c0d61fa5
  | 5, 11 => 0x145a85bf2a002ae829fda80005d039fb50006b4897eaa0f61e003b74a001b003ffda8005c1b66fd2800000c6ffaa000c1577df5400056878fea80044f0537cd4d544a477a5a000d80b4feb4000004b6de2a3c46123bbad0007d81e3f9a0012d977ef14f7c148073e56cf58b0bafb280089e1eff9ad544741fbeca001ae0adfea80059e231fb5000b3ccdbf6a
  | 5, 12 => 0xd54bbc4abf4a8951005d7d94002ef07bfb5000432313faa0011004c7eb59e48e8986d9400000c80fd2800b3c573f5a44a474226cb5679778076e947487b0f1cb50000f60a6faad3689456bf4a000000b0fda80067944afd2aef23a0a6b6ab881ec3c5734d8074829b5a800282123fb500087c2b775a000d8084fed5712b2029be6a6ab606b1dcd000a2c6b9f55
  | 5, 13 => 0xac82b42cded4000001ae7d94004405cdfad0009be0a6f9a00031012ff54000a1098fda8002ef1df7b56799aa261f954c68943df5559e44c07b6e940035c131dd500096c1ef39a0001ec0d7f540028fc83fd68004b612bfcd59eb160a4fa50001e003bf4a00228a207e54003e80f7dad59eb16895ea5000000ca7a540004c088fea80059e982fca80089e263f9a
  | 5, 14 => 0x1678177f35354bf169f46ab009812b7d50002941eff5ad542604abf4a0018291ffda8005650f7fd5000000193f6ab883a414dab4002cf088bea800564a6bfd55c47065faf5a0008944aff55aa8568597d940059e881fad4d5982261f950006b858becb67977888beaaf3cd516bf4d000b9e263f9a001aa912bf4a0000043afd68003df189fcd0003420a6f5a
  | 5, 15 => 0x6c08944c755400160098fda8003df60b7cd0006c0b51f64000508226eb4002e0a25fea8005c40f5fcd0002fc397f6a44a6b856becb590d707b6d97554d523adaa9ae0880a4755000734149ec2002f8516fe68000780c1fd522541a263aaa00113c74fab400000073de68001ae12afb2800d98461f65001a6ee23f2a002cf4b6ee680044f053fcd00083c477f5a
  | 6, 0 => 0xd8814ff54002e218abd680056444bf550006b8897eaa00004007ff340025407bfe6ab207b00edd28001882b7faa000b504c3ec80028044dfe697797e0537b547823a26375ab3d2d977ef340008e859f4a94111d131db541e44a1efa9a000834bf7ed567ab22efbeab52d9e162fd291d212263b6a000894ca78d4002cf0bcfeab5517e052fb280018806beaa
  | 6, 1 => 0xd801bff3489506898eeab5511d15afb2800ba02cbe9a0013e2207eb4003551a17d56b011d131db500067a5fbf6a6c06b8149eca895100ad7e966a9692c8faa8000f612bfaa001aa906bf4abbd128e9f1a8003df021bc50006b84fbf6a000d3c4c76d400177963fd6ab23aa15b3cd0000010fbf5a0000005afd345f88e807749400360315fb50004c61efbaa
  | 6, 2 => 0x135414ff34d80a1098e5a8002ef39afb0eaaba1711f95000003303eca002e2194f56a6a91d00edaa8007545fb75a00179d7c77342b4220299e68002ef0c9fb55e79aa6a3d5a00031056df540035faef7d97554400bafaa8009aa08bf5a000fb177ff35aa8bf0445d5400564891fcd000b8a1efb9ad55591d52f2b11856895de6b662ef1d2eb28008d65fb75a
  | 6, 3 => 0x120d757eb4000002fffe68006aa0f6fd28005f0897e9ab3d62cbf3eca000002f2fda8005aeabbfb500011011379a0000004bff35590d70987d9400360041fd500002003bf5a0015240d7f5400030860fea8005c4a6bfcd0001621effaa0015903c7f55591d507bce6b55225130fd28009aa0aff9ab3d62c8ebecad81129ae7d940018a131fb500060a1e3faa
  | 6, 4 => 0x9ab13c56ef1400090029bda931a0d131dd51ae15a0a5f6500120c03beaa8948e8077996e23df053bc536044a263baa0017417cff3400055829be6800358285fb55d0ac82b6f9a0000003c7f5400112810fa68220290453ad0008b61eff9a00142e6abf2a0026a942f5680055d0b37b5000000f3bf9a0007044c3ec20004c829fea80033d0b3fb500096c2abf9a
  | 6, 5 => 0x19b6203eab712b2010be680059e755bcd6cc8a2bbdf95d36bbc56bf4a00084907fda8000004d5fd541e44a881f955de6b84abeca0002e815fda800358131fd500069a167f6a000b8512ff3552512a207e96cf58b15afd28980f611339a001b30222f2b9b43d85d7d94004d5095fcd0e91880a6d6a0007348eba4200228b6efd68005c4adffad0000f6183faa
  | 6, 6 => 0x1580d73eca00000225fea80022505df4d56475426379a0016784c7f540029aaeffeaa6aa2541bdcd0009aa31bf9a00179eb27f340026a8b5fa683d84400ebca800ac810f78a000000c3fed55908e8adbda80000060bfd5000b9c177f5a44a1ec14d5556787487be5ab55225052f52800aded83f6a001aa90cbf4a002c58b17e94000ad0f7fd56aa9aa0b9f95
  | 6, 7 => 0x2603c7f55712cf07bae680000005bfcd0002301efb6a0010e84c6eb4003555167e540056f02dfb50009aa377f9a001710067f340004c03dfda800000a3ffad000d55135f95001144ca7eb40008485df4aacf2ef1637d50000000bff9ab3d62c4c3f4a002e22f3fe6800305045fb55c444a1efa9a001590d0feb4001c1829fda800000609fb50000010f3f5a
  | 6, 8 => 0xb836cecf3f4a00371aef7e940059e69ffb500096c26379ad362b43db74a0004a83ffda9ad2ef35cfb29ae1301edb650000007a7ed40017c097fe6800564329fb5000000b8bf6a9aad8055f735712cf2efae680000067bfb500000098ffaa0014cc30ff54002c52e9fe6ae21ae164faadc40f60a6b9a00113db07f340017c07bfe680059e1dffb5000aba2b7f6a
  | 6, 9 => 0x6b8a13a4a000003e7fe68000009f1fad000d54e0df65b3cb30ca7ad400220336fd6800142089aad0000000f7f6a0006b8083eaa0003d859edab3cb60130f52800ac8313eaa001678627f540026a8effd680044f23bfad000000343f6a0008644c7f54001ef8077e563c45123bba522524c177c2a00104106ff340034dd9e7e94004830b3fad0005e4177f6a
  | 6, 10 => 0x4e7ed40010c87bfea91292600ef3280069a5fbb6a00167a41feb4002e2022fd68002250f1f55000d540ddf95b3d35474f2b5aa9128293a94003030537d50002fc043f5a2fc46056ded400228ac0fd691289800ef5280005c0a7f9a6c026003bd4b4d47487be5a800360157f4d2254401edaa50011848efeb4d81779ae7d96e25649ab3c50009060c7f5a
  | 6, 11 => 0xfb014ff340029ac51fe680009804bfd500044a85ff9a00113474fab4d80d70297d96e217e0537ad00044a613e6a001aa8103f4a001740adfe68005c4041fcd000000267faab3d62d12bf4a002cf2c0fda8000c400efd2800b52897eaa23a17414da540011295cfd6912a200f6dd2800000583f5a0000a413df34001778ddfea80000013ffb50001880a7faa
  | 6, 12 => 0x2543dff553547487be568000ad0c1fd5000b3c2d7f9a00000015ff34001168b1feab4dd6415a7d280089a0a6f9a000bbc58ff557117c1ae7d55ad2ef23bdb5000ac8067faa000002e0ff540022882afe68003aa053bcd6cc5de895fa5000b003dfed4000148077e940041e5dffcd0009aa097f9a000474327a54002e202ede280056fac97b50880f60a6baa
  | 6, 13 => 0x11e1417eb5aa84c05d7d940003f0537b5000ac006ffaabcf710d47ab4000005b37e94000e904beb5000bcf62df950010b59b7eb4002b23ecfe6800549053fd54d515a2afe9aade4744c76d4d8074898f1a800564a937d5000000d77f9a000894d73ecb5be3c11ddd6800000821bcd5c444a0a6e9a00171004ff35591d5360de68005c4ac17cd00066c0a7f6a
  | 6, 14 => 0x15908c7ed40004c097fe68005c15dffd5000b8887bf9a9aa47455f6b40019b0077d940000009bfd500000016ff5a001354c57eb4000003fffd680000050dfb5000d7e5f9f650017428b7f34000568abfa6b552c02fcfb28006c03d3f6a00105112ff34002e255dbd6acf5350f77d5000a2c2b7f9a000be0087f355911b8adbeaa3c22523bbad2c02fc477d2a
  | 6, 15 => 0xb8367977df5400228b83fd68001ae0f6fb280044a48bf6a001b3177bf480025b0075e54bf11d15be9500059c687f5a5de89414dd54001b00abfe6b4d8ad0b2fb2dc4aba176f5ab3c6b80abeca003340597d940018a233fb5000b3c6a3f5a00030414df5567ab23aade68003f2111fcd0002b2263f5a0000007d7ed40001101efda8005d00f7fcd0009062b7f5a
  | 7, 0 => 0xac80a4039f4a002b2237feaab21ae0527b2800000979fa500065014fed4001f605dfd6a6acc1052fca800810897f5a0014d4bf7ed5aa9b01427597550e9052eb2800a092db79a0012d9ad6f3400179829fea8001420f7fb50000001e7faa00162c3dbf4a89414820baa8004465dfbcd4d523a427b5a001756b7feb4001ac0e9f5a80010907ffb544823a263b5a
  | 7, 1 => 0x44a2b43df55400000535fea80038315bfb52ef512257d6a87c2b42ceeb4002cf0ddfea91287b0f1d55000880bbff5a0017c1b07f340007787bedaacf4d544bd4d000b3c2aff9ad98bbc222f2a0018101afea80048a39afa880069e0a6f6ad556782ebeca001efbd87e54005c50f7fcd3600f611339a0006504c7ad40025b088fe68000009bffcd6aa44a1edea5
  | 7, 2 => 0x15741ffed5a6c568445e540000069bfb52254401edfa5001591417cd40011b859fdab5505d07efb28007d801df95000002447eb567a3c11ddd68005f08a3fcd000a6a1e2faa0000020a7f3489474898f1a8003df44bfcd59e6c0d62faa001a6c4abf4b35414825ae6800435131fb54d544a837a9ad551444c3f2bb317787b7e94004b615bfcd0005e61efbaa
  | 7, 3 => 0x15923c7eb45f8148073d940048323be8d00005207af6a0002ac3df735590568077a94006aa8f0faa800bce477f5a001710ca5ab4d34bf059eda80035c131fd500023a1eff6a2fc2b4039eca002f3b60fe680002200efb2800000f2bf9a000864917ed4002b02effeaa3c11d065bad43e0ba16775a001aa8253f4ad8112942f1ab5559e5de7d280000087bf9a
  | 7, 4 => 0x3285f88efa55712b20073e540056412bfd54d56c0263b9aac83a456dad579eedd9e7e56cf2ef12b7d50008a2c1bf9ab89356546f157126a8abde280007b045db504405201c7950000011e7f357125b2efde2b552250baf328004c6263faaba1590d73eaa0026a895fe6ab20ad0f7d55000d55705fa50012d9ad7f355908e898eda977a252fd7b500089a5faf5a
  | 7, 5 => 0x1b3056bf4a00371b5a7e94005008a3fcd4d5156177e5aac83a4226ab40017c11afd68005d044bf4d000000693f5a0013e1a7feb4000000b5fe680043a0bbfad0008f089765a001590107f540026a8f0fd680045169ffad000b3c08bf6a00145977ff34002e2109fd68004d5055fcd59eb160a5fa5000d89b07f54002e2dc4fe680000015bfd50002fc222f6a
  | 7, 6 => 0x1705b07f5400241b83fd68000db0f7fd500044a837eaa0015be28feb40023711d7d540066d0f6db280046e4aff6a001b32e23f2baa9828293e940019415bfb517e05208ad2aac8ea82eeeb5aa84c0293e961d09807fbad0009503a7d5a000002236f34002e801afe680069b46efd2800950897e9a6c00a4039f4a0003d815eea96017e15b7b54b65de89769a
  | 7, 7 => 0x44a8802ebcca3a4220299568002c0121fb50005e60a6faa0017105dff35079129ae7d54002c0089bad5c4ac8d82f9a44a6b83db6ca00022029de68004786c1fad305052097baa00120c547eb40022d451fe68004a80537cd000d552d9f95b3d62d77b74a00177969fd680005d0b7fad0005deb03f6a001aaa203eaad80a1029b5a800000a07fcd00035c0a5f65
  | 7, 8 => 0x60a47414f6d535660b606e56e20e900eeaacd52fc47791a001355417eb4001920adfea80023715bfd50000b20a7f6ad54894222d2b1e17791ddd69129260f7d350002841efb6a0015902cfed4002a4a0dfeab6635a5defd280069e167f6a000d8030f754002b235cfea80035a09bfd54d56c06b9b5500114404ff35aaae22257a540059e02bfd50008a20d3f5a
  | 7, 9 => 0x834226f34a2456895f5aa8b4d535cfaa800b8206bfaab8967912dd340006e87bfea9128440533cd6aa9aabbdf95000d603dff540004c01afea8005cba93fcd000a540bbf9a0011e01feeb40005682efe6800000c00fd28005049e7f6a00050814dad40002e85afda80031444bfd5000b8862bf5a0005f83dfed40004c029feab5559e162fd28008a2257f9a
  | 7, 10 => 0x1524bf7ed4000bf0ddfda80044823bdad4785de477b5acf2d804c374a00123a25f9a99222523bd35000b52897faa00000014df54000a10adf5aa3c11d1319ad00083c5fbf5a000bcc3dff55a6d128ad7a94000e91bbeb50006c012bfaa00179d77ff35710d707b6d56b2225440fd280088c26379a000d8179f7540006e861faa800000629fd5000284263b6a
  | 7, 11 => 0x1880a4107d54000000e9f5a91287b0899cd3051d20a6d6a0007348dbec20002e820fda8004d51bbdcd4d544a3a7c5a001aa86ebf4a000ca00775940018a00efb2c838a25fb74ad54d6977bf4b3551291ded6b553600527d2800b3cee379a0011442cfeb40016a0297d9000000847fcd000a2c2afe9a00179c047f340016a08f7d9000549041fd507b05208ab6a
  | 7, 12 => 0x83c89403bd2a0022695afd68004d544bfcd5e7b3c6b9f55cf2d804c3f4a002b23cafe680054944bf5500096c47775a000e0d77ded40011b895fea912a201d2e32800c01679fa50001e02efed400228ad47d50000b20f7dcd0009ab2b3f9aac86b856beca002b02efbea80043e2fdbad0005de652f6a000d801777357111297ebd6b36c400bafaa87b0ba0a6b6a
  | 7, 13 => 0xac83a414dad400084829fdaae22c02fd7ad000b88f7f78a0002b40d7d5400022022dd6800000accfb2ecc5de475b65001a6c74baca0025b029de680066d130fb2eaa15a1117950012a0b07eb4002240077e540002904ffcd000001757f5a0016796a3ec800000219fea8000290437b50002300f7f6a000894627d54001ad358fea8004b62fdbad00000017ff6a
  | 7, 14 => 0x5de5f877ded53566087b6e54002ef440fd2800b82d63faa0004743df6d5706cf19ff5a80035c0f7fd50006c4313faa000f7c8efeb4001a7aeffda8000b10bbfb50005f05fbf5a0017044c7f54002a0a0dfea8003241d3eb50000017c3f9a000cc82ebecb79e6ab60ee688e85d00ee928000004aff6a00000076fed400000026fea8002ef041fd502904401cf65
  | 7, 15 => 0xd540a4113eca001b02f3feab555640f6dd2800648477f6a0000034c3f2b9b51285d7d948e89812bdb5000b88652f5a000498226eb40036607b6e94006cc2fcfb28005e61fffaa001704a17ed400000126fda80060a0527d2d605de262faa00030014ded400000578fd6a289ae15afaaeaab82d81fa544a3a43df8d400192044de68002820f7fb500015a2aff9a
  | 8, 0 => 0xd362b44abf4a00241918fd6800360163fd527b2fc463e6a6c0895103d4a002e85c1fe6800679052fd2800188083faa0002c82efeb40028b179fd68000001cbfb5000ac8653d6a00145a547f3489474829b5a8002ef0d3fb54510f60a6b9a00022041bf4a000003a1fda8003ec0c3fcd2ef2fc2b6f6a001710627f3400177909fda8005640f7fd500000111bf9a
  | 8, 1 => 0x44a1ec14f554001b0029fea8005351d3eb50006b801dfa5b8889403bd2a002cf061fea80056f0537b50006c0143faa000834937ed400177825eea8003aa131bcd0006c0897eaa000174177eb40028b037fe6ab7d6423b7b5000a6a177f6a0003a44afad4002b0029fea800564959fcd000b3c427f6a000be08ef6b4002289a4fd6800000137fd5000ba0bcff9a
  | 8, 2 => 0x1458157f35712b20b2fa68002ef05fbcd56f23a462f6aac8ea8bf6eb400056829beab5554944afd280096c89779ad5567856bf4a002e22c0bd6a6a9690bbe8d00000041ff6ad365f8569eca00181829fea800142279eb56aab89678f95000ba474fab4d80a107bf5ab3c8980f6fd2b602fc50bd2a0015901ffed4001828adfea800187131fb54b6950bbf78a
  | 8, 3 => 0x2fc4743df255aa8220291e56e259e2fd7ad000d5513df95d555bc8ebecbb46b22f37e940003f053fb5000580a5775a0019a056becbaa9128293e940022522bfb50004522cbf9a0017563c6eb57117797ebd6800029051fcd0004c63a7d6ad553543db72a0026abecde2b535c4164fca800648837baa0013b112ff35b325b2ef7e540026307ffb5000880167f5a
  | 8, 4 => 0x17106eff34001f61ae7d540017e21dfb500079406bf9a001aa858bf4a0025b225da6acf19415beb50000009efe6a00000044ff34fb03d829ae680023215afd28000f0187faa2fc1ec03b6ca00011020bda80005907bfb50005de653b6a2fc1ec14d6d5aa9129267d94002ef2b9fad0005d245ff5a000002a0ff540023c0299d680035a089bcd00089a1efb9a
  | 8, 5 => 0x8f11b88eaeaa002b24b6fe6ae259e00e7ca8009aa097b9ad554d43dbf4a2603d8076e96289ae130faab6035c261f650005f8085eb4000ca015f5a800560131fd56aa0f61113950ba11003aeaa00235918dd680035a231fb50007d01eff5ad544748c3eca0005707beea80022529ffad4d59820a4f959aa89403bd2a000c5029bda8000e90c3eb50000019d9fa5
  | 8, 6 => 0x71ff54d819204aeea83d86400edb280087c177f5ad545f88eba4a000002e6fd680011d111fb56aa0f61e1fa50880a403af2a002c5d647e96e0d6415b7d50000f601dfa50011460f6f15710bf118bd680011d163fb50ad05201cfa5000894257d54002e8098fe68004d596dbc500006e0dbf9a0001742b7ed4002b2302fea800564982fca800ba0ba7f9a
  | 8, 7 => 0x8940afd540006e85dfda8000c40f7dd50009823a5d55001592b07f540019b07beda8d70ad12afb2800aa0263faa0002c814ff352d977918dd6a3597e231bad6aa5de3a5d6500050803beca0036f3587e9577a8223bdb500000011bf6a9aa4741776b57126a8075e140045189dfcd0008b4f7ff9a001aa9923f4a000004ecfe680012023bfb500070611375a
  | 8, 8 => 0x46056fed40002c844dd68005c40f9fcd6aa60a0a5fa50000a40d7f54002ba95cfd6800478231fad0003283b7f6a0017c2cf7f3400131844de680028244bf350008900ebf9a44a8808ebeca002b2119fda80043a23bfad32444a477b6a001870173f2a0010c85dfda8000dd089bcd4b65de89779ab836cdb03f4a00056861fea80022024cfb2800b3d1e375a
  | 8, 9 => 0x6c04744c76d4000ca0b1fda8000000bdfb55c49aa04378a6c0bbc8ef6d40011011d7d9400000a24fca47823a42775a001706b27f559b42e8293d975545123afaa8005041efb6a0005088efa55aa9b007b7e9400000513eb566d0ba0fdf65b3d35577df3400182029fda8000ad0457b56aa130111795d5571177bf2a00244194f5682202904b3cd0000f61dff9a
  | 8, 10 => 0x12808efeb40003d825eea800000d4cfca8004c6187faa000895103f4200213898fe6800360329eb5000b886a3d5a000c1412ff548950c829baa91287b0c9d35000b17145f950013545aff34003550957e9628aef23bdad6aa44a865ea5b8967ac5bf2a000848a2fda80033624de9556444a3a7c6a0015906eff55591b01ae7d940059e39afb0800a64d83faa
  | 8, 11 => 0xd6856ff540003d879eea8000a0053fcd000624897f6a00114430ff34001b035dfe6ae259e3296ad00023a45ff5a5045f88efa54000e68297d8400336664fb2800baa477f5a000d7058ff540008e861eda8004d541bfcd00044a177e6a001aa912bd4b67ac5aef7e94004d5881ba56aab881edf9500179c2efeb4000bf020fdaaf3cd535cfaa800ba00a6f9a
  | 8, 12 => 0x14d66aff3400166194f5a80066d07efb28001ba187baa00026814df54001a791de4a80044612bbcd0006c01effaa0019b5a7beca002f397efd6800000959fcd00096cd83f9a0008949bfcd567a6a91ded680041e131fcd6aab3c5f9f650017111bff34000d70157d94005db9aafcaecc5de461f65ac91e08eeeb40026ab83fd680059e06ffcd0001300bbf9a
  | 8, 13 => 0x19e474baca00000039fe68000880e7bcd000b3d577f6a0002b83dff55678ca07be5a80055d66dfb55642fc2b6f6a000c902efed4000000b1fea80017e285e95000000033f9a000d342efed40000052afe68004b62fd7ad00023a41ff6a0012d912fd340024187bed68004d56b5fcd000000063f6a00170579ff54002e2095fe680056f2fde95225440835fa5
  | 8, 14 => 0xa9289474f8d40035534f7d9474844053aad00069e01df65001a6c4c3f4a000000eb7d840009803ffd500060a0a6faa00000179ff540025b2f8de2a5b2ef2fd3ad00069e2b7f6ab3d590d73ecbaa977a257e94004d50f7fcd564504477e6a0019e6b23f4abbcbf059bda98282900e7d280046e0a7faa0006503dfed400000044de680055d00efb2800a92d83faa
  | 8, 15 => 0xb895908edeb40a4100073e9400564035fd50006b4257faa44a498923eca002a4a19faa80059e8f1fad000ac9217f5a00037435fed4002f38e9f568002f844bfcd59e5de5fab6a00047455feb400177a7bfdaae202900e7ca8008a2313f9a0014d4bf5ed4000c50adfda81482500e7d2eaa8a3135f9500017c2efed4003550b27e54005d006ffcd0004c6979fa5
  | 9, 0 => 0x158c55ff35aaa6a8ab7e573685d0b2fb280000083ffaab8367ac5bf4a00112994f5a9128e9053635000b3d2a3f9aa92894bf5cd40004c064edab5511d052fb28006b4bcffaa001b3228bf2b7563c11ddd6800483053fad000000d33f6a0019b4149eca002e2015be6b3685d052fb2800a6b357b9a0006283df6d4000006bf7d94004d5329ead00035c311f65
  | 9, 1 => 0x1d22b414dad4000748abf56a28ae923bdad0000004f3f6ad54d8056bf4a00000229fe680011d0c3fb500016201dfa5000001747f34003662257a94003830f7fb56aaac8895ea50005f84e7ed4c911287beaaae25640f77cd2251880a6eaa0008946efd54002a487bfea83d82902b5d500000007bf6a000d7c597f35a6e6a8ad7e54001090c9e950e908801d555
  | 9, 2 => 0x650c6beca0003d877ee6b552250bafb28001d22cbd5a001020937eb4894d70293d9400360035fd500063c895ea50009ecbf7ed400030829bea80053502bfd56aaac0261fa5000bbc9efed4003660887e94000880537d500015a0dff9a0006b8593eabaa83d8646d94005c10537d54b65de58f75ab3d62c58bf4b591d5029de680043c0bbfad0000010b7f5a
  | 9, 3 => 0xd3647456beca00000052fda80007b0c3dd5000bcf2a3f9a00068456feb40003085dfda80013e15bfb50000002a3f5a000d8058fd54002e859efe6800225189fd55649aa6b9f551ba1ec30f55400000035fe68003ec131fcd00060a097baa0002600aff54002540adbe680034f285e950009aad73f9ab8959112df345f8778adbda8004d539afa88006c05e7d5a
  | 9, 4 => 0x1a6c2cbeca0020f0077e56e256444b74d17e0f611335a44a6b8149cca002b2358bea8003582fdfb500000031bf9a001679f67f340028b0e9f5680035a0f7fd500089ebbff9a9aa47414d6b4002cf07bfea800000ae7fb50006b4bbffaab886b8083eab678ca07bf5aacf53502b7d5000052082faa7d88943df534002b7cd5ed68005d02b9fad000001143f9a
  | 9, 5 => 0x8d6bbc8c6eb4d81ac17ebda8004514c7fcd00089ad83f9a00159179ff5489456829baa8003aa0f7bcd000b83147f9a001710d27eb4001f6064ed6a6a9ae0527aad645de477b6a6c03743df5540013797efda8000c1053fd50005de0bff9ab3d62d779f4b591128077a965b2ef23bdad000ac8867eaa00046014fed4000b4829fd680035c5dffd5000b163a5d65
  | 9, 6 => 0x1214c57eb40003c029bea80044d131fcd000cf3711f9500145a7dff340019b330fda80027b231f350001562a7f9a8a26b8149eaa002a48e9f5a80059e0c9fb5000cf25f9f6500031014df55aaa8b4d57e54006680bafb280050c5fbf6ab3cbbd12f554001778c4fea8004a22fdfad000b82897eaa0008947cfcd4002cf078eeaacf2ef35cfb28008a20dbf9a
  | 9, 7 => 0x1354107f3400062098fea8005601d3eb56aa6c05f9f65b89590595d35aa9128ad7a94003606b1fd559e44a6b9f65000000317f5567a44194f56ab218a23be956aa8a21edf95580a54bf6eb4003552827d94006aa66cfb280005207bf6aac8ea856ef34001bd97e7d9400111213fb50001a0193f6a001aa9ac3f4a0005683dfda8002e90537cd000742d83f6a
  | 9, 8 => 0x1a9458bf4b120d70987d565b4515dfbc500068e177f6ad5559112bf4a002aec51fd680009b131fd5000b8898ff9ad55711b03f2ba6eb20ad7a9400000c14fd2800b825fbf6a00107a0c3f2a0007789cfda80041e0f7fcd000000897eaaac83a43df2d4002a0a25fea8005602fdfb5000000a5775ad542b414bf4a0017497efd6a6a97e15b7ad000698bbff6a
  | 9, 9 => 0xfb1b077340028b029be68004d50b3fad6aa1ba1edfa50002303dfed55926a91ded680045b8a3fcd0000000f3f5a00152456ff55aa97791d7d940015c23be8d00088001df55001b32cf3f4b9b48e85d7494005c1095fd5000bce2b7f9ad55710bf3eaa894220299a6912a0d35cf3280044a427e6a00000078feb40021d05ddd680018a23be95000a2c1efb9a
  | 9, 10 => 0x135484feb4002b7aefeda800360231fb52ef23a01db65b885f88efa34002b0044de6b55263130fd2800982475f5500086456ff54002b2d64fea8004a835cfaa800d362b5fa40016782cfed4001ae17efda80069b2fcfb28003285fbd2a0005f8117a54000bf061fda8005c459dfad0009411e375a001592207eb40006e878feab5511d0f6fb2eaa5de111795
  | 9, 11 => 0x15803df7554125b2efde680000011efb20008a21dff9a00167a0f7f34000003d6fe6a3c11d14fbad0000f61ebb9aa92894d73eca0020f029fe6800564045fb52250f601daa5001354937eb40013d918fda80041044bfcd6aa1880a5fa5d540a4101f4a000003d87e540066d8a2faa8005de223faa5de8948ef4d5aa9b02ef7e940005f053fb50009aa057b9a
  | 9, 12 => 0x9784c3f4b14512829ba6acf2ef0535d55646c0d62faa0015803dff54002a487beeaab23aa315bad0002300fff6a6c089414dd540020b219fe699222500ef52d6435c629d2500179c55ff3400227895fe69c1b602fddb52252fc11365ad545f88c3eca001779a1fd68006aa754bca8000f612bbaa000e85c1fed4002e2219be68002d40f6fb20000c80a6f6a
  | 9, 13 => 0x6c06b84c3cca0001481ffea800451111fcd000ac8f7ff9ad557126aaf0a002e238afd6800000285e954d5982475b55d548943db54a00177994e5a80058b0527d2800ade897f6a6c08943df5540036607b7e96e25641657cd4d56c03a795ad5559056bd4b71112a19ba6b5559e328fb2d9e328635f6500047414fed40006d87beea8002c015bfb5000b3cd6bfaa
  | 9, 14 => 0x94912fed4002e5c1efe68000c40f7fd50008b6fb3f9a000000577f54002e0b58bea80002e059fad00089a0a7f9acdb3542ebeab7117c17ebd680056f329e955641d22b7c6a001a6c3db74bb32cf2ef6e96e256435c7aa8003422cbf5a001678c6beca0008e895edaab7d6623afb28004f8477f6a0000a412df550f8bf059dd6b5507b052fd28009aa2c7f9a
  | 9, 15 => 0xbbc087f34002cf169fd6ab24d5982fcadc42fc1eef5a0008942cfed4002b244fbe680020f15bfd5000b3c653d2a0010782efeb400228942f56b552250f6fd28004402b5fa50004988afed40018617efdab36d640bafb280023a087f6aac8ea979ef340023c0adfd6acf2ef35c7b28005a8895e64000a088c7ed4003552377e9400698156fca80069e263f6a
  | 10, 0 => 0xb895904c5f3400131953fdaae0d6433feb55643142b6f6a0012a0bf5eb40025b095de68005c439afa880031411375ab3d62c222f2b7117c11ded68003d8052fca8001560bbf9ab82d80cffad567a5b2efbe6ab222515b7d50006c067fd6a44a88014bd4a002b0225fea97791d053db5000b3c8b7faa00052414deb45f88e8eff4a912a0d1d3e35000b67679fa5
  | 10, 1 => 0x10d41ffed400112a0cfea992225440f528005d2177f5a0014f512fcd40019211deda80011821dfb5000188177f6a0002601bff34001b00ddfea9efbd80527ca80023a0bbf5ab3d354d73eaa00084898fda8005a9a93fd55645de6b9f65001740d27eb4002f39a1fd680035a44bfd52254322b6eaa00068414feb5710d70293d55129ae052f32eaab3c261fa5
  | 10, 2 => 0xb3d62c0abf4baa912a0d7e960f22505374d11d13001db6544a2b4226d34001b020dfea8002190537d5000001283f5a0015bc226eb4000001c87d8755098052fd2800001661fa17d83a43df2b40022405dfd680026a15bfd5000a17145f95000f7cd73eaa001b0064fda80007b0d7db5000d542adf950005f80afed5679778e9b5a80059e021fcd00082083779a
  | 10, 3 => 0xd543a4222aaa0018285dfdab662ef12afd2800000457f6acdacd82ebeca00090029fda8005357d9dcd6aaac82b5fa535c31014beca0026a87bee68d709812afb2cd523a2b7b5a0000010bff34000ca029bdaab7aef23b7b517e23a26392a0001ec0aff5400032061fda8003601dffb5000a55357f9a00008003bf4a000002c47d9000169131fad00024c48bf6a
  | 10, 4 => 0x824bf7ed40023c2effd68003d3045fad0000ba0f3f5a0014d43dff54001e7020fe6912a20052fd2a2505208ae6a001590a17ed4000ae117fd68002f144bf550004c6897eaa0003a4107ad40035541e7e540044f2b7fad4d59823a5d550019e6243f2a0011007b6e94004d52f3ead000a7a897f6aa92894d73cca0021f0adfd68d707b0f0fb28000f6107b9a
  | 10, 5 => 0x179c4c7f35711129ae7d57555648a2fcadc42fc262f5a0003100d7f54002b0263feaa28a25440fcae7944a261fa5001b30149f4a002b7cd5fd68005c46b9fcd000b77679fa4000fb112ff35678bf0adbda8bf0ef045e950008a2653d5a00167876fed4002e755dfd683d8610899cd5c1ac8eab79a0012d874fab55917797ebda8002e00537cd6aa44a865fa5
  | 10, 6 => 0xf4c14feb40008c098fdaae24d56c19c50002fc082f6ab3c894ca78d48dd12829baaacf19402beb500041a457f6ad55710083f2a0000005dfdaa6ab6023bdad0005deb9ff9a0003a40d7ad5590220075e54005d000efcac785de47735a000894ae7cb40008f829fdaacf58b0f6fd28002fc117f6a000b882efed4002b244dbe68005c4433fcd0000002abf9a
  | 10, 7 => 0x44a3a403b8cbaa9b00987a940007b0f5fcd0006b00a7faa8a28943df534002b2169fd68005045dffcd0000001ebf9a0017043dff54002e2225fe6b55360284fb28008800f3f5a000bc512ff540020f2207e540056623afb28000000bf79a1d22b403baca0025b17efd68000d00f7fb50003141eff6a0006848efa34002aeb60fdaacf2ef0f77d5000b822b7faa
  | 10, 8 => 0x167ab07f54bbc3d8076e94000ad153fcd5e7b3d62df95b3d62c74baca002bac51fd6b3c89807efb28005f05faf5a000c91103f4a00074810f5680035844bf55000d55525fa5000d819b7ed4000004fbfe6a2797e15b7ad000ba0043f9a5de5f83dd6d5b325b2ef5e540020d131dd50002b80a6f5a0013043db72a002e2478dd2ab22f315b7d500046e177f6a
  | 10, 9 => 0x1710327eb40000013ef5a80041e433fcd0000f6177f6ab883a43df2b4002e5a25fe68002251dff35000ac8042f9ab83355b077351447480775563c11d131dad2250ba01de650001ec0d775400228b58fe6b555c4164f4a8005a8ae9f640004748d7eb57126aa25da28002ef3296b5000ade427f6a0013ee28df346b8568445d56ac09807f7b50001ba35379a
  | 10, 10 => 0x1987ed5aaa6a8297e54004b623bdad000a2cd63f9a000c902577540017997efdaacf58b0f6dd2eaa5de2b5fa5d548948ebeca00174a25fe68005036c1fcd0005de8dffaa0001ec3c77554d43d878bea80011d095fb559e5de2b6faa0002c83dff34003662257e940048344bf2d0008902b7f9ab3c650c6baca0017784afea8000001e9eb5000ac00fff6a
  | 10, 11 => 0xb893548ee694bbc3d844ce687482900e6b28007d0193f5a00171058ff3400336b367d94004d5505dad000b3ca0bf6a0016b82efed4000fe84af5a8000b200efca80075406b79a001145ae7f3400112915f9a80058b6c0fd28005f02cbf9a000f7c3dff340028b11dfd680000087dbad2ef2fc47792a001679e07f3400000279fda9778e90536b500035c375f65
  | 10, 12 => 0x35c26014becb144d707b7d54004785dfbad00069e11375a0004603dfed40008e816fda800220432fd2de7b882d7e9aa6a1ec03b74a002b20effda8003ec44bf4d11d212193d2a0005f8917ed4001b0219feab3c898088bcacd57d80bb78a00114412ff340022687bfe6ab22f335cfb28005e6bbffaa23a0a4039eca00131a25fea800451073fcd0009825f9f55
  | 10, 13 => 0x5701bfeb4001129247d940025244bf355648a22b6f9a0000022d7f34894d70445d56cf360131dd5000906b03f5a0f61e02267340000036efd683d82900e7d280024c01df6500000170ff340026a8b2de2800516285fad0000005fbf6a00102112fcb400336d647d97554515d2fcab6044a6b9e650012a04c7f34000d08077d56e0bb86c1bcd000bcf45bf9a
  | 10, 14 => 0xd800aff54000006e37e94bf0ad0893ad000000a41f648a307912ef140017985dfda8000ad02bfd50002fc427d2a000d811bff54002e8029fe68001420537b500004a087f6a001168627f34002b2064fdaae24d50533c534d0ba167b6a001679ac5f5400224095fe6800360165fcd000982175f554c626030fd54c9112a0deea8005d5b89fad6aa46e2b5fa5
  | 10, 15 => 0xfa83dff340004a87beea80059e599fb50005dea27d6aac8894d73cca002ac05dfda800360581fb5000000c63faa0012d817ff3567ac5cd56e544c07b0c3f550008a20a7f9a000b003df6d4000001d17d840058b44af52800a6a056faaac82b43ddf54002e220dfe6912844053b4d4d52fc477d1a0004ac56fed40026a808fe6800583adffb5000b9f713f9a
  | 11, 0 => 0xd5489414bf4a0028544ffe68003600b3fb5000ae6d83f6a000d8174f7355905681abea8003580a1fd50005d2227f9a000f7c74fab4001b0126fda80003706bfcd0008900a6f9a0014e014ded40017c029be68003ec0537cd000b3d62dfa1000bbc3c5f540000019ff5ab5559e052fd28005de0dff9a00152512ff55354d707b7d54004a80f7dcd0009aab51f54
  | 11, 1 => 0x9bfed4000b48077d5400679130fd254944a0a6eaad5559014bf4a0033c8ad7e94005c46b1fcd6aa8a2bbdf9500005403bf4a002cf225fea8000b1131fd545189abbef9a5de6b83dbeca0023c07bcd68002ef106fd280044a06bfaa000c9177ff54894d70445954002e935cfaa80023a457f6a6c0bbcbf5ed4000002eafd68004485dffcd000742b03f6a
  | 11, 2 => 0x130512bd2a002b7aefbdab3687b0badb280023a0dff5ad5514512bd2a001779d17d840056f07ffb50000ba097f6a00173e247f348950c87beaa8006aa44afd211d0f6177d2a001b325b2f2a002b7aeffda800383329e950008d6463f5a00113d747f34002cf5987e8400564189fd5000906bbff5acf35904c3f4a0033b2ef7e940059e5d3fcd0008f0897e5a
  | 11, 3 => 0x9aad80a172b4c91129ae79940046b5dffad000ade263f6a0000008ffed4001c191df4a8000002c8faa8007be2b7f9ad5571074baaa0001001ffea800660130fb2e9bb882b5f95000d704aff540023c029fd6b550ad12afd28000000b3f5a000d8192775567a6aaefee68000ab00efca8006c05e7f5a9aad80d73eaa0004405dfda8000b10537d50005e63a7d6a
  | 11, 4 => 0xc9014df540033ccd57e540035a23bfb54b65de47775a0010b42efeb5a6db00ad7e975f97e230fb2eaaa2d145f950006502d7ad4002b287beea97791d0899ad0008a206bf9aa92894226d3400228af3fe6ab7aef23bdb500000096ffaaac935456df34002f387bee68002200f6fd28005de62bf6acf22602ebeca002b20abfe6ae0b6035cfb2aef35c0a4f65
  | 11, 5 => 0x48fed5712b20e9b568004bc5e7fcd000000d2bf6a00144a6abf2800112969fd6a6acc1950fca80069a167b6a82089506ed340014103ff9aacf0e9089aad000950477f5a0015beb33eca002ae859fda80021923bfb55c4b83592f9a00113c3df734002289cd7d472007b0c2fd2a250f6177a6a0000000dff54001ac142f5a8003df053fcd000b83357f9a
  | 11, 6 => 0xb3d35414d734002cf34feda80069b5defd2800ba05fbf5a0008343df754002f3815fe680009b0537d500000105bf9a5122604afad4001b02f8fe6800478231bad000000dd1f64d557117c3f2a0008e8fcdd6b050290407d28009d8c93f9a000ea979ef34e0d7797ebda91297e15b7350004782aff9a0012d814ff340003d83ffdab555166c0fca80023a247f6a
  | 11, 7 => 0x1711aeff35710bf0073d548e898053db500060a057baa00173a207eb40026a979fd69b02c02fdf35000000373faa0012d83df735aaacf0157e940002904bfd5000001403f9a0002c84c7d34002e0815feaa2887b00edca8004c6477f6a000894177f34000d70207d975502904a7d28e90f611355a000f7d707f34001b0305feaa6a9ae05cfaa8000010d7f6a
  | 11, 8 => 0x894917cd42b43d844ce6800564433fd5000580897f6ab836ceb23f4a002f39ae7d540041844af4a80044a877faab3ce0cca7a54002a49ae7d940054924dfb55166c05e7d5a23a1ec03b6ca002cf011fea80022041afd2800a2c897f9a000000adfeb48950c8077a94003a12fdfb556418806beaa001705d56f3400055829fe6ab222535cfb2800b88bfff9a
  | 11, 9 => 0x96cbbc446f34001c1b60fda80000021dfb50009aa65395a0017103c7f34002e20effd680043a07ffad00044a2afe9ab89354b4ee95355f607bce2b5535a5def52a25440499e6500008810fed400000558fdaae23df0533c55c4ac85faf5a0017c2e0ff34000b4858fd6800360649fd53050880a679a000d80e6bec20026a830fe6800000625fb53602fc477d2a
  | 11, 10 => 0xd55712b23f2a000005cbfe68006cc052fd2800d54bcdfa50005f83c7ed4001318adfeaab23aa44bbcd0c40880a679a0000000fff553551287bea68000880f7fd54d57d81ef78a000e0c2cfed400025044de68004d55f1bc526335c261f650000003fff55aa83d8617e962897e23be8d00069e14bf6a00000014ff54002c191dfda8003050f7fd500090714774a
  | 11, 11 => 0x6280d7ed40004605dfdaab23aa035bcd000b88057f9a000894447f54002b23aade6800000acbfd54d544a0a6e9a000000907ed40028fb83fd680044612bfcd000130167f6a001704cffad4174220299d6b4d8ad130fd2eaa83c895f950019e628bf2a00244194fd680067615afd28006c011bf6a00167a287f340023591ddd6800237433fd545135c0a5f55
  | 11, 12 => 0xd5567977bf4a00135098fea8001a11d9fad000d54f7df95000b5056bec8002e2229fe68003aa35cbaa800b97713f9a000e0c22fed4002b23b8de680031244bf35000ac8e1ff6ad5411014af2a0034d8445e540000059dfad00087447775a001121b07f34000848adfdaae25640bb7ad00088cbbff9a001144bcfab40019e8adfdab555c1ac8fd2d64754bbf79a
  | 11, 13 => 0xb83678ca7ad5aa88e8987d94006cc6c0fd28006b41efbaa0004602cfed40019b11df4a8002e923bfad6aa6c0129fa5b886b83dbeaa001ae05dfda8003240f7fd5000a2cba7f9a15a0a4107d55aaacf2257e940000029ffad00069a2b7f6a6b86b856becbaaa6aca87e57555c415afca89808801d795bcf76ee23f2a00241898fd69b0098053755000ade463f6a
  | 11, 14 => 0x171030ff340009305df4a8005f0bcffcd0000840a6f9a000cd81ffed4000a10f4fda80059e41bfd5000d54ba5f950005f8595eb4001f507bee68000004f9fb5000a2c0bbf9a0003bc2cfed40033417e7d94002ef0c9db53df1d20a6d5a00120db07eb40004c07beea800225329fb500023a083f6ab885f8085eb5354d70ad7d54004515cffcd00067a177f6a
  | 11, 15 => 0xea912ef35b32cf2ef7e94000e9111eb5000000d63faa0014d512fd54001f611dfd68000007d7fcd00060c0dff9a000424226eb4002a4a19bea8000d40f7bcd5c4ac82b6f9a0015bd12fcd5aa99b05d7d96cf1ae052fb2800034063f6a0011342efeb400141109fda8002e90f7fcd6aa89e2b5f950008942cfcd507a0c2257e54003830f7db56aa0f6175b65
  | 12, 0 => 0x9aad80b4f6b5aa87482935940035835cfb2eaa69e175f65648895103f4a0018291deda96017e15b73500023a313f6a00167a247f343743d844ce68000dc0f7fd507b0c80a6b6a0013b20f7f340004d829feaab23aa0f7bcd00069a2b7b6a5de89403bd4a002cf324fea97787b0f15d5000b3c023f9a9aad8177f734002e2becfe691291d0537355c4ac806af9a
  | 12, 1 => 0xd709f7ad53543d829ae68003df131fcd00046e1effaad557104c3f2a00112810fe6ab20ad12b7d5000706897e6a000c6112ff54000002327e95779ae130fb2800b3c1e3faa00179d7c7f34002e2305be680017e095fb500000116ff9a00088074bacabbc8e87bedaaae8ad0bb7b50006c03d3d6a000d8982ff540001481fbea80045a0537cd000b3d137f9a
  | 12, 2 => 0x3df755aaae84517e54000c4045fb556415a0a7eaa0008943df7540025b07bfe6800095111fd5000a72427f6a9ab3048ebeaa0018c2effea8002c044bf355c49aa5fb74a001a6c3dbf4a8950c844da6977a25440fd2800ac8d6bfaa000bbc3df755aaa6a8e97556f3cd59517cd5c4ac8bbef9a0003a4177ab5aa84c07b6e940056489ffcd000a6a187faa
  | 12, 3 => 0xac811014cf340025405dfd685687b00edd2cd56c02afa9ad5567a28bf2b355b00076e54005e700efca800001527faa000f5814df34002cf2f8fe6b3caef130fd2e79890261f950002c82dfeb545a85cd57e56a4d4344af52800b3d2daf9a000094107f5400000049fea8005640c3fd50005d20a7f9a001121b07734002cf4b6fe68004df9abfcd4b66b4bbf79a
  | 12, 4 => 0x44a4742ef854001ef825fe68004b60537cd0000016bbf6a001678a17ed4002b00adbea8006aa6b4f52a2541a11369a001740d0feb4260148073e940051f9abfad47823a0a775a35c1ec14b6ca002b20b2be68005c4951bc5000000477f6a0006500afed4001129cd7d84001ae0f0fb2b0535c0a5f6500107912ff3567a6aca8ae69779ae110fb2800d4b679fa5
  | 12, 5 => 0xc5112fd54002269ae7d54002ef4d5fd5000d37355f950002ac2efeb400182899fea800000097fd55c1ac8ee379a00162cbf3eca00181820fea8bf0ad1317b52ef5805faf6ab8967ab25f3507a0c2257a54000001dbeb5000b16bbdfa5b3cc1414f754001b01a1fd680002503ffd54d544a6b9f5500159084fed4002cf0adfea80041e29ffad000001357f9a
  | 12, 6 => 0x14d4327ed40004c022fdab555c4052fcacd535c2adf5596cbbc14cf340028535cfe6acf2ef0893cd6aa648895ea52fc47484fa5545a28979f56acf58b328eb28009aa50bf5a5de4742ef255aaae0d9e7e94003ec0f7fcd59e60a0a6baab3d355b077340003c063fda80045146ffcd00082089769a0004744476d5aa82e8597d94004f89abfad000b88be7f9a
  | 12, 7 => 0x110056feb59b42e8445d540051644bf4d0000013f7f9a000d608efed4003551427d94002820537b50006b401dfa5001145927f340004607bedab5517e0b2fb2800001562f6a00000060ff54000308077e97662ef110fd280096c46375a0008dc226f340005681afea8002ef433fd5000a08d6bf9ad54310149f4a0023c46e7d540050a9abfcd000d540a5fa5
  | 12, 8 => 0x1aa80d3f4a00030844de680066dabafb2800830895f950880a4104f3400000504fe6800220130fd2eaa7065f9f65000c903df7540000044efe6800000d54fd2dc1ac86b9f650017068b7f34001f1360fe68001ae328e92800ac82cbf9a00158058ff54bbc220299e680035815bfd50002d2591f550009e48efed4895102197a94000db15bfd56aa2fc3bdf65
  | 12, 9 => 0x19e4149f4a0035556f7d96f3dc42fd7ad000bcf2a2f9ab893557c6f15aa8148257e940044844bf4d000b5d67bf6a001b46b23f4a894220075a54000ad097fd5000a6a1e3baa0015cca17ad4002288effd68003360537b55c4164263e9a00111856ff34003665647e9400225329f3522535c0a5f65000a081ffed4003551947594005c4440fca8008a2867f9a
  | 12, 10 => 0x17100d5f3400000556fdaa3c11d0bba8d000000233f6a000002d4ff54002b2263fea8003050f7dd5000ade2b7f6a0019b6cf3eca8944c044da68002374337d500044a263faa00042403becb45a6acc17e57662ef44af528008b61efb9a000c1412df54001f60ddee68005c41df7ad000bce653f5ab89356544f14001828c4fea80066007efb28005e66b9f65
  | 12, 11 => 0x14125b7f34000d085bfd6ae259e35cfaa8005de167f6abcf710d73eaa0020b225fa6800000189fd5000c140a5fa5a6a8943df554002ac03ffda80030c1dffb50002b81eff5a000c9112ff55aaa0f2257a54005c4abbfad0009832a1f950019e6cf3f4a00014826feaacf5350f75d50000c815bf6a0000a40aff54002512c0fd68006aabcefcadc49aa6b9745
  | 12, 12 => 0xd5567ab23f4a0011005d7d94002634b7fd56aa15a261fa544a1ec226d3400368af37e940035c44bfd52ef23a263b6a0015923c6eb4d81ac1ae7d9400225045fb5360648897aaa0011e228ee94002f38b2fe68004d55e7fcd3600f60a6baab89678d71eaa0003d820fea8004b623b9ad5c40f601db9544a83414dd54d80d70986d94000e9095eb5000000f2b79a
  | 12, 13 => 0x11021e7eb4000170077e54005c45a8faa000000e2bf5a96cbbc556f359808e83f7d94004d5153fcd0002fc097f6a0019003db74b592278adbe680034f66dfb50000009eff6a0014cc3dff55aa8bf0ad7d94000ad053fd5000ac8837faad55710593f2a0004c010fe6a6a91d053dad000ac0257faacc01741fbeca002f39a8fd680055d9abfad00089e8dff9a
  | 12, 14 => 0x1712e0df34002e256fbd6ab2225053755000000c0bfaacdb6782ebecb5251287beaa8001181dffb54d569e177b5a001679f677345f856895bda80028912beb5000706263f6a6c03743dfd54001ac225feab554d56c0dcac1e44a6b9e55d362b43dbf4a002cf516fe68006aa4c6fd2800ac867ff6a0012da28ef14002b2305fea80044d2fdfad4d523a463b5a
  | 12, 15 => 0x15900c7ed5aaa2895c7d54005355dfdd5000164263f9a00159058ff54000b487bfd6a6ab60053dcd0005de833faa00167a547734002b23dfbe69922250537552252fc2b6f6a001aaa41beaa002cf04afea800000293fad00023a0cbf5a000174087eb53554111ded680041e1d3ead000b881e2f9a5de8948ef6d520d7797ebd6ae24d50bbba50004d4257faa
  | 13, 0 => 0x12814ff540011b97efda8006aa1defb2eaa1301edfa50015248efed400177994fda8000007a7fad00004a01dfa544a864d73cca001748077e5400532095fd5000b3c2d7e9a001590595d34000001a8f568002f315bfd50002fc06bf6a001711927f34003554a87e56cf2ef23bdb54b65de0a779a0005a4787eb5526a1a257e957797e23b695000a9211379a
  | 13, 1 => 0x14d43df7551e23711d7d54005c1b3dfd50005800a7f6a2fc0a4117a5400000034fd68003242fdfb56680ba165f65ba1710597d340000001cfda80022543df4d000000827f6a2fc4743dfa540026ab36fd697787b0f17d56aa7be0a4f9500089456fd557126a8e9d528004515f3fcd000940a0bf5a000cad1bff540023c225dd680022523bfb5000b88312f9a
  | 13, 2 => 0x1710047f356797791dadaae256435cfaa800b3cf7ef9ad556783db74a000006a57e940031b44bf550003421eff5a00152628ff35aa85687b6e966acc15defca800a09147f9a0000017cff34000005cefd68005c412ffcd000ba0be3f9ab3d62e6abf2b590d70ad79968b50b8a2fca97e23a263d2a0014cc3df754001129a1f96800451095fcd0006e8bbdf64
  | 13, 3 => 0x29efed579e6acc17e5736a250baf328009aa223f9a000a082efa54002e087beea8001420f7eb507b052082baa8a2895103d2a002e0af3eea88e84400ebaa8009500bbf9a000864226f35aaa6aa257a56b235c15b7d50000f618ff6ad3759056bf4a002e0844de68000000c7fb52254403a5d655de5f8039eca00000009fe6b555c4342faaaef44a881ea5
  | 13, 4 => 0xb885f8595eb5aaae20293e5400564440fd2e7944a261ea50005089e7ed4002b2549fea800000889fcd00000036bfaa000260257f54001d511ddd68003df045fad0000006a3f5ad55591b03f4a0029a829beab555645defd2a634bc261fa50015608eded4001f587bfe691282900e75280013006ffaa00026030fd54000bf0b1fda80011d223fb559e44a881fa5
  | 13, 5 => 0x89430fd5400177a7bf9a80044d44bf4d000ac8c93faa00016403beca000931247d94004b6951bc5000000c1bf9a0004744afed4002b24a8fe680007b053fd5000ba03a7d5abcf712b25f340002e858fd680044f0bbfad00003401dfa544a880149f4a001f617efd680001000efca8006dc573f5a8a23a43df2b40000021dfeab554b65defca80060a897eaa
  | 13, 6 => 0xb3c6b84c3eca0028b169fd694111d0bbe15000d36475f65000c10117ed40004c829bea8004a8157fcd4d56c0897a9a0008643df7546b8148207d9400451285fad00066c1eff6a35c0a4101eca001ad029bea80007b0adfb5000b8910374a9411e08eeeb40021f05ddd6800000821fcd0000007f7d6a1d22b4226ab5b32e22ef7e56e24d56c1bc54b65f0bbf78a
  | 13, 7 => 0x9aa6b84c3eaa0029a8aefea8002ef213db561c9aa0b9f95000000197eb4002ae87beda80004a08dfb5000b3c0bbb9a001590597d34002e0829fea83d85d00edb2800ba0027f9a0012a0bf7eb40023c109fd6800383231db50005d2573f5a9ab1002eee94001920077e957797e1117b500069a177b6a001354ca7eb40020b225fe6800000dbcfd2800000d73faa
  | 13, 8 => 0xfb0327eb40026aa207e540043a131fad00050c263f6a00105112fd35591b00adbea80056044bf55000052087f6a00120c77feb5355b002eee68000290517cd00089098ff9ad54bbc8eb6ca002e2025fe6a8b4fb6c17cd000a2c5fbf5ad543a43dbacb710bf0efbd680022524dfb5000284263d6a0005a456feb4001ad1ae7d94004b635cfaa800a7a49bf6a
  | 13, 9 => 0x1712a4ff35a6c568297e96cf0440533cd00089e897e9a0003bc56ded4000000bbfe6acf0e900eeb28002fc3ebf6ab3c5f88efa540022011df46800000121fb54d535c0a5f550000006a6f340001b829be680000001ffcd0008a22c7f9a000894a7fcb4000e68ad7d840069b6c0fd28002fc4f3f6a000000196eb400000056fdab552ef130fd2b6028411355a
  | 13, 10 => 0xb3d2d977e734002850adfe680000099cfc887b0ba11335a44a6b856bcca0003d859fda80056406ffcd000000881fa5ac952512dd5400112a1efe68001260537b500000142bf9a35c1ec14beca002e200efd6b5559e328eb28008f026375a9ab305b03f2a002608987e540035a15bf554d5982895e95000b30ca7ed4894d707b699736aef0bafb2800b88e0ef5a
  | 13, 11 => 0xea82eeeb4000b482efd68003ff23bfad0009aad63f9a000bbd417ed4bbd129ae7d94006790f6dd28009aad3ff5ab3c895103d4a00241142fd680038300efb2c3a23a0ff75a001354ca76b4bbcd70445d54004c144afcaa2523a1efa6a0006b830becb2d97785ddd680014a0f7dad000780057f9a0006504c7ed4002cf126fda8004ec44bf4d000ade1eff6a
  | 13, 12 => 0x4c60a7faa15a1ec14d75400228822fd68002ef5a8fb269b2fc2b5f65ac952512df55679778e9e5aae24d596dbc50006c050bd2a23a174226a344743d864e4a800022041fb535c15a257baa8f0d808eeeb400177815fea80055d039fb50e90f60a796a00089506ff54001068adfea8005c416bf4d000a86895ea5
  | _, _ => 0
private def cut3Code (i : Nat) : Nat :=
  ((cut3CodePages (i / 384) (i / 24 % 16)) >>> ((i % 24) * 47)) &&& 0x7fffffffffff

private def cut3Count : Nat := 5301
private def cut3Ids (i : Nat) : List Nat :=
  let code := cut3Code i
  ((List.range 6).filter (fun j => code.testBit (j+8))) ++
    ((List.range 3).filterMap fun j =>
      let w := (code >>> (14 + 11 * j)) &&& 0x7ff
      if w == 0 then none else some (w - 1))
private def cut3Budget (i : Nat) : SkipFour := (((cut3Code i >>> 0) &&& 3), ((cut3Code i >>> 2) &&& 3), ((cut3Code i >>> 4) &&& 3), ((cut3Code i >>> 6) &&& 3))
private def cut3State (i : Nat) : List Nat := (cut3Ids i).map quadWire
private def cut3Decor (i : Nat) : List (Nat × Nat × Nat) := (cut3Ids i).map liftedWire

private theorem cut3Decor_eq (i : Nat) : cut3Decor i = (cut3State i).map (decorated testPairs) := by
  simp [cut3Decor,cut3State,List.map_map,Function.comp_def,liftedWire_eq]

private def cut3Hit (budget : SkipFour) (ws : List Nat) : Bool :=
  let hash := bankIndexKey ws budget
  let d := cut3Displacement (hash % 1777)
  let i := if d ≤ 1264 then ((hash >>> 12) + d * ((hash &&& 4095) + 1)) % cut3Count
    else d - 1265
  decide (i < cut3Count) && cut3Fingerprint i == hash >>> 25 &&
    cut3Budget i == budget && ws.isPerm (cut3State i)

private theorem cut3Hit_sound (budget : SkipFour) (ws : List Nat) (h : cut3Hit budget ws = true) :
    ∃ i < cut3Count, cut3Budget i = budget ∧ ws.Perm (cut3State i) := by
  unfold cut3Hit at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨_, h.1.1.1, h.1.2, List.isPerm_iff.mp h.2⟩

private def cut3Replay (i : Nat) : Bool :=
  fastQuadSearch cut4Guard dom_63 Projected1.dom_63 Projected2.dom_63 Projected3.dom_63 clipMask (goal_63 &&& clipMask) (maskP testPairs.length) 7 (cut3Budget i) (cut3Decor i)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked0 : ∀ i, 0 ≤ i → i < 32 → cut3Replay i = false :=
  checkRange 0 32 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked1 : ∀ i, 32 ≤ i → i < 64 → cut3Replay i = false :=
  checkRange 32 64 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked2 : ∀ i, 64 ≤ i → i < 96 → cut3Replay i = false :=
  checkRange 64 96 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked3 : ∀ i, 96 ≤ i → i < 128 → cut3Replay i = false :=
  checkRange 96 128 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked4 : ∀ i, 128 ≤ i → i < 160 → cut3Replay i = false :=
  checkRange 128 160 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked5 : ∀ i, 160 ≤ i → i < 192 → cut3Replay i = false :=
  checkRange 160 192 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked6 : ∀ i, 192 ≤ i → i < 224 → cut3Replay i = false :=
  checkRange 192 224 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked7 : ∀ i, 224 ≤ i → i < 256 → cut3Replay i = false :=
  checkRange 224 256 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked8 : ∀ i, 256 ≤ i → i < 288 → cut3Replay i = false :=
  checkRange 256 288 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked9 : ∀ i, 288 ≤ i → i < 320 → cut3Replay i = false :=
  checkRange 288 320 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked10 : ∀ i, 320 ≤ i → i < 352 → cut3Replay i = false :=
  checkRange 320 352 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked11 : ∀ i, 352 ≤ i → i < 384 → cut3Replay i = false :=
  checkRange 352 384 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked12 : ∀ i, 384 ≤ i → i < 416 → cut3Replay i = false :=
  checkRange 384 416 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked13 : ∀ i, 416 ≤ i → i < 448 → cut3Replay i = false :=
  checkRange 416 448 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked14 : ∀ i, 448 ≤ i → i < 480 → cut3Replay i = false :=
  checkRange 448 480 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked15 : ∀ i, 480 ≤ i → i < 512 → cut3Replay i = false :=
  checkRange 480 512 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked16 : ∀ i, 512 ≤ i → i < 544 → cut3Replay i = false :=
  checkRange 512 544 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked17 : ∀ i, 544 ≤ i → i < 576 → cut3Replay i = false :=
  checkRange 544 576 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked18 : ∀ i, 576 ≤ i → i < 608 → cut3Replay i = false :=
  checkRange 576 608 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked19 : ∀ i, 608 ≤ i → i < 640 → cut3Replay i = false :=
  checkRange 608 640 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked20 : ∀ i, 640 ≤ i → i < 672 → cut3Replay i = false :=
  checkRange 640 672 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked21 : ∀ i, 672 ≤ i → i < 704 → cut3Replay i = false :=
  checkRange 672 704 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked22 : ∀ i, 704 ≤ i → i < 736 → cut3Replay i = false :=
  checkRange 704 736 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked23 : ∀ i, 736 ≤ i → i < 768 → cut3Replay i = false :=
  checkRange 736 768 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked24 : ∀ i, 768 ≤ i → i < 800 → cut3Replay i = false :=
  checkRange 768 800 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked25 : ∀ i, 800 ≤ i → i < 832 → cut3Replay i = false :=
  checkRange 800 832 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked26 : ∀ i, 832 ≤ i → i < 864 → cut3Replay i = false :=
  checkRange 832 864 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked27 : ∀ i, 864 ≤ i → i < 896 → cut3Replay i = false :=
  checkRange 864 896 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked28 : ∀ i, 896 ≤ i → i < 928 → cut3Replay i = false :=
  checkRange 896 928 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked29 : ∀ i, 928 ≤ i → i < 960 → cut3Replay i = false :=
  checkRange 928 960 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked30 : ∀ i, 960 ≤ i → i < 992 → cut3Replay i = false :=
  checkRange 960 992 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked31 : ∀ i, 992 ≤ i → i < 1024 → cut3Replay i = false :=
  checkRange 992 1024 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked32 : ∀ i, 1024 ≤ i → i < 1056 → cut3Replay i = false :=
  checkRange 1024 1056 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked33 : ∀ i, 1056 ≤ i → i < 1088 → cut3Replay i = false :=
  checkRange 1056 1088 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked34 : ∀ i, 1088 ≤ i → i < 1120 → cut3Replay i = false :=
  checkRange 1088 1120 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked35 : ∀ i, 1120 ≤ i → i < 1152 → cut3Replay i = false :=
  checkRange 1120 1152 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked36 : ∀ i, 1152 ≤ i → i < 1184 → cut3Replay i = false :=
  checkRange 1152 1184 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked37 : ∀ i, 1184 ≤ i → i < 1216 → cut3Replay i = false :=
  checkRange 1184 1216 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked38 : ∀ i, 1216 ≤ i → i < 1248 → cut3Replay i = false :=
  checkRange 1216 1248 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked39 : ∀ i, 1248 ≤ i → i < 1280 → cut3Replay i = false :=
  checkRange 1248 1280 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked40 : ∀ i, 1280 ≤ i → i < 1312 → cut3Replay i = false :=
  checkRange 1280 1312 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked41 : ∀ i, 1312 ≤ i → i < 1344 → cut3Replay i = false :=
  checkRange 1312 1344 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked42 : ∀ i, 1344 ≤ i → i < 1376 → cut3Replay i = false :=
  checkRange 1344 1376 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked43 : ∀ i, 1376 ≤ i → i < 1408 → cut3Replay i = false :=
  checkRange 1376 1408 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked44 : ∀ i, 1408 ≤ i → i < 1440 → cut3Replay i = false :=
  checkRange 1408 1440 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked45 : ∀ i, 1440 ≤ i → i < 1472 → cut3Replay i = false :=
  checkRange 1440 1472 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked46 : ∀ i, 1472 ≤ i → i < 1504 → cut3Replay i = false :=
  checkRange 1472 1504 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked47 : ∀ i, 1504 ≤ i → i < 1536 → cut3Replay i = false :=
  checkRange 1504 1536 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked48 : ∀ i, 1536 ≤ i → i < 1568 → cut3Replay i = false :=
  checkRange 1536 1568 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked49 : ∀ i, 1568 ≤ i → i < 1600 → cut3Replay i = false :=
  checkRange 1568 1600 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked50 : ∀ i, 1600 ≤ i → i < 1632 → cut3Replay i = false :=
  checkRange 1600 1632 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked51 : ∀ i, 1632 ≤ i → i < 1664 → cut3Replay i = false :=
  checkRange 1632 1664 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked52 : ∀ i, 1664 ≤ i → i < 1696 → cut3Replay i = false :=
  checkRange 1664 1696 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked53 : ∀ i, 1696 ≤ i → i < 1728 → cut3Replay i = false :=
  checkRange 1696 1728 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked54 : ∀ i, 1728 ≤ i → i < 1760 → cut3Replay i = false :=
  checkRange 1728 1760 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked55 : ∀ i, 1760 ≤ i → i < 1792 → cut3Replay i = false :=
  checkRange 1760 1792 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked56 : ∀ i, 1792 ≤ i → i < 1824 → cut3Replay i = false :=
  checkRange 1792 1824 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked57 : ∀ i, 1824 ≤ i → i < 1856 → cut3Replay i = false :=
  checkRange 1824 1856 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked58 : ∀ i, 1856 ≤ i → i < 1888 → cut3Replay i = false :=
  checkRange 1856 1888 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked59 : ∀ i, 1888 ≤ i → i < 1920 → cut3Replay i = false :=
  checkRange 1888 1920 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked60 : ∀ i, 1920 ≤ i → i < 1952 → cut3Replay i = false :=
  checkRange 1920 1952 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked61 : ∀ i, 1952 ≤ i → i < 1984 → cut3Replay i = false :=
  checkRange 1952 1984 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked62 : ∀ i, 1984 ≤ i → i < 2016 → cut3Replay i = false :=
  checkRange 1984 2016 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked63 : ∀ i, 2016 ≤ i → i < 2048 → cut3Replay i = false :=
  checkRange 2016 2048 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked64 : ∀ i, 2048 ≤ i → i < 2080 → cut3Replay i = false :=
  checkRange 2048 2080 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked65 : ∀ i, 2080 ≤ i → i < 2112 → cut3Replay i = false :=
  checkRange 2080 2112 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked66 : ∀ i, 2112 ≤ i → i < 2144 → cut3Replay i = false :=
  checkRange 2112 2144 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked67 : ∀ i, 2144 ≤ i → i < 2176 → cut3Replay i = false :=
  checkRange 2144 2176 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked68 : ∀ i, 2176 ≤ i → i < 2208 → cut3Replay i = false :=
  checkRange 2176 2208 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked69 : ∀ i, 2208 ≤ i → i < 2240 → cut3Replay i = false :=
  checkRange 2208 2240 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked70 : ∀ i, 2240 ≤ i → i < 2272 → cut3Replay i = false :=
  checkRange 2240 2272 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked71 : ∀ i, 2272 ≤ i → i < 2304 → cut3Replay i = false :=
  checkRange 2272 2304 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked72 : ∀ i, 2304 ≤ i → i < 2336 → cut3Replay i = false :=
  checkRange 2304 2336 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked73 : ∀ i, 2336 ≤ i → i < 2368 → cut3Replay i = false :=
  checkRange 2336 2368 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked74 : ∀ i, 2368 ≤ i → i < 2400 → cut3Replay i = false :=
  checkRange 2368 2400 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked75 : ∀ i, 2400 ≤ i → i < 2432 → cut3Replay i = false :=
  checkRange 2400 2432 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked76 : ∀ i, 2432 ≤ i → i < 2464 → cut3Replay i = false :=
  checkRange 2432 2464 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked77 : ∀ i, 2464 ≤ i → i < 2496 → cut3Replay i = false :=
  checkRange 2464 2496 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked78 : ∀ i, 2496 ≤ i → i < 2528 → cut3Replay i = false :=
  checkRange 2496 2528 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked79 : ∀ i, 2528 ≤ i → i < 2560 → cut3Replay i = false :=
  checkRange 2528 2560 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked80 : ∀ i, 2560 ≤ i → i < 2592 → cut3Replay i = false :=
  checkRange 2560 2592 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked81 : ∀ i, 2592 ≤ i → i < 2624 → cut3Replay i = false :=
  checkRange 2592 2624 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked82 : ∀ i, 2624 ≤ i → i < 2656 → cut3Replay i = false :=
  checkRange 2624 2656 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked83 : ∀ i, 2656 ≤ i → i < 2688 → cut3Replay i = false :=
  checkRange 2656 2688 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked84 : ∀ i, 2688 ≤ i → i < 2720 → cut3Replay i = false :=
  checkRange 2688 2720 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked85 : ∀ i, 2720 ≤ i → i < 2752 → cut3Replay i = false :=
  checkRange 2720 2752 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked86 : ∀ i, 2752 ≤ i → i < 2784 → cut3Replay i = false :=
  checkRange 2752 2784 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked87 : ∀ i, 2784 ≤ i → i < 2816 → cut3Replay i = false :=
  checkRange 2784 2816 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked88 : ∀ i, 2816 ≤ i → i < 2848 → cut3Replay i = false :=
  checkRange 2816 2848 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked89 : ∀ i, 2848 ≤ i → i < 2880 → cut3Replay i = false :=
  checkRange 2848 2880 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked90 : ∀ i, 2880 ≤ i → i < 2912 → cut3Replay i = false :=
  checkRange 2880 2912 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked91 : ∀ i, 2912 ≤ i → i < 2944 → cut3Replay i = false :=
  checkRange 2912 2944 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked92 : ∀ i, 2944 ≤ i → i < 2976 → cut3Replay i = false :=
  checkRange 2944 2976 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked93 : ∀ i, 2976 ≤ i → i < 3008 → cut3Replay i = false :=
  checkRange 2976 3008 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked94 : ∀ i, 3008 ≤ i → i < 3040 → cut3Replay i = false :=
  checkRange 3008 3040 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked95 : ∀ i, 3040 ≤ i → i < 3072 → cut3Replay i = false :=
  checkRange 3040 3072 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked96 : ∀ i, 3072 ≤ i → i < 3104 → cut3Replay i = false :=
  checkRange 3072 3104 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked97 : ∀ i, 3104 ≤ i → i < 3136 → cut3Replay i = false :=
  checkRange 3104 3136 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked98 : ∀ i, 3136 ≤ i → i < 3168 → cut3Replay i = false :=
  checkRange 3136 3168 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked99 : ∀ i, 3168 ≤ i → i < 3200 → cut3Replay i = false :=
  checkRange 3168 3200 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked100 : ∀ i, 3200 ≤ i → i < 3232 → cut3Replay i = false :=
  checkRange 3200 3232 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked101 : ∀ i, 3232 ≤ i → i < 3264 → cut3Replay i = false :=
  checkRange 3232 3264 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked102 : ∀ i, 3264 ≤ i → i < 3296 → cut3Replay i = false :=
  checkRange 3264 3296 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked103 : ∀ i, 3296 ≤ i → i < 3328 → cut3Replay i = false :=
  checkRange 3296 3328 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked104 : ∀ i, 3328 ≤ i → i < 3360 → cut3Replay i = false :=
  checkRange 3328 3360 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked105 : ∀ i, 3360 ≤ i → i < 3392 → cut3Replay i = false :=
  checkRange 3360 3392 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked106 : ∀ i, 3392 ≤ i → i < 3424 → cut3Replay i = false :=
  checkRange 3392 3424 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked107 : ∀ i, 3424 ≤ i → i < 3456 → cut3Replay i = false :=
  checkRange 3424 3456 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked108 : ∀ i, 3456 ≤ i → i < 3488 → cut3Replay i = false :=
  checkRange 3456 3488 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked109 : ∀ i, 3488 ≤ i → i < 3520 → cut3Replay i = false :=
  checkRange 3488 3520 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked110 : ∀ i, 3520 ≤ i → i < 3552 → cut3Replay i = false :=
  checkRange 3520 3552 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked111 : ∀ i, 3552 ≤ i → i < 3584 → cut3Replay i = false :=
  checkRange 3552 3584 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked112 : ∀ i, 3584 ≤ i → i < 3616 → cut3Replay i = false :=
  checkRange 3584 3616 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked113 : ∀ i, 3616 ≤ i → i < 3648 → cut3Replay i = false :=
  checkRange 3616 3648 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked114 : ∀ i, 3648 ≤ i → i < 3680 → cut3Replay i = false :=
  checkRange 3648 3680 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked115 : ∀ i, 3680 ≤ i → i < 3712 → cut3Replay i = false :=
  checkRange 3680 3712 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked116 : ∀ i, 3712 ≤ i → i < 3744 → cut3Replay i = false :=
  checkRange 3712 3744 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked117 : ∀ i, 3744 ≤ i → i < 3776 → cut3Replay i = false :=
  checkRange 3744 3776 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked118 : ∀ i, 3776 ≤ i → i < 3808 → cut3Replay i = false :=
  checkRange 3776 3808 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked119 : ∀ i, 3808 ≤ i → i < 3840 → cut3Replay i = false :=
  checkRange 3808 3840 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked120 : ∀ i, 3840 ≤ i → i < 3872 → cut3Replay i = false :=
  checkRange 3840 3872 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked121 : ∀ i, 3872 ≤ i → i < 3904 → cut3Replay i = false :=
  checkRange 3872 3904 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked122 : ∀ i, 3904 ≤ i → i < 3936 → cut3Replay i = false :=
  checkRange 3904 3936 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked123 : ∀ i, 3936 ≤ i → i < 3968 → cut3Replay i = false :=
  checkRange 3936 3968 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked124 : ∀ i, 3968 ≤ i → i < 4000 → cut3Replay i = false :=
  checkRange 3968 4000 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked125 : ∀ i, 4000 ≤ i → i < 4032 → cut3Replay i = false :=
  checkRange 4000 4032 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked126 : ∀ i, 4032 ≤ i → i < 4064 → cut3Replay i = false :=
  checkRange 4032 4064 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked127 : ∀ i, 4064 ≤ i → i < 4096 → cut3Replay i = false :=
  checkRange 4064 4096 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked128 : ∀ i, 4096 ≤ i → i < 4128 → cut3Replay i = false :=
  checkRange 4096 4128 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked129 : ∀ i, 4128 ≤ i → i < 4160 → cut3Replay i = false :=
  checkRange 4128 4160 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked130 : ∀ i, 4160 ≤ i → i < 4192 → cut3Replay i = false :=
  checkRange 4160 4192 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked131 : ∀ i, 4192 ≤ i → i < 4224 → cut3Replay i = false :=
  checkRange 4192 4224 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked132 : ∀ i, 4224 ≤ i → i < 4256 → cut3Replay i = false :=
  checkRange 4224 4256 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked133 : ∀ i, 4256 ≤ i → i < 4288 → cut3Replay i = false :=
  checkRange 4256 4288 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked134 : ∀ i, 4288 ≤ i → i < 4320 → cut3Replay i = false :=
  checkRange 4288 4320 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked135 : ∀ i, 4320 ≤ i → i < 4352 → cut3Replay i = false :=
  checkRange 4320 4352 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked136 : ∀ i, 4352 ≤ i → i < 4384 → cut3Replay i = false :=
  checkRange 4352 4384 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked137 : ∀ i, 4384 ≤ i → i < 4416 → cut3Replay i = false :=
  checkRange 4384 4416 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked138 : ∀ i, 4416 ≤ i → i < 4448 → cut3Replay i = false :=
  checkRange 4416 4448 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked139 : ∀ i, 4448 ≤ i → i < 4480 → cut3Replay i = false :=
  checkRange 4448 4480 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked140 : ∀ i, 4480 ≤ i → i < 4512 → cut3Replay i = false :=
  checkRange 4480 4512 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked141 : ∀ i, 4512 ≤ i → i < 4544 → cut3Replay i = false :=
  checkRange 4512 4544 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked142 : ∀ i, 4544 ≤ i → i < 4576 → cut3Replay i = false :=
  checkRange 4544 4576 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked143 : ∀ i, 4576 ≤ i → i < 4608 → cut3Replay i = false :=
  checkRange 4576 4608 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked144 : ∀ i, 4608 ≤ i → i < 4640 → cut3Replay i = false :=
  checkRange 4608 4640 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked145 : ∀ i, 4640 ≤ i → i < 4672 → cut3Replay i = false :=
  checkRange 4640 4672 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked146 : ∀ i, 4672 ≤ i → i < 4704 → cut3Replay i = false :=
  checkRange 4672 4704 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked147 : ∀ i, 4704 ≤ i → i < 4736 → cut3Replay i = false :=
  checkRange 4704 4736 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked148 : ∀ i, 4736 ≤ i → i < 4768 → cut3Replay i = false :=
  checkRange 4736 4768 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked149 : ∀ i, 4768 ≤ i → i < 4800 → cut3Replay i = false :=
  checkRange 4768 4800 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked150 : ∀ i, 4800 ≤ i → i < 4832 → cut3Replay i = false :=
  checkRange 4800 4832 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked151 : ∀ i, 4832 ≤ i → i < 4864 → cut3Replay i = false :=
  checkRange 4832 4864 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked152 : ∀ i, 4864 ≤ i → i < 4896 → cut3Replay i = false :=
  checkRange 4864 4896 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked153 : ∀ i, 4896 ≤ i → i < 4928 → cut3Replay i = false :=
  checkRange 4896 4928 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked154 : ∀ i, 4928 ≤ i → i < 4960 → cut3Replay i = false :=
  checkRange 4928 4960 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked155 : ∀ i, 4960 ≤ i → i < 4992 → cut3Replay i = false :=
  checkRange 4960 4992 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked156 : ∀ i, 4992 ≤ i → i < 5024 → cut3Replay i = false :=
  checkRange 4992 5024 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked157 : ∀ i, 5024 ≤ i → i < 5056 → cut3Replay i = false :=
  checkRange 5024 5056 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked158 : ∀ i, 5056 ≤ i → i < 5088 → cut3Replay i = false :=
  checkRange 5056 5088 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked159 : ∀ i, 5088 ≤ i → i < 5120 → cut3Replay i = false :=
  checkRange 5088 5120 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked160 : ∀ i, 5120 ≤ i → i < 5152 → cut3Replay i = false :=
  checkRange 5120 5152 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked161 : ∀ i, 5152 ≤ i → i < 5184 → cut3Replay i = false :=
  checkRange 5152 5184 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked162 : ∀ i, 5184 ≤ i → i < 5216 → cut3Replay i = false :=
  checkRange 5184 5216 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked163 : ∀ i, 5216 ≤ i → i < 5248 → cut3Replay i = false :=
  checkRange 5216 5248 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked164 : ∀ i, 5248 ≤ i → i < 5280 → cut3Replay i = false :=
  checkRange 5248 5280 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem cut3Checked165 : ∀ i, 5280 ≤ i → i < 5301 → cut3Replay i = false :=
  checkRange 5280 5301 (by decide +kernel)

private theorem cut3CheckedAll : ∀ i < cut3Count, cut3Replay i = false := by
  intro i hi
  exact (joinRange (joinRange (joinRange (joinRange (joinRange (joinRange (joinRange cut3Checked0 cut3Checked1) (joinRange cut3Checked2 (joinRange cut3Checked3 cut3Checked4))) (joinRange (joinRange cut3Checked5 cut3Checked6) (joinRange cut3Checked7 (joinRange cut3Checked8 cut3Checked9)))) (joinRange (joinRange (joinRange cut3Checked10 cut3Checked11) (joinRange cut3Checked12 (joinRange cut3Checked13 cut3Checked14))) (joinRange (joinRange cut3Checked15 cut3Checked16) (joinRange cut3Checked17 (joinRange cut3Checked18 cut3Checked19))))) (joinRange (joinRange (joinRange (joinRange cut3Checked20 cut3Checked21) (joinRange cut3Checked22 (joinRange cut3Checked23 cut3Checked24))) (joinRange (joinRange cut3Checked25 cut3Checked26) (joinRange cut3Checked27 (joinRange cut3Checked28 cut3Checked29)))) (joinRange (joinRange (joinRange cut3Checked30 cut3Checked31) (joinRange cut3Checked32 (joinRange cut3Checked33 cut3Checked34))) (joinRange (joinRange cut3Checked35 (joinRange cut3Checked36 cut3Checked37)) (joinRange cut3Checked38 (joinRange cut3Checked39 cut3Checked40)))))) (joinRange (joinRange (joinRange (joinRange (joinRange cut3Checked41 cut3Checked42) (joinRange cut3Checked43 (joinRange cut3Checked44 cut3Checked45))) (joinRange (joinRange cut3Checked46 cut3Checked47) (joinRange cut3Checked48 (joinRange cut3Checked49 cut3Checked50)))) (joinRange (joinRange (joinRange cut3Checked51 cut3Checked52) (joinRange cut3Checked53 (joinRange cut3Checked54 cut3Checked55))) (joinRange (joinRange cut3Checked56 (joinRange cut3Checked57 cut3Checked58)) (joinRange cut3Checked59 (joinRange cut3Checked60 cut3Checked61))))) (joinRange (joinRange (joinRange (joinRange cut3Checked62 cut3Checked63) (joinRange cut3Checked64 (joinRange cut3Checked65 cut3Checked66))) (joinRange (joinRange cut3Checked67 cut3Checked68) (joinRange cut3Checked69 (joinRange cut3Checked70 cut3Checked71)))) (joinRange (joinRange (joinRange cut3Checked72 cut3Checked73) (joinRange cut3Checked74 (joinRange cut3Checked75 cut3Checked76))) (joinRange (joinRange cut3Checked77 (joinRange cut3Checked78 cut3Checked79)) (joinRange cut3Checked80 (joinRange cut3Checked81 cut3Checked82))))))) (joinRange (joinRange (joinRange (joinRange (joinRange (joinRange cut3Checked83 cut3Checked84) (joinRange cut3Checked85 (joinRange cut3Checked86 cut3Checked87))) (joinRange (joinRange cut3Checked88 cut3Checked89) (joinRange cut3Checked90 (joinRange cut3Checked91 cut3Checked92)))) (joinRange (joinRange (joinRange cut3Checked93 cut3Checked94) (joinRange cut3Checked95 (joinRange cut3Checked96 cut3Checked97))) (joinRange (joinRange cut3Checked98 cut3Checked99) (joinRange cut3Checked100 (joinRange cut3Checked101 cut3Checked102))))) (joinRange (joinRange (joinRange (joinRange cut3Checked103 cut3Checked104) (joinRange cut3Checked105 (joinRange cut3Checked106 cut3Checked107))) (joinRange (joinRange cut3Checked108 cut3Checked109) (joinRange cut3Checked110 (joinRange cut3Checked111 cut3Checked112)))) (joinRange (joinRange (joinRange cut3Checked113 cut3Checked114) (joinRange cut3Checked115 (joinRange cut3Checked116 cut3Checked117))) (joinRange (joinRange cut3Checked118 (joinRange cut3Checked119 cut3Checked120)) (joinRange cut3Checked121 (joinRange cut3Checked122 cut3Checked123)))))) (joinRange (joinRange (joinRange (joinRange (joinRange cut3Checked124 cut3Checked125) (joinRange cut3Checked126 (joinRange cut3Checked127 cut3Checked128))) (joinRange (joinRange cut3Checked129 cut3Checked130) (joinRange cut3Checked131 (joinRange cut3Checked132 cut3Checked133)))) (joinRange (joinRange (joinRange cut3Checked134 cut3Checked135) (joinRange cut3Checked136 (joinRange cut3Checked137 cut3Checked138))) (joinRange (joinRange cut3Checked139 (joinRange cut3Checked140 cut3Checked141)) (joinRange cut3Checked142 (joinRange cut3Checked143 cut3Checked144))))) (joinRange (joinRange (joinRange (joinRange cut3Checked145 cut3Checked146) (joinRange cut3Checked147 (joinRange cut3Checked148 cut3Checked149))) (joinRange (joinRange cut3Checked150 cut3Checked151) (joinRange cut3Checked152 (joinRange cut3Checked153 cut3Checked154)))) (joinRange (joinRange (joinRange cut3Checked155 cut3Checked156) (joinRange cut3Checked157 (joinRange cut3Checked158 cut3Checked159))) (joinRange (joinRange cut3Checked160 (joinRange cut3Checked161 cut3Checked162)) (joinRange cut3Checked163 (joinRange cut3Checked164 cut3Checked165)))))))) i (Nat.zero_le _) hi

private def cut3Guard (s : Nat) (budget : SkipFour) (ws : List Nat) : Bool :=
  cut4Guard s budget ws && (!(s == 7) || !(cut3Hit budget ws))

private theorem cut3Guard_ok {s skips budget ws}
    (run : QuadRun dom_63 Projected1.dom_63 Projected2.dom_63 Projected3.dom_63 clipMask (goal_63 &&& clipMask) s skips ws)
    (fits : quadLE skips budget) : cut3Guard s budget ws = true := by
  have headOk := cut4Guard_ok run fits
  simp only [cut3Guard,headOk,Bool.true_and]
  by_cases hs : s = 7
  · subst s
    have gone : cut3Hit budget ws = false := by
      by_contra hb
      obtain ⟨i, hi, hBudget, hPerm⟩ := cut3Hit_sound budget ws (Bool.eq_true_of_not_eq_false hb)
      have checked := cut3CheckedAll i hi
      have possible := quadSearch_complete (by decide +kernel) testPairs clipPairCorrect cut4Guard
        (@cut4Guard_ok) run hPerm fits
      have same : fastQuadSearch cut4Guard dom_63 Projected1.dom_63 Projected2.dom_63 Projected3.dom_63 clipMask (goal_63 &&& clipMask) (maskP testPairs.length) 7 budget (cut3Decor i) = true :=
        (fastQuadSearch_eq _ _ _ _ _ _ _ _ _ _ _).trans (by rw [cut3Decor_eq]; exact possible)
      have witness : cut3Replay i = true := by unfold cut3Replay; rw [hBudget]; exact same
      exact Bool.false_ne_true (checked.symm.trans witness)
    simp [gone]
  · simp [hs]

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
def rootSteps : List (List (Nat × Nat × Nat)) :=
  nextList clipMask (maskP testPairs.length) (11 - searchRoots.length) searchRoots

private theorem rootSteps_len : rootSteps.length = 132 := by decide +kernel
private noncomputable def childCheck (ws : List (Nat × Nat × Nat)) : Bool :=
  let spend := quadCost dom_63 Projected1.dom_63 Projected2.dom_63 Projected3.dom_63 (searchRoots.map Prod.fst) (ws.headD (0, 0, 0)).1
  decide (quadLE spend (2,2,2,2)) &&
    fastQuadSearch cut3Guard dom_63 Projected1.dom_63 Projected2.dom_63 Projected3.dom_63 clipMask (goal_63 &&& clipMask) (maskP testPairs.length)
      9 (quadSub (2,2,2,2) spend) ws

private theorem no10_of_children (allFalse : ∀ i < 132, childCheck (rootSteps.getD i []) = false) :
    quadSearch cut3Guard dom_63 Projected1.dom_63 Projected2.dom_63 Projected3.dom_63 clipMask (goal_63 &&& clipMask) (maskP testPairs.length)
      10 (2,2,2,2) searchRoots = false := by
  have hstep : rootSteps.any childCheck = false := by
    rw [List.any_eq_false]
    intro ws hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    have hb : i < 132 := by simpa only [rootSteps_len] using hi
    simpa [List.getD_eq_getElem?_getD, hi] using allFalse i hb
  change (cut3Guard 10 (2,2,2,2) (searchRoots.map Prod.fst) && decide (searchRoots.length ≤ 11) &&
      coversD (maskP testPairs.length) 10 searchRoots &&
      nextD_decor clipMask (maskP testPairs.length) (11 - searchRoots.length) searchRoots
        (fun ws => let spend := quadCost dom_63 Projected1.dom_63 Projected2.dom_63 Projected3.dom_63 (searchRoots.map Prod.fst) (ws.headD (0, 0, 0)).1
          decide (quadLE spend (2,2,2,2)) && quadSearch cut3Guard dom_63 Projected1.dom_63 Projected2.dom_63 Projected3.dom_63 clipMask (goal_63 &&& clipMask)
            (maskP testPairs.length) 9 (quadSub (2,2,2,2) spend) ws)) = false
  simp only [← fastQuadSearch_eq, ← nextList_any]
  change (_ && rootSteps.any childCheck) = false
  rw [hstep, Bool.and_false]

private noncomputable def rootAt (i : Nat) : Bool := childCheck (rootSteps.getD i [])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked0 : ∀ i, 0 ≤ i → i < 2 → rootAt i = false :=
  checkRange 0 2 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked1 : ∀ i, 2 ≤ i → i < 4 → rootAt i = false :=
  checkRange 2 4 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked2 : ∀ i, 4 ≤ i → i < 6 → rootAt i = false :=
  checkRange 4 6 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked3 : ∀ i, 6 ≤ i → i < 8 → rootAt i = false :=
  checkRange 6 8 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked4 : ∀ i, 8 ≤ i → i < 10 → rootAt i = false :=
  checkRange 8 10 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked5 : ∀ i, 10 ≤ i → i < 12 → rootAt i = false :=
  checkRange 10 12 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked6 : ∀ i, 12 ≤ i → i < 14 → rootAt i = false :=
  checkRange 12 14 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked7 : ∀ i, 14 ≤ i → i < 16 → rootAt i = false :=
  checkRange 14 16 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked8 : ∀ i, 16 ≤ i → i < 18 → rootAt i = false :=
  checkRange 16 18 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked9 : ∀ i, 18 ≤ i → i < 20 → rootAt i = false :=
  checkRange 18 20 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked10 : ∀ i, 20 ≤ i → i < 22 → rootAt i = false :=
  checkRange 20 22 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked11 : ∀ i, 22 ≤ i → i < 24 → rootAt i = false :=
  checkRange 22 24 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked12 : ∀ i, 24 ≤ i → i < 26 → rootAt i = false :=
  checkRange 24 26 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked13 : ∀ i, 26 ≤ i → i < 28 → rootAt i = false :=
  checkRange 26 28 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked14 : ∀ i, 28 ≤ i → i < 30 → rootAt i = false :=
  checkRange 28 30 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked15 : ∀ i, 30 ≤ i → i < 32 → rootAt i = false :=
  checkRange 30 32 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked16 : ∀ i, 32 ≤ i → i < 34 → rootAt i = false :=
  checkRange 32 34 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked17 : ∀ i, 34 ≤ i → i < 36 → rootAt i = false :=
  checkRange 34 36 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked18 : ∀ i, 36 ≤ i → i < 38 → rootAt i = false :=
  checkRange 36 38 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked19 : ∀ i, 38 ≤ i → i < 40 → rootAt i = false :=
  checkRange 38 40 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked20 : ∀ i, 40 ≤ i → i < 42 → rootAt i = false :=
  checkRange 40 42 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked21 : ∀ i, 42 ≤ i → i < 44 → rootAt i = false :=
  checkRange 42 44 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked22 : ∀ i, 44 ≤ i → i < 46 → rootAt i = false :=
  checkRange 44 46 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked23 : ∀ i, 46 ≤ i → i < 48 → rootAt i = false :=
  checkRange 46 48 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked24 : ∀ i, 48 ≤ i → i < 50 → rootAt i = false :=
  checkRange 48 50 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked25 : ∀ i, 50 ≤ i → i < 52 → rootAt i = false :=
  checkRange 50 52 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked26 : ∀ i, 52 ≤ i → i < 54 → rootAt i = false :=
  checkRange 52 54 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked27 : ∀ i, 54 ≤ i → i < 56 → rootAt i = false :=
  checkRange 54 56 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked28 : ∀ i, 56 ≤ i → i < 58 → rootAt i = false :=
  checkRange 56 58 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked29 : ∀ i, 58 ≤ i → i < 60 → rootAt i = false :=
  checkRange 58 60 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked30 : ∀ i, 60 ≤ i → i < 62 → rootAt i = false :=
  checkRange 60 62 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked31 : ∀ i, 62 ≤ i → i < 64 → rootAt i = false :=
  checkRange 62 64 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked32 : ∀ i, 64 ≤ i → i < 66 → rootAt i = false :=
  checkRange 64 66 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked33 : ∀ i, 66 ≤ i → i < 68 → rootAt i = false :=
  checkRange 66 68 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked34 : ∀ i, 68 ≤ i → i < 70 → rootAt i = false :=
  checkRange 68 70 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked35 : ∀ i, 70 ≤ i → i < 72 → rootAt i = false :=
  checkRange 70 72 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked36 : ∀ i, 72 ≤ i → i < 74 → rootAt i = false :=
  checkRange 72 74 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked37 : ∀ i, 74 ≤ i → i < 76 → rootAt i = false :=
  checkRange 74 76 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked38 : ∀ i, 76 ≤ i → i < 78 → rootAt i = false :=
  checkRange 76 78 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked39 : ∀ i, 78 ≤ i → i < 80 → rootAt i = false :=
  checkRange 78 80 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked40 : ∀ i, 80 ≤ i → i < 82 → rootAt i = false :=
  checkRange 80 82 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked41 : ∀ i, 82 ≤ i → i < 84 → rootAt i = false :=
  checkRange 82 84 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked42 : ∀ i, 84 ≤ i → i < 86 → rootAt i = false :=
  checkRange 84 86 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked43 : ∀ i, 86 ≤ i → i < 88 → rootAt i = false :=
  checkRange 86 88 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked44 : ∀ i, 88 ≤ i → i < 90 → rootAt i = false :=
  checkRange 88 90 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked45 : ∀ i, 90 ≤ i → i < 92 → rootAt i = false :=
  checkRange 90 92 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked46 : ∀ i, 92 ≤ i → i < 94 → rootAt i = false :=
  checkRange 92 94 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked47 : ∀ i, 94 ≤ i → i < 96 → rootAt i = false :=
  checkRange 94 96 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked48 : ∀ i, 96 ≤ i → i < 98 → rootAt i = false :=
  checkRange 96 98 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked49 : ∀ i, 98 ≤ i → i < 100 → rootAt i = false :=
  checkRange 98 100 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked50 : ∀ i, 100 ≤ i → i < 102 → rootAt i = false :=
  checkRange 100 102 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked51 : ∀ i, 102 ≤ i → i < 104 → rootAt i = false :=
  checkRange 102 104 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked52 : ∀ i, 104 ≤ i → i < 106 → rootAt i = false :=
  checkRange 104 106 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked53 : ∀ i, 106 ≤ i → i < 108 → rootAt i = false :=
  checkRange 106 108 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked54 : ∀ i, 108 ≤ i → i < 110 → rootAt i = false :=
  checkRange 108 110 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked55 : ∀ i, 110 ≤ i → i < 112 → rootAt i = false :=
  checkRange 110 112 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked56 : ∀ i, 112 ≤ i → i < 114 → rootAt i = false :=
  checkRange 112 114 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked57 : ∀ i, 114 ≤ i → i < 116 → rootAt i = false :=
  checkRange 114 116 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked58 : ∀ i, 116 ≤ i → i < 118 → rootAt i = false :=
  checkRange 116 118 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked59 : ∀ i, 118 ≤ i → i < 120 → rootAt i = false :=
  checkRange 118 120 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked60 : ∀ i, 120 ≤ i → i < 122 → rootAt i = false :=
  checkRange 120 122 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked61 : ∀ i, 122 ≤ i → i < 124 → rootAt i = false :=
  checkRange 122 124 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked62 : ∀ i, 124 ≤ i → i < 126 → rootAt i = false :=
  checkRange 124 126 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked63 : ∀ i, 126 ≤ i → i < 128 → rootAt i = false :=
  checkRange 126 128 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked64 : ∀ i, 128 ≤ i → i < 130 → rootAt i = false :=
  checkRange 128 130 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem rootChecked65 : ∀ i, 130 ≤ i → i < 132 → rootAt i = false :=
  checkRange 130 132 (by decide +kernel)

private theorem rootCheckedAll : ∀ i < 132, rootAt i = false := by
  intro i hi
  exact (joinRange (joinRange (joinRange (joinRange (joinRange (joinRange rootChecked0 rootChecked1) (joinRange rootChecked2 rootChecked3)) (joinRange (joinRange rootChecked4 rootChecked5) (joinRange rootChecked6 rootChecked7))) (joinRange (joinRange (joinRange rootChecked8 rootChecked9) (joinRange rootChecked10 rootChecked11)) (joinRange (joinRange rootChecked12 rootChecked13) (joinRange rootChecked14 rootChecked15)))) (joinRange (joinRange (joinRange (joinRange rootChecked16 rootChecked17) (joinRange rootChecked18 rootChecked19)) (joinRange (joinRange rootChecked20 rootChecked21) (joinRange rootChecked22 rootChecked23))) (joinRange (joinRange (joinRange rootChecked24 rootChecked25) (joinRange rootChecked26 rootChecked27)) (joinRange (joinRange rootChecked28 rootChecked29) (joinRange rootChecked30 (joinRange rootChecked31 rootChecked32)))))) (joinRange (joinRange (joinRange (joinRange (joinRange rootChecked33 rootChecked34) (joinRange rootChecked35 rootChecked36)) (joinRange (joinRange rootChecked37 rootChecked38) (joinRange rootChecked39 rootChecked40))) (joinRange (joinRange (joinRange rootChecked41 rootChecked42) (joinRange rootChecked43 rootChecked44)) (joinRange (joinRange rootChecked45 rootChecked46) (joinRange rootChecked47 rootChecked48)))) (joinRange (joinRange (joinRange (joinRange rootChecked49 rootChecked50) (joinRange rootChecked51 rootChecked52)) (joinRange (joinRange rootChecked53 rootChecked54) (joinRange rootChecked55 rootChecked56))) (joinRange (joinRange (joinRange rootChecked57 rootChecked58) (joinRange rootChecked59 rootChecked60)) (joinRange (joinRange rootChecked61 rootChecked62) (joinRange rootChecked63 (joinRange rootChecked64 rootChecked65))))))) i (Nat.zero_le _) hi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem no8 : quadSearch cut3Guard dom_63 Projected1.dom_63 Projected2.dom_63 Projected3.dom_63 clipMask (goal_63 &&& clipMask)
    (maskP testPairs.length) 8 (0, 0, 0, 0) searchRoots = false := by
  rw [← fastQuadSearch_eq]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem no9 : quadSearch cut3Guard dom_63 Projected1.dom_63 Projected2.dom_63 Projected3.dom_63 clipMask (goal_63 &&& clipMask)
    (maskP testPairs.length) 9 (1, 1, 1, 1) searchRoots = false := by
  rw [← fastQuadSearch_eq]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem no10 : quadSearch cut3Guard dom_63 Projected1.dom_63 Projected2.dom_63 Projected3.dom_63 clipMask (goal_63 &&& clipMask)
    (maskP testPairs.length) 10 (2, 2, 2, 2) searchRoots = false := no10_of_children rootCheckedAll

theorem lower : ∀ t, HasCircuitSize 6 targetFunction t → 11 ≤ t := by
  apply lowerFromReplay cut3Guard (@cut3Guard_ok)
  intro k lo hi
  interval_cases k
  · exact no8
  · exact no9
  · exact no10

end PEqualNP.Outside.V_meta_78049__k11

theorem PEqualNP.Outside.V_meta_78049__k11 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (17215267689919457920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
    ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (17215267689919457920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_78049__k11.upper, PEqualNP.Outside.V_meta_78049__k11.lower⟩
