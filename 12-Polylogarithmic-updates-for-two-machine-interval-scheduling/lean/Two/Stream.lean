module

public import Two.TableRead

@[expose] public section

variable {δ : Nat}

namespace Two.Machine

open Cell

variable {I J α : Type} {D : Context I} {E : Context J} {f : J → I}
  {m n b : I → Nat} {l : I → List α} {v : I → α → Cell}

/-- The item count is linear in the scale, with a uniform coefficient. -/
def Budget (D : Context I) (m b : I → Nat) (d : Nat := 0) :=
  ∃ k : Nat, ∀ i, b i ≤ k * D.size i^d * m i

theorem Budget.le (h : ∀ i, b i ≤ m i) : Budget D m b :=
  ⟨1,fun i => by simpa using h i⟩

theorem Budget.self (D : Context I) (m : I → Nat) : Budget D m m :=
  .le (fun _ => Nat.le_refl _)

theorem Budget.trans {r : Nat} (e : Budget D m n r) (h : Budget D n b) : Budget D m b r := by
  obtain ⟨k,hk⟩ := e
  obtain ⟨j,hj⟩ := h
  refine ⟨j*k,fun i => ?_⟩
  have w := hj i
  rw [Nat.pow_zero,Nat.mul_one] at w
  apply Nat.le_trans (Nat.le_trans w (Nat.mul_le_mul_left _ (hk i)))
  exact Nat.le_of_eq (by ac_rfl)

theorem Budget.add (h : Budget D m b) (g : Budget D m n) :
    Budget D m (fun i => b i + n i) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨j,hj⟩ := g
  refine ⟨k+j,fun i => ?_⟩
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (hk i) (hj i)

theorem Budget.atCtx {r : Nat} (u : Budget D m n r) (a : Access E D f) :
    Budget E (fun j => m (f j)) (fun j => n (f j)) r := by
  obtain ⟨k,hk⟩ := u
  exact ⟨k,fun j => by rw [←a.size]; exact hk _⟩

theorem Budget.smaller {r : Nat} (h : Budget D m b r) (e : ∀ i, n i ≤ b i) : Budget D m n r :=
  h.trans (.le e)

theorem Budget.extend (h : Budget D m b) (e : ∀ i, m i ≤ n i) : Budget D n b :=
  (Budget.le e).trans h

def Work.adjust {a : I → Cell} (h : Work δ D b a) (e : Budget D m b) :
    Work δ D m a := by
  refine ⟨h.code,?_⟩
  obtain ⟨k,hk⟩ := h.bound
  obtain ⟨j,hj⟩ := e
  refine ⟨k*j,fun i => (hk i).up ?_⟩
  have w := hj i
  rw [Nat.pow_zero,Nat.mul_one] at w
  exact Nat.le_trans (Nat.mul_le_mul_left _ w) (Nat.le_of_eq (by ac_rfl))

def Work.spend {a : I → Cell} {r : Nat} (h : Work δ D b a) (e : Budget D m b r) :
    Work (δ+r) D m a := by
  refine ⟨h.code,?_⟩
  obtain ⟨k,hk⟩ := h.bound
  obtain ⟨j,hj⟩ := e
  refine ⟨k*j,fun i => (hk i).up ?_⟩
  rw [scale_shift]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (hj i)) (Nat.le_of_eq (by ac_rfl))

/-- Consume a produced list. The inner code receives the outer input, the
next record and a running value. Neither the prefix nor the suffix is free. -/
def Work.fold {acc : I → List α → Cell} (h : Work δ D m (fun i => serial (v i) (l i)))
    (start : Work δ D m (fun i => acc i [])) (bill : I → α → Nat)
    (step : Work δ (foldEnv D l v acc) (fun u => bill u.i u.x)
      (fun u => acc u.i (u.l ++ [u.x])))
    (cost : Budget D m (fun i => charge (l i) (bill i))) :
    Work δ D m (fun i => acc i (l i)) := by
  let w := fun i => m i + charge (l i) (bill i) + 1
  have a : ∀ i, m i ≤ w i := fun _ => by unfold w; omega
  refine (foldWork bill (h.weaken a) (start.weaken a) step ?_).adjust
    (((Budget.self D m).add cost).add (.le h.pos))
  intro i; unfold w; omega

structure Stream (δ : Nat) (D : Context I) (m : I → Nat) (l : I → List α) (v : I → α → Cell) where
  read : Work δ D m (fun i => serial (v i) (l i))
  size : Budget D m (fun i => (l i).length)

def Stream.atCtx (h : Stream δ D m l v) (a : Access E D f) :
    Stream δ E (fun j => m (f j)) (fun j => l (f j)) (fun j => v (f j)) :=
  ⟨h.read.atCtx a,h.size.atCtx a⟩

def Stream.adjust (h : Stream δ D m l v) (e : Budget D n m) : Stream δ D n l v :=
  ⟨h.read.adjust e,e.trans h.size⟩

def Stream.fold {acc : I → List α → Cell} (h : Stream δ D m l v)
    (start : Work δ D m (fun i => acc i []))
    (step : Fast δ (foldEnv D l v acc) (fun u => acc u.i (u.l ++ [u.x]))) :
    Work δ D m (fun i => acc i (l i)) :=
  h.read.fold start (fun _ _ => 1) step (by simpa using h.size)

def Stream.produce {β : Type} {h : I → α → β} {u : I → β → Cell}
    {tail : I → List β} (read : Stream δ D m l v)
    (out : Stream δ D m tail u)
    (make : ∀ {J : Type} {E : Context J} {f : J → I}, Access E D f →
      ∀ {x : J → α}, (∀ j, x j ∈ l (f j)) → Fast δ E (fun j => v (f j) (x j)) →
        Fast δ E (fun j => u (f j) (h (f j) (x j)))) :
    Stream δ D m (fun i => ((l i).map (h i)).reverse ++ tail i) u := by
  let acc := fun i (xs : List α) => serial (u i) ((xs.map (h i)).reverse ++ tail i)
  refine ⟨read.fold (acc:=acc) out.read ?_,?_⟩
  · have a := Access.item D l v acc
    have p := make a (x:=Item.x) Item.mem (foldEnv.item ..)
    refine (p.both (foldEnv.value D l v acc)).eq ?_
    intro j
    simp [acc]
  · simpa using read.size.add out.size

def Stream.revcat {t : I → List α} (h : Stream δ D m l v) (u : Stream δ D m t v) :
    Stream δ D m (fun i => (l i).reverse ++ t i) v := by
  simpa using h.produce (h:=fun _ => id) u (fun _ _ _ z => z)

def Stream.nil (D : Context I) (v : I → α → Cell) (pos : ∀ i, 1 ≤ m i) :
    Stream δ D m (fun _ => []) v :=
  ⟨(Fast.nil D).weaken pos,.le (fun _ => Nat.zero_le _)⟩

def Stream.reverse (h : Stream δ D m l v) :
    Stream δ D m (fun i => (l i).reverse) v := by
  simpa using h.revcat (Stream.nil D v h.read.pos)

def Stream.cat {t : I → List α} (h : Stream δ D m l v) (u : Stream δ D m t v) :
    Stream δ D m (fun i => l i ++ t i) v := by simpa using h.reverse.revcat u

def Stream.map {β : Type} (h : I → α → β) (u : I → β → Cell) (read : Stream δ D m l v)
    (make : ∀ {J : Type} {E : Context J} {f : J → I}, Access E D f →
      ∀ {x : J → α}, (∀ j, x j ∈ l (f j)) → Fast δ E (fun j => v (f j) (x j)) →
        Fast δ E (fun j => u (f j) (h (f j) (x j)))) :
    Stream δ D m (fun i => (l i).map (h i)) u := by
  simpa using (read.produce (h:=h) (Stream.nil D u read.read.pos) make).reverse

def Stream.filter (read : Stream δ D m l v) (pred : I → α → Bool)
    (test : ∀ {J : Type} {E : Context J} {f : J → I}, Access E D f →
      ∀ {x : J → α}, (∀ j, x j ∈ l (f j)) → Fast δ E (fun j => v (f j) (x j)) →
        Test δ E (fun j => pred (f j) (x j) = true)) :
    Stream δ D m (fun i => (l i).filter (pred i)) v := by
  let acc := fun i (xs : List α) => serial (v i) (xs.filter (pred i)).reverse
  have t : Stream δ D m (fun i => ((l i).filter (pred i)).reverse) v := by
    refine ⟨read.fold (acc:=acc) ((Fast.nil D).weaken read.read.pos) ?_,?_⟩
    · have a := Access.item D l v acc
      have x := foldEnv.item (δ:=δ) D l v acc
      have p := test a (x:=Item.x) Item.mem x
      have r := foldEnv.value (δ:=δ) D l v acc
      refine (p.ite (x.both r) r).eq ?_
      intro j
      cases e : pred j.i j.x <;> simp [acc,e]
    · exact read.size.smaller (by intro i; simpa using List.length_filter_le (pred i) (l i))
  simpa using t.reverse

end Two.Machine
