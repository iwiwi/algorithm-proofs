module

public import Diameter.StoredRows
public import Diameter.Sort
public import Diameter.Packing

@[expose] public section

/-!
# Preparing one order for all normalizations on a block

The block has positions zero through r and is followed by n other
positions. The first comparison uses its two ends. The tie comparison
uses one entire normalized complementary string.
-/

namespace Diameter.Envelope

variable {X : Type} {v : X → Nat → Int} {x y z : X} {n r a h : Nat}

theorem Lex.loss {f : X → Nat → Int} {i j : Nat} (le : Lex f n i x y)
    (ij : i ≤ j) (jn : j < n) (lose : f y j < f x j) :
    ∃ k, i ≤ k ∧ k < j ∧ f x k < f y k := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    apply Classical.byContradiction
    intro no
    apply Int.not_le_of_gt lose
    apply le j ij jn
    intro k lo hi
    have bad : ¬f x k < f y k := fun lt => no ⟨k,lo,hi,lt⟩
    have fail : ¬f y k < f x k := by
      intro lt
      obtain ⟨p,b,c,w⟩ := ih k hi lo (by omega) lt
      exact no ⟨p,b,by omega,w⟩
    omega

def Order (key : X → Int) (norm : X → Nat → Int) (n : Nat) (x y : X) :=
  key y < key x ∨ (key y = key x ∧ Lex norm n 0 y x)

variable {key : X → Int} {norm : X → Nat → Int}

theorem Order.total (key : X → Int) (norm : X → Nat → Int) (n : Nat) (x y : X) :
    Order key norm n x y ∨ Order key norm n y x := by
  rcases Int.lt_trichotomy (key y) (key x) with lt|eq|gt
  · exact .inl (.inl lt)
  · rcases Lex.total norm n 0 y x with u|v
    · exact .inl (.inr ⟨eq,u⟩)
    · exact .inr (.inr ⟨eq.symm,v⟩)
  · exact .inr (.inl gt)

theorem Order.trans (u : Order key norm n x y) (v : Order key norm n y z) :
    Order key norm n x z := by
  rcases u with lt|⟨a,b⟩ <;> rcases v with gt|⟨c,d⟩
  · exact .inl (Int.lt_trans gt lt)
  · exact .inl (by omega)
  · exact .inl (by omega)
  exact .inr ⟨c.trans a,d.trans b⟩

def slope (v : X → Nat → Int) (r : Nat) (x : X) := v x r - v x 0
def relative (v : X → Nat → Int) (r : Nat) (x : X) (i : Nat) := v x (r+1+i)-v x r

theorem Order.before (u : Order (slope v r) (relative v r) n x y) :
    Before (diff v x y) r (r+1+n) := by
  unfold Order slope at u
  refine ⟨by unfold diff; omega,?_⟩
  intro ends j rj top lt
  unfold diff at ends lt ⊢
  have lex : Lex (relative v r) n 0 y x := u.resolve_left (by omega) |>.2
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : r+1 ≤ j)
  obtain ⟨p,_,pk,win⟩ := lex.loss (Nat.zero_le k) (by omega) (by unfold relative; omega)
  unfold relative at win
  exact ⟨r+1+p,by omega,by omega,by omega⟩

/-- Actual normalization on the whole block or any subset of it. -/
theorem Order.step (u : Order (slope v r) (relative v r) n x y)
    (circle : Nonalternating (diff v x y) (r+1+n))
    {K : Nat → Prop} {g : X → Int} {w : Nat → Int}
    (inside : ∀ i, K i → i ≤ r)
    (gx : MinimumOn (v x) w K (g x)) (gy : MinimumOn (v y) w K (g y)) :
    Step (fun x j => v x (r+1+j) - g x) n x y := by
  intro j k jk kn win
  dsimp only at win ⊢
  have bracket := minimum_brackets inside gx gy
  have later := ordered_crossing circle u.before bracket (j:=r+1+j) (k:=r+1+k)
    (by omega) (by omega) (by omega) (by unfold diff; omega)
  unfold diff at later
  omega

/-- A root of the doubled string with the endpoint scalar subtracted. -/
structure OrderKey where
  slope : Int
  normalized : Rope
  original : Nat
  deriving Inhabited

namespace OrderKey

def normVal (a h : Nat) (x : OrderKey) (i : Nat) := x.normalized.val 0 h (a+i)

def before (a h n : Nat) (x y : OrderKey) : Meter Bool :=
  if x.slope = y.slope then
    let t := Strings.earlier (Strings.ropes a h) n y.normalized x.normalized 0
    ⟨!t.out,t.work+1⟩
  else ⟨decide (y.slope < x.slope),1⟩

def fee (h n : Nat) := 1 + Strings.compareFee n (Strings.ropeFee h)

variable {xs : List OrderKey} {book : Book}

theorem ordered (snd : book.Sound) (bound : a+n ≤ 2^h)
    (ok : ∀ x ∈ xs, Rope.Ok book h x.normalized) :
    Sort.Ordered (before a h n) (Order OrderKey.slope (normVal a h) n) xs (fee h n) where
  total x _ y _ := Order.total _ _ _ x y
  trans _ _ _ _ _ _ := Order.trans
  correct x mx y my := by
    obtain ⟨e,w⟩ := Strings.earlier_spec (Strings.ropes_ok snd
      (ok y my) (ok x mx) bound) (Nat.zero_le _)
    change (_ ↔ ¬Lex (normVal a h) n 0 y x) at e
    unfold before fee Order
    split
    next eq =>
      simp only [Bool.not_eq_true',eq,Int.lt_irrefl,false_or,true_and]
      exact ⟨by grind,by omega⟩
    next ne =>
      exact ⟨by simp [Ne.symm ne],by dsimp only; omega⟩

theorem sort_rows (snd : book.Sound) (bound : a+n ≤ 2^h)
    (ok : ∀ x ∈ xs, Rope.Ok book h x.normalized) :
    let b := Sort.order (before a h n) xs
    b.out.Perm xs ∧ b.out.Pairwise (Order OrderKey.slope (normVal a h) n) ∧
      b.work ≤ 2 + (Sort.budget (fee h n) (depth xs.length)+2)*xs.length :=
  Sort.order_spec (ordered snd bound ok)

end OrderKey
end Diameter.Envelope
