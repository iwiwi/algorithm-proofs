module

public import Two.Encode

@[expose] public section

variable {δ : Nat}

namespace Two.Machine

open Cell

variable {I α : Type} {D : Context I} {xs : I → List α} {rep : I → α → Cell}
  {m : I → Nat} {acc : I → List α → Cell}

def delta (price : I → List α → Nat) (u : Item xs) :=
  price u.i (u.l ++ [u.x]) - price u.i u.l

theorem delta_le {f : List α → Nat} (all : List α)
    (rise : ∀ l x r, all = l ++ x::r → f l + 1 ≤ f (l++[x]))
    (l r : List α) (e : all = l ++ r) : f l ≤ f all := by
  induction r generalizing l with
  | nil => simp at e; simp [e]
  | cons x r ih =>
    exact Nat.le_trans (Nat.le_trans (Nat.le_succ _) (rise l x r e))
      (ih (l++[x]) (by simpa using e))

def payLoop (D : Context I) (xs : I → List α) (rep : I → α → Cell)
    (acc : I → List α → Cell) (price : I → List α → Nat) : Loop D (Cut xs) where
  root u := u.i
  initial i := ⟨i,[],xs i,rfl⟩
  same _ := rfl
  state u := pair (serial (rep u.i) u.r) (acc u.i u.l)
  potential u := price u.i (xs u.i) - price u.i u.l + 1
  bill u := match u.r with
    | [] => 1
    | x::_ => price u.i (u.l++[x]) - price u.i u.l

def payFold (price : I → List α → Nat)
    (list : Work δ D m (fun i => serial (rep i) (xs i)))
    (start : Work δ D m (fun i => acc i []))
    (step : Work δ (foldEnv D xs rep acc) (delta price)
      (fun u => acc u.i (u.l ++ [u.x])))
    (budget : ∀ i, price i (xs i) - price i [] + 1 ≤ m i) :
    Work δ D m (fun i => acc i (xs i)) := by
  let L := payLoop D xs rep acc price
  have read : Fast δ L.ctx (fun u => pair (serial (rep u.i) u.r) (acc u.i u.l)) :=
    L.stateFast
  apply L.run (out:=foldOut D xs rep acc) (list.both start) budget
  · apply (Fast.isNil read.left).branch
    · let g := @Subtype.val (Cut xs) (fun u => serial (rep u.i) u.r = .nil)
      refine ((read.right.pull g).stop.weaken ?_).eq ?_
      · intro i
        have : (g i).r = [] := (serial_empty ..).mp i.property
        change 1 ≤ L.bill (g i)
        simp [L,payLoop,this]
      · intro i
        have : (g i).r = [] := (serial_empty ..).mp i.property
        change stop (acc (g i).i (g i).l) = foldOut D xs rep acc (g i)
        simp [foldOut,this]
    · let K := {u : Cut xs // ¬ serial (rep u.i) u.r = .nil}
      let g : K → Cut xs := Subtype.val
      have nz (i : K) : (g i).r ≠ [] := fun e => i.property ((serial_empty ..).mpr e)
      let it : K → Item xs := fun i =>
        ⟨(g i).i,(g i).l,(g i).r.head (nz i),(g i).r.tail,
          by rw [List.cons_head_tail]; exact (g i).eq⟩
      have res : Fast δ (L.ctx.pull g) (fun i =>
          pair (rep (it i).i (it i).x) (serial (rep (it i).i) (it i).r)) := by
        apply (read.left.pull g).eq
        intro i
        change serial (rep (g i).i) (g i).r =
          pair (rep (g i).i ((g i).r.head (nz i))) (serial (rep (g i).i) (g i).r.tail)
        rw [← serial_cons, List.cons_head_tail]
      have run := step.reindex (E:=L.ctx.pull g) it
        ((L.base.pull g).both (res.left.both (read.right.pull g))) (fun _ => rfl)
      have go := L.more g ((res.right.weaken run.pos).both run)
      refine (go.weaken ?_).eq ?_
      · rintro ⟨⟨i,l,r,e⟩,hn⟩
        cases r with
        | nil => exact False.elim (hn rfl)
        | cons x r => exact Nat.le_refl _
      · rintro ⟨⟨i,l,r,e⟩,hn⟩
        cases r with
        | nil => exact False.elim (hn rfl)
        | cons x r => rfl
  · have rise (i : I) (l : List α) (x : α) (r : List α) (e : xs i = l ++ x::r) :
        price i l + 1 ≤ price i (l++[x]) := by
      have g := step.pos ⟨i,l,x,r,e⟩
      simp only [delta] at g; omega
    rintro ⟨i,l,r,e⟩
    cases r with
    | nil =>
      simp at e
      left
      simp [foldOut,L,payLoop,e]
    | cons x r =>
      right
      have hx : xs i = l++[x]++r := by simpa using e
      refine ⟨⟨i,l++[x],r,hx⟩,rfl,rfl,?_⟩
      have := delta_le _ (rise i) _ _ hx
      have := rise i l x r e
      simp only [L,payLoop]; omega

def Work.pay (price : I → List α → Nat)
    (list : Work δ D m (fun i => serial (rep i) (xs i)))
    (start : Work δ D m (fun i => acc i []))
    (step : Work δ (foldEnv D xs rep acc) (delta price)
      (fun u => acc u.i (u.l ++ [u.x])))
    (budget : Budget D m (fun i => price i (xs i) - price i [] + 1)) :
    Work δ D m (fun i => acc i (xs i)) := by
  let n := fun i => m i + (price i (xs i) - price i [] + 1)
  have a : ∀ i, m i ≤ n i := fun _ => Nat.le_add_right _ _
  exact (payFold price (list.weaken a) (start.weaken a) step
    (fun _ => Nat.le_add_left _ _)).adjust ((Budget.self D m).add budget)

end Two.Machine
