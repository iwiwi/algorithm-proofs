module
public import Two.Frontier.Round

@[expose] public section
namespace Two.Label.Shelf
open Machine Cell

variable {I : Type} {D : Context I}
  {s : I → Shelf} {b : I → Bool} {xs l : I → List Ticket}

def View.play (v : View 1 D s) (r : ∀ i, (s i).Recipe (b i) (xs i) (l i))
    (u : Fast 2 D (fun i => bit (b i))) (a : Fast 2 D (fun i => serial Ticket.cell (xs i)))
    {n : Nat} (k : ∀ i, (xs i).length=n) :
    Work 2 D (fun i => (play (b i) (xs i) (s i)).fee)
      (fun i => (play (b i) (xs i) (s i)).cell) := by
  induction n generalizing I with
  | zero =>
    have q : xs=fun _ => [] := funext (fun i => List.length_eq_zero_iff.mp (k i))
    rw [q]
    exact (v.read.both (Fast.nil _)).raiseTo 2
  | succ n ih =>
    have p : ∀ i, xs i≠[] := fun i => List.ne_nil_of_length_eq_add_one (k i)
    let t := fun i => (xs i).head (p i)
    let y := fun i => (xs i).tail
    have eq : xs=fun i => t i::y i := funext (fun i => (List.cons_head_tail (p i)).symm)
    let m := fun i => Mark.mk (t i) (b i)
    let x := fun i => Shelf.step (m i) (s i)
    let z := fun i => Shelf.play (b i) (y i) (x i).tree
    let fee := fun i => (x i).fee+(z i).fee
    have h : ∀ i, (s i).Recipe (b i) (t i :: y i) (l i) := by rw [eq] at r; exact r
    have read := seeHead a p
    have w : Marker 2 D m := ⟨read.1.both u,fun i => (r i).small _ (List.head_mem (p i))⟩
    have q := v.step w (fun i => (h i).legal.1) (fun i => (h i).legal.2)
    rw [eq]
    apply (q.weaken (n:=fee) (fun _ => Nat.le_add_right ..)).save 1
    intro E j f
    have f' : Fast 1 E (fun i => pair (x i).tree.bytes (serial Ticket.cell (x i).affected)) := f
    have next : View 1 E (fun i => (x i).tree) := by
      refine ⟨fun i => (h i).first.good,?_,?_,f'.left⟩
      · exact (v.level.atCtx j).eq (fun i => congrArg Nat.cast (h i).first.height.symm)
      · exact (v.small.atCtx j).mono (fun i => Nat.le_of_eq (h i).first.height)
    have lp : ∀ i, (y i).length=n := by intro i; simp [y,k]
    have g := ih next (fun i => (h i).tail) (u.atCtx j) (read.2.atCtx j) lp
    apply (g.weaken (n:=fee) (fun _ => Nat.le_add_left ..)).save 1
    intro F jj f''
    have f₁ : Fast 1 F (fun i => pair (z i).tree.bytes (serial Ticket.cell (z i).affected)) := f''
    have pos : ∀ i, 1≤fee i := fun i =>
      Nat.le_trans (q.pos i) (Nat.le_add_right ..)
    have aa : Stream 1 F fee (fun i => (x i).affected) (fun _ => Ticket.cell) :=
      ⟨(f'.right.atCtx jj).weaken pos,Budget.le (fun i =>
        Nat.le_trans (Nat.le_trans (Nat.le_succ _) (h i).first.len) (Nat.le_add_right ..))⟩
    have bb : Stream 1 F fee (fun i => (z i).affected) (fun _ => Ticket.cell) :=
      ⟨f₁.right.weaken pos,Budget.le (fun i =>
        Nat.le_trans (Nat.le_trans (Nat.le_succ _) (h i).tail.play.len) (Nat.le_add_left ..))⟩
    exact ((f₁.left.weaken pos).both (aa.cat bb).read).raiseTo 2

end Two.Label.Shelf
