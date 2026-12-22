module
public import Planar.SLabels

@[expose] public section

namespace Planar.SCPU.Trace
open Cell QFast
open scoped Classical

variable {I : Type} {G : Ctx I} {A : I → Type} {e : (i : I) → A i → Nat}
    {b : (i : I) → Book (A i)} {W k : I → Nat}

structure State (b : (i : I) → Book (A i)) (W k : I → Nat) where
  i : I
  x : Hub
  j : Nat
  le : j ≤ k i
  ok : Safe (b i) j (W i) x

abbrev S (b : (i : I) → Book (A i)) (W k : I → Nat) := State b W k

def top (s : S b W k) := (b s.i).top s.x
def more (s : S b W k) := decide (0 < s.j) && (top s).isSome
abbrev Live (b : (i : I) → Book (A i)) (W k : I → Nat) := {s : S b W k // more s = true}
def first (s : Live b W k) : A s.val.i × Nat :=
  (top s.val).get (Bool.and_eq_true_iff.mp s.property).2

theorem hit (s : Live b W k) : (b s.val.i).top s.val.x = some (first s) :=
  (Option.some_get _).symm
theorem fuel (s : Live b W k) : s.val.j-1+1 = s.val.j := by
  have := of_decide_eq_true (Bool.and_eq_true_iff.mp s.property).1
  omega

theorem live_safe (s : Live b W k) : Safe (b s.val.i) (s.val.j-1+1) (W s.val.i) s.val.x := by
  rw [fuel];exact s.val.ok

noncomputable def jobs (s : Live b W k) := (b s.val.i).index (first s).1
noncomputable def nextHub (s : Live b W k) := (b s.val.i).batch (first s).2 (jobs s) s.val.x
def Books (b : (i : I) → Book (A i)) := ∀ i, ∃ h, (b i).valid h

noncomputable def next (t : Books b) (s : Live b W k) : S b W k :=
  ⟨s.val.i,nextHub s,s.val.j-1,Nat.le_trans (Nat.sub_le ..) s.val.le,
    (live_safe s).next (t _).choose_spec (hit s)⟩

noncomputable def val (e : (i : I) → A i → Nat) (s : S b W k) :=
  marks (e s.i) (path (b s.i) s.j s.x)
noncomputable def bill (s : S b W k) := if h : more s = true then (jobs ⟨s,h⟩).length else 0
noncomputable def cost (s : S b W k) := 1+s.j+moves (b s.i) s.j s.x

theorem unfold_path (s : Live b W k) : path (b s.val.i) s.val.j s.val.x =
    first s :: path (b s.val.i) (s.val.j-1) (nextHub s) := by
  conv => lhs;arg 2;rw [←fuel s]
  exact step (hit s) _

theorem value_next (e : (i : I) → A i → Nat) (t : Books b) (s : Live b W k) :
    Trie.set (val e (next t s)) (e s.val.i (first s).1) (nat (first s).2) = val e s.val := by
  unfold val;rw [unfold_path s];rfl

theorem leaf (e : (i : I) → A i → Nat) (s : S b W k) (p : more s = false) :
    val e s = nil := by
  unfold val
  by_cases h : s.j = 0
  · rw [h];rfl
  · have q : (b s.i).top s.x = none := by
      simpa [more,top,Nat.pos_of_ne_zero h] using p
    rw [stop q];rfl

theorem payment (t : Books b) (s : Live b W k) :
    bill s.val+1+cost (next t s) ≤ cost s.val := by
  rw [bill,dite_eq_left s.property]
  have y : moves (b s.val.i) s.val.j s.val.x =
      (jobs s).length + moves (b s.val.i) (s.val.j-1) (nextHub s) := by
    unfold moves;rw [unfold_path s,List.map_cons,Credit.total];rfl
  simp only [cost,next,y]
  have := fuel s
  let m := moves (b s.val.i) (s.val.j-1) (nextHub s)
  change (jobs s).length+1+(1+(s.val.j-1)+m) ≤ 1+s.val.j+((jobs s).length+m)
  omega

theorem enough (s : S b W k) : cost s ≤ 1+k s.i+(b s.i).volume :=
  Nat.add_le_add (Nat.add_le_add_left s.le _) s.ok.notice

def ctx (G : Ctx I) (b : (i : I) → Book (A i)) (W k : I → Nat) :=
  (G.use (State.i (b:=b) (W:=W) (k:=k))).extend
    (fun s => pair (nat s.j) (Bank.full (b s.i) s.x))

theorem access (G : Ctx I) (b : (i : I) → Book (A i)) (W k : I → Nat) :
    Ctx.Access G (ctx G b W k) State.i := Ctx.extend_access ..

theorem idx (u : G.Count k) :
    (ctx G b W k).Idx State.j :=
  ⟨(ctx G b W k).here.right.left,(u.pull (access ..)).mono State.le⟩

theorem ready (u : G.Catalog e b) (d : G.Count W) (k : I → Nat) :
    (ctx G b W k).Central (A:=fun s => A s.i) (fun s => e s.i) (fun s => b s.i)
      State.x (fun s => W s.i) :=
  ⟨u.pull (access ..),d.pull (access ..),(ctx G b W k).here.right.right,
    fun v => v.ok.bank⟩

abbrev turn (G : Ctx I) (b : (i : I) → Book (A i)) (W k : I → Nat) :=
  (ctx G b W k).use (Subtype.val : Live b W k → _)

theorem live (u : G.Catalog e b) (d : G.Count W) (k : I → Nat) :
    (turn G b W k).Idx (fun s => e s.val.i (first s).1) ∧
    (turn G b W k).Idx (fun s => (first s).2) := by
  have h := (ready u d k).top.pull (Ctx.Access.use _ (Subtype.val : Live b W k → _))
  refine ⟨h.row.same ?_,h.col.same ?_⟩
  all_goals intro s;simp only [hit];rfl

theorem submit (u : G.Catalog e b) (d : G.Count W) (o : G.Count k)
    (dir : G.Fast (fun i => directory (e i) (b i)))
    (inj : ∀ i x y, e i x = e i y → x = y) :
    (turn G b W k).Paid (fun s => (ctx G b W k).env (next u.valid s)) (fun s => bill s.val) := by
  let H := turn G b W k
  have f : Ctx.Access (ctx G b W k) H Subtype.val := Ctx.Access.use ..
  have a := (access G b W k).comp f
  obtain ⟨i,j⟩ := live u d k
  have q : H.Fast (fun s => seq key (jobs s)) :=
    ((dir.pull a).get i).same (fun s => find_directory _ _ (inj _))
  have z := (ready u d k).pull f
  have batch := z.batch j (fun s => ((live_safe s).jobs (hit s)).1) q
    (fun s => ((live_safe s).jobs (hit s)).2)
  have y := ((idx (b:=b) (W:=W) o).pull f).sub (Ctx.Idx.const _ 1)
  exact (a.env.paid _).pair ((y.1.paid _).pair
    (batch.le (by intro v;simp [bill,v.property])))

theorem run (u : G.Catalog e b) (d : G.Count W) (o : G.Count k)
    (dir : G.Fast (fun i => directory (e i) (b i)))
    (inj : ∀ i x y, e i x = e i y → x = y) :
    (ctx G b W k).Paid (val e) cost := by
  let K := ctx G b W k
  have cur := ready u d k
  have test : K.Test more := (((Ctx.Idx.const K 0).lt (idx o)).and cur.top.present).same
    (by intro s;dsimp only [top,more,Sheet.tag];cases (b s.i).top s.x <;> rfl)
  refine Ctx.unroll (s:=bill) test (next u.valid) (submit u d o dir inj)
    ?_ ?_ (fun _ => rfl) (payment _) ?_
  · apply Ctx.Fast.paid
    exact (K.on (fun s => more s = false)).null.same (fun v => (leaf e v.val v.property).symm)
  · obtain ⟨i,j⟩ := live u d k
    let L := turn G b W k
    let Y := fun s : Live b W k => val e (next u.valid s)
    exact (((L.localVal Y).put (i.ext Y) (j.1.ext Y)).same (value_next e u.valid)).paid _
  · intro s p
    simp [bill,p,cost];omega

end Planar.SCPU.Trace
