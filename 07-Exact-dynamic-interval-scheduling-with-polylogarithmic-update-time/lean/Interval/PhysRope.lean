module

public import Interval.PhysArena

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
variable {τ : Domain}

namespace Phys

/-- A bounded, single-cell view. In particular its children are
addresses or literals, never recursively unfolded values. -/
inductive Branch (τ : Domain) where
  | run (v : Tag τ)
  | node (ht : Nat) (edge sample : Tag τ) (k : Point τ) (l r : Ptr τ)

def peek (h : Heap τ) : Ptr τ → Branch τ
  | .flat v => .run v
  | .addr i =>
    match h[i]? with
    | some ⟨.rope ht e s k,q⟩ => .node ht e s k q.a q.b
    | _ => .run none
  | _ => .run none

def ht (h : Heap τ) (p : Ptr τ) : Nat :=
  match peek h p with
  | .run _ => 0
  | .node n .. => n

def edge (h : Heap τ) (p : Ptr τ) : Tag τ :=
  match peek h p with
  | .run v | .node _ v .. => v

def sample (h : Heap τ) (p : Ptr τ) : Tag τ :=
  match peek h p with
  | .run v | .node _ _ v .. => v

variable {B d k : Nat} {h : Heap τ} {p q : Ptr τ} {l r t : Rope τ}

theorem ht_eq (a : NamesR h p t) : ht h p = t.height := by
  cases a with
  | flat => rfl
  | rope get _ _ => simp only [ht,peek,get]; rfl

theorem edge_eq (a : NamesR h p t) : edge h p = t.edge := by
  cases a with
  | flat => rfl
  | rope get _ _ => simp only [edge,peek,get]; rfl

theorem sample_eq (a : NamesR h p t) : sample h p = t.sample := by
  cases a with
  | flat => rfl
  | rope get _ _ => simp only [sample,peek,get]; rfl

theorem height_room (ok : Clean B h) (a : NamesR h p t) : t.height ≤ h.length := by
  cases a with
  | flat => exact Nat.zero_le _
  | rope get _ _ =>
    have i := (List.getElem?_eq_some_iff.mp get).choose
    have c := (ok.size _ _ get).1
    exact Nat.le_trans c.1 i

theorem atom_rope (a : NamesR h p t) (small : Width.Page d t) (le : d ≤ B) : Atom B p := by
  cases a with
  | flat => exact small.edge.mono le
  | rope => trivial

structure Wrote (B d : Nat) (h : Heap τ) (z : Op τ (Ptr τ))
    (t : Rope τ) (space : Nat) : Prop where
  grow : Grows B h z.mem space
  root : NamesR z.mem z.value t
  page : Width.Page d t

theorem Wrote.le {z : Op τ (Ptr τ)} {i j : Nat} (a : Wrote B d h z t i) (n : i ≤ j) :
    Wrote B d h z t j := ⟨a.grow.le n,a.root,a.page⟩

theorem Wrote.pre {g : Heap τ} {z : Op τ (Ptr τ)} {i j r : Nat}
    (a : Wrote B d g z t j) (grows : Grows B h g i) (n : i+j ≤ r) :
    Wrote B d h z t r := ⟨(grows.add a.grow).le n,a.root,a.page⟩

def fork (h : Heap τ) (x : Point τ) (p q : Ptr τ) :=
  push h (.rope (max (ht h p) (ht h q)+1) (edge h q)
    (Rope.pick (sample h p) (sample h q)) x) {a:=p,b:=q}

theorem fork_ok (ok : Clean B h) (le : d ≤ B) {x : Point τ} (key : Side x)
    (a : NamesR h p l) (b : NamesR h q r)
    (u : Width.Page d l) (v : Width.Page d r) :
    Wrote B d h (fork h x p q) (Rope.fork x l r) 1 := by
  have hl := height_room ok a
  have hr := height_room ok b
  let c : Cell τ := ⟨.rope (max l.height r.height+1) r.edge
    (Rope.pick l.sample r.sample) x,{a:=p,b:=q}⟩
  have order : c.refs.prior h.length :=
    ⟨a.prior,b.prior,trivial,trivial,trivial,trivial⟩
  have fit : Sized B h.length c :=
    ⟨⟨by omega,v.edge.mono le,(u.sample.pick v.sample).mono le,key⟩,
      atom_rope a u le,atom_rope b v le,trivial,trivial,trivial,trivial⟩
  have g := ok.push c order fit
  rw [fork,ht_eq a,ht_eq b,edge_eq b,sample_eq a,sample_eq b]
  exact ⟨g,.rope List.getElem?_concat_length (g.lift a) (g.lift b),u.fork v key⟩

end Phys
end Interval.Live
