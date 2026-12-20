module

public import Interval.PhysOwner

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Phys

def index (h : Heap τ) (l r t : Ptr τ) := push h .index {a:=l,b:=r,c:=t}

def directory (h : Heap τ) (x : Token τ) (l r : Ptr τ) :=
  push h (.locator (later (limit h l) (limit h r)) (.center x.time)) {a:=l,b:=r}

variable {h : Heap τ} {p q a : Ptr τ} {s t : IndexTree τ}
  {l r : Locator τ} {e : Rope τ} {B d : Nat}

theorem index_ok (ok : Clean B h) (left : NamesI h p s) (right : NamesI h q t)
    (root : NamesR h a e) (z : Width.Page d e) (le : d ≤ B) :
    Grows B h (index h p q a).mem 1 ∧
    NamesI (index h p q a).mem (index h p q a).value (.node e s t) := by
  let c : Cell τ := ⟨.index,{a:=p,b:=q,c:=a}⟩
  have m := ok.push c ⟨left.prior,right.prior,root.prior,trivial,trivial,trivial⟩
    ⟨trivial,atom_index left _,atom_index right _,atom_rope root z le,trivial,trivial,trivial⟩
  exact ⟨m,.index List.getElem?_concat_length (m.lift left) (m.lift right) (m.lift root)⟩

theorem directory_ok (ok : Clean B h) (x : Token τ) (left : NamesD h p l) (right : NamesD h q r)
    (i : Directory l) (j : Directory r) :
    Grows B h (directory h x p q).mem 1 ∧
    NamesD (directory h x p q).mem (directory h x p q).value (.fork (.center x.time) l r) := by
  let c : Cell τ := ⟨.locator (later l.limit r.limit) (.center x.time),{a:=p,b:=q}⟩
  have m := ok.push c ⟨left.prior,right.prior,trivial,trivial,trivial,trivial⟩
    ⟨⟨i.limit.later j.limit,show 1 ≤ 2 by decide⟩,atom_dir left i _,atom_dir right j _,
      trivial,trivial,trivial,trivial⟩
  rw [directory,limit_eq left,limit_eq right]
  exact ⟨m,.locator List.getElem?_concat_length (m.lift left) (m.lift right)⟩

/-- A temporary parent consists of two addresses in registers. -/
def onPair (h : Heap τ) (p q : Ptr τ) (x : Point τ) : Proc (Option (Point τ)) :=
  if x.lt (limit h p) then descend (locate h x (h.length+1) p)
  else descend (locate h x (h.length+1) q)

theorem onPair_eq (ord : RAM.Ordered h) (left : NamesD h p l) (right : NamesD h q r)
    (k x : Point τ) : onPair h p q x = Eval.locate x (.fork k l r) := by
  simp only [onPair,Locator.fork,Eval.locate,limit_eq left,locate_eq ord left (ample left),
    locate_eq ord right (ample right)]

def tall (h : Heap τ) (u v : Region τ) : Proc Bool :=
  let f := onPair h u.main.starts v.main.starts
  let a := f .bot
  match a.value with
  | none => ⟨false,a.code⟩
  | some r =>
    let b := f r
    ⟨b.value.isSome,a.code ⋄ b.code⟩

variable {u v : Region τ} {i j : Book τ} {m : Two τ} {y : Table τ} {n : Nat}

theorem tall_eq (ord : RAM.Ordered h) (left : RegionRep h u i) (right : RegionRep h v j)
    (x : Token τ) : tall h u v = Eval.high (combineStarts x i j) := by
  have f : onPair h u.main.starts v.main.starts =
      (fun a => Eval.locate a (combineStarts x i j)) :=
    funext (onPair_eq ord left.main.starts right.main.starts (.center x.time))
  simp only [tall,f,Eval.high]
  cases (Eval.locate .bot (combineStarts x i j)).value <;> rfl

def parent (h : Heap τ) (x : Token τ) (m : Two τ) (u v : Region τ) : Op τ (Region τ) :=
  let a := index h u.main.tree v.main.tree m.full
  let b := directory a.mem x u.main.starts v.main.starts
  let c := index b.mem u.mask v.mask m.mask
  let d := directory c.mem x u.ends v.ends
  let e := pair d.mem u.bag v.bag
  .same e.mem ⟨⟨a.value,b.value⟩,c.value,d.value,e.value⟩

theorem parent_ok {L R : Tree τ} (ok : Clean B h) (lim : n ≤ B) (le : leaves L+leaves R ≤ B)
    (x : Token τ) (table : TwoRep h m y) (data : Data (leaves L+leaves R) y)
    (left : RegionRep h u i) (right : RegionRep h v j)
    (a : Board n L i) (b : Board n R j) :
    let z := parent h x m u v
    Grows B h z.mem 5 ∧ RegionRep z.mem z.value (.fork x y i j) := by
  obtain ⟨g,t⟩ := index_ok ok left.main.tree right.main.tree table.full data.full le
  obtain ⟨f,s⟩ := directory_ok g.clean x (g.lift left.main.starts)
    (g.lift right.main.starts) a.here.main.starts b.here.main.starts
  have k := g.add f
  obtain ⟨z,w⟩ := index_ok f.clean (k.lift left.mask) (k.lift right.mask)
    (k.lift table.mask) data.mask le
  have r := k.add z
  obtain ⟨c,d⟩ := directory_ok z.clean x (r.lift left.ends) (r.lift right.ends)
    a.here.ends b.here.ends
  have o := r.add c
  obtain ⟨e,p⟩ := pair_ok c.clean lim (o.lift left.bag) a.here.slots
    (o.lift right.bag) b.here.slots (Nat.le_trans (Nat.add_le_add a.here.count b.here.count) le)
  exact ⟨o.add e,⟨⟨(f.add (z.add (c.add e))).lift t,(z.add (c.add e)).lift s⟩,
    (c.add e).lift w,e.lift d,p⟩⟩

end Phys
end Interval.Live
