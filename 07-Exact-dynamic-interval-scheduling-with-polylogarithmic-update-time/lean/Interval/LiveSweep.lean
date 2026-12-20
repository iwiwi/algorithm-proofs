module

public import Interval.LiveCopyPage

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Tree Token)
variable {τ : Domain}


structure Sweep (τ : Domain) where
  patch : Book τ
  cost : Nat

/-- During evacuation the second input always points into the new
arena. No old page is installed at a leaf. -/
def sweep : Tree τ → Book τ → Spine τ → Sweep τ
  | .empty, u, s =>
    match u.bag with
    | .one i => ⟨.single i,1⟩
    | _ => ⟨reuse s,1⟩
  | .node _ x l r, u, s =>
    if u.bag.count = 0 then ⟨reuse s,1⟩
    else
      let a := sweep l u.left s.left
      let b := sweep r u.right s.right
      let y := copyPage u.top.table s.top
      ⟨.fork x y.page a.patch b.patch,1+a.cost+b.cost+y.work⟩

variable {X : Times τ} {z : Fence τ} {t l r : Tree τ} {x : Token τ}
  {p : Pool τ.T} {s : Spine τ} {u : Book τ} {f : Fresh} {c : Nat} {A : List Nat}

theorem sweep_leaf (reg : Region X z .empty p)
    (old : Layer X z .empty p f u A c) (idx : Index X z .empty (older X f p) s) :
    Layer X z .empty p f (sweep .empty u s).patch A c ∧
    Bill X f z .empty [] p A.length (sweep .empty u s).cost := by
  have h := old.here
  rw [sweep]
  rcases h.payload with ⟨blank,no⟩|⟨i,e,one⟩
  · rw [blank]
    exact ⟨old.reuse_old no idx,.idle (Nat.le_refl _)⟩
  rw [e]
  have mem := (List.mem_filter.mp (show i ∈ localJobs X f p from one ▸ List.mem_singleton_self _)).1
  have eq := reg.single mem
  have hi := reg.seen i mem
  refine ⟨⟨⟨h.above,h.contains,blank_ok reg.regular (Compact.gap reg).1,
    ?_,?_,⟨Nat.le_refl _,Nat.le_refl _⟩,.inr ⟨i,rfl,one⟩⟩,old.2⟩,.idle (Nat.le_refl _)⟩
  · rw [eq]; exact .job hi
  · rw [one]; exact .job hi

theorem sweep_ok (reg : Region X z t p) (old : Layer X z t p f u A c)
    (idx : Index X z t (older X f p) s) :
    Layer X z t p f (sweep t u s).patch A c ∧
    Bill X f z t [] p A.length (sweep t u s).cost := by
  induction t generalizing z p u s A c with
  | empty => exact sweep_leaf reg old idx
  | node m x l r il ir =>
    rw [sweep]
    have count := old.here.payload.count_eq
    split
    next none =>
      exact ⟨old.reuse_old (List.eq_nil_of_length_eq_zero (by omega)) idx,.idle (Nat.le_refl _)⟩
    next someJobs =>
      obtain ⟨here,L,R,cl,cr,left,right,sub,eq⟩ := old
      have a := idx.left
      have b := idx.right
      rw [older_lower] at a
      rw [older_upper] at b
      obtain ⟨sl,bl⟩ := il reg.left left a
      obtain ⟨sr,br⟩ := ir reg.right right b
      have lower := (reg.older f).regular
      have src := idx.root.page
      rw [image_base] at lower src
      have room := here.contains.size
      rw [anchors_length] at room
      have pos : 0 < A.length := by omega
      obtain ⟨good,charge,cost⟩ := copyPage_ok here.data reg.sorted reg.regular lower src pos
      rw [eq]
      refine ⟨Layer.fork reg sl sr good here.above sub, Bill.fork bl br ?_ pos charge ?_⟩
      · rw [← List.length_append]; exact sub.size
      · dsimp only; rw [cost]; exact Nat.le_refl _

end Interval.Live
