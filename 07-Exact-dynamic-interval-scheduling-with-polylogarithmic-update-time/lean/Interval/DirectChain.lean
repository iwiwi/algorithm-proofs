module

public import Interval.Relocate

@[expose] public section

/-! The live jobs in each frame are stored by its sparse owner tree.
The logical list p is finish-ordered. No call sorts it at an edit. -/
namespace Interval.Direct
open OrderedKeys (Tree Token finish)

variable {τ : Domain}

structure Frame (τ : Domain) where
  rank : Nat
  patch : Book τ

abbrev Frames (τ : Domain) := List (Frame τ)

def Frame.items (b : Frame τ) := b.patch.bag.jobs

def members : Frames τ → Pool τ.T
  | [] => []
  | b :: bs => b.items ++ members bs

def listing : Frames τ → Nat
  | [] => 1
  | b :: bs => 1 + b.patch.bag.cost + b.patch.bag.count + listing bs

def current : Frames τ → IndexTree τ
  | [] => .empty
  | b :: _ => b.patch.full

def report (s : Frames τ) := ((current s).top.read .bot).count

def height (d : Nat) := 3*(d+2)
def factor (d : Nat) := 512*(d+1)

theorem factor_covers (d : Nat) :
    unit (height d)+height d+10 ≤ factor d := by
  unfold factor unit height Fast.fee
  omega

def Chain (X : Times τ) (t : Tree τ) : Nat → Frames τ → Pool τ.T → Nat → Prop
  | _, [], p, c => Region X none t p ∧ p = [] ∧ c = 0
  | a, b :: bs, p, c =>
    Region X none t p ∧
    ∃ f A cl cb, Chain X t (a+2^b.rank) bs (older X f p) cb ∧
      Layer X none t p f b.patch A cl ∧
      A.length ≤ (localJobs X f p).length + 2*a ∧ c = cl + cb

structure Fits (X : Times τ) (t : Tree τ) (xs : Pool τ.T) : Prop where
  keys : Distinct xs
  seen : Seen X xs
  holds : ∀ i ∈ xs, finish i ∈ t.elements

variable {X : Times τ} {t : Tree τ} {a c : Nat} {s : Frames τ}
  {p q : Pool τ.T} {f : Fresh}

theorem Fits.perm (h : Fits X t p) (e : p.Perm q) : Fits X t q :=
  ⟨h.keys.perm e, fun _ m => h.seen _ (e.symm.subset m),
    fun _ m => h.holds _ (e.symm.subset m)⟩

theorem Fits.region (h : Fits X t p) (axis : Axis X none t) (o : InOrder p) :
    Region X none t p :=
  ⟨axis,h.seen,o,fun _ m => .inr (h.holds _ m)⟩

theorem split_perm (X : Times τ) (f : Fresh) (p : Pool τ.T) :
    (localJobs X f p ++ older X f p).Perm p := List.filter_append_perm _ _

theorem split_length (X : Times τ) (f : Fresh) (p : Pool τ.T) :
    (localJobs X f p).length + (older X f p).length = p.length := by
  rw [← List.length_append]
  exact (split_perm X f p).length_eq

theorem ord_jobs (o : InOrder p) (X : Times τ) (f : Fresh) :
    InOrder (localJobs X f p) := o.filter _

theorem Chain.zone (ch : Chain X t a s p c) : Region X none t p := by
  cases s <;> exact ch.1

theorem Chain.index (ch : Chain X t a s p c) : Index X none t p (current s) := by
  cases s with
  | nil =>
    rw [ch.2.1]; exact Index.empty ..
  | cons b bs =>
    obtain ⟨_,_,_,_,_,_,layer,_⟩ := ch
    exact layer.index

theorem Chain.answer (ch : Chain X t a s p c) : MaximumPacking p (report s) := by
  have z := ch.zone
  have v := ch.index.root.look (x := .bot) True.intro (Nat.le_refl _)
  rw [report, v.count]
  exact z.seen.optimal (scan_optimal z.sorted _)

theorem Chain.perm (ch : Chain X t a s p c) : (members s).Perm p := by
  induction s generalizing a p c with
  | nil => rw [ch.2.1]; exact .nil
  | cons b bs ih =>
    obtain ⟨zone, f, A, cl, cb, base, layer, _⟩ := ch
    rw [members,Frame.items,layer.here.payload.items (ord_jobs zone.order X f)]
    exact ((ih base).append_left _).trans (split_perm X f p)

theorem Chain.later {a' : Nat} (ch : Chain X t a s p c) (aa : a ≤ a') :
    Chain X t a' s p c := by
  induction s generalizing a a' p c with
  | nil => exact ch
  | cons b bs ih =>
    obtain ⟨z,f,A,cl,cb,base,layer,cap,eq⟩ := ch
    exact ⟨z,f,A,cl,cb,ih base (by omega),layer,by omega,eq⟩

theorem Chain.listing {d : Nat} (ch : Chain X t a s p c) (short : t.height ≤ height d) :
    listing s ≤ 1 + 2*s.length + factor d * p.length := by
  induction s generalizing a p c with
  | nil => simp [Direct.listing]
  | cons b bs ih =>
    obtain ⟨_,f,A,cl,cb,base,layer,_⟩ := ch
    have down := ih base
    have sum := split_length X f p
    have payload := layer.here.payload
    have bill := payload.bill
    have count := payload.count_eq
    have le : 3*(t.height+1)+1 ≤ factor d := by unfold factor height at *; omega
    have cap := Nat.mul_le_mul_right (localJobs X f p).length le
    rw [Nat.add_mul,Nat.one_mul] at cap
    rw [Direct.listing,List.length_cons,← sum,Nat.mul_add (factor d)]
    omega

structure Update (τ : Domain) where
  frames : Frames τ
  work : Nat

def push (w : Params) (t : Tree τ) (r : Nat) (xs : Pool τ.T) (s : Frames τ) : Update τ :=
  let v := build w none t xs (current s)
  ⟨⟨r,v.patch⟩ :: s,1+v.work⟩

variable {w : Params} {xs : Pool τ.T}

theorem push_ok (r : Nat) (world : World w X) (short : t.height ≤ height w.w)
    (ch : Chain X t (2^r) s p c) (fit : Fits X t (xs ++ p)) :
    ∃ q c', Chain X t 0 (push w t r xs s).frames q c' ∧ q.Perm (xs ++ p) ∧
      (build w none t xs (current s)).patch.bag.jobs.length = xs.length ∧
      (push w t r xs s).work + c' ≤ c + 2 + factor w.w * xs.length := by
  let q := arrange (xs++p)
  have perm := arrange_perm (xs++p)
  have reg := (fit.perm perm.symm).region ch.zone.axis (arrange_order fit.keys)
  obtain ⟨f, localPerm, orig⟩ := split_color fit.keys perm X
  have same : older X f q = p := (reg.older f).order.unique ch.zone.order orig
  have prev : Chain X t (0+2^r) s (older X f q) c := by rw [Nat.zero_add,same]; exact ch
  obtain ⟨cl,layer,bill⟩ := build_ok world reg prev.index localPerm.symm short
  refine ⟨q,cl+c,⟨reg,f,_,cl,c,prev,layer,?_,rfl⟩,perm,?_,?_⟩
  · rw [anchors_length]; exact Nat.le_add_right ..
  · rw [layer.here.payload.items (ord_jobs reg.order X f),localPerm.length_eq]
  · rw [localPerm.length_eq] at bill
    have le : Fast.fee (height w.w) ≤ factor w.w := by
      have := factor_covers w.w
      unfold unit at this
      omega
    have := Nat.mul_le_mul_right xs.length le
    simp only [push]
    omega

end Interval.Direct
