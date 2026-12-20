module

public import Interval.LiveRelocate

@[expose] public section

namespace Interval.Live
open Direct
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

def current : Frames τ → Spine τ
  | [] => .empty
  | b :: _ => b.patch.main

def report (s : Frames τ) := ((current s).read .bot).count

def Chain (X : Times τ) (t : Tree τ) : Nat → Frames τ → Pool τ.T → Nat → Prop
  | _, [], p, c => Region X none t p ∧ p = [] ∧ c = 0
  | a, b :: bs, p, c =>
    Region X none t p ∧
    ∃ f A cl cb, Chain X t (a+2^b.rank) bs (older X f p) cb ∧
      Layer X none t p f b.patch A cl ∧
      A.length ≤ (localJobs X f p).length + 2*a ∧ c = cl + cb

variable {X : Times τ} {t : Tree τ} {a c : Nat} {s : Frames τ}
  {p q : Pool τ.T} {f : Fresh}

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
  have v := ch.index.root.read (y := .bot) True.intro (Nat.le_refl _)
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

theorem Chain.listing {d : Nat} (ch : Chain X t a s p c) (short : t.height ≤ Direct.height d) :
    listing s ≤ 1 + 2*s.length + Direct.factor d * p.length := by
  induction s generalizing a p c with
  | nil => simp [Live.listing]
  | cons b bs ih =>
    obtain ⟨_,f,A,cl,cb,base,layer,_⟩ := ch
    have down := ih base
    have sum := split_length X f p
    have payload := layer.here.payload
    have bill := payload.bill
    have count := payload.count_eq
    have le : 3*(t.height+1)+1 ≤ Direct.factor d := by unfold Direct.factor Direct.height at *; omega
    have cap := Nat.mul_le_mul_right (localJobs X f p).length le
    rw [Nat.add_mul,Nat.one_mul] at cap
    rw [Live.listing,List.length_cons,← sum,Nat.mul_add (Direct.factor d)]
    omega


def reportCost (s : Frames τ) := getCost (current s).top (current s).starts .bot

theorem Chain.report_time {w : Params} (ch : Chain X t a s p c)
    (world : World w X) (short : t.height ≤ Direct.height w.w) :
    reportCost s ≤ 20*line w := by
  have v := ch.index.root
  have u : Cheap w (current s).top (current s).starts :=
    ⟨Tick.bound world ch.zone.axis.point v.page.valid,Nat.le_trans v.short short⟩
  exact u.inspections _

structure Update (τ : Domain) where
  frames : Frames τ
  work : Nat
  heap : Nat
  temp : Nat

end Interval.Live
