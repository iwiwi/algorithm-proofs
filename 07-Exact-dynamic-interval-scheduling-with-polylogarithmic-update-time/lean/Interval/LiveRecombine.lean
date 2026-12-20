module

public import Interval.LiveBill

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Token Tree)
variable {τ : Domain}


structure Changed (τ : Domain) where
  patch : Book τ
  terminal : Point τ
  work : Nat
  heap : Nat

def recombine (w : Params) (z : Fence τ) (x : Token τ) (old : Book τ) (base : Spine τ)
    (l r : Book τ) (y : Point τ) (cost space extra : Nat) : Changed τ :=
  let a := combineStarts x l r
  let v := editPage w (bound z) old.top.table base.top l.top r.top y a.tall
  ⟨.fork x v.page l r,y,1+extra+a.tallCost+v.work+cost,1+space+v.heap⟩

def revise (w : Params) (z : Fence τ) (i : Job τ.T) :
    Tree τ → Book τ → Spine τ → Changed τ
  | .empty, _, _ => ⟨reuse .empty,.center i.r,1,1⟩
  | .node _ x l r, u, s =>
    if leftOf x i then
      let a := revise w z i l u.left s.left
      let y := u.right.top.read a.terminal
      recombine w z x u s a.patch u.right y.last a.work a.heap (u.right.top.ticks a.terminal)
    else
      let b := revise w (some x) i r u.right s.right
      recombine w z x u s u.left b.patch b.terminal b.work b.heap 0

def fee (h : Nat) := 16*(h+1)

def Changed.Valid (X : Times τ) (w : Params) (z : Fence τ) (t : Tree τ)
    (p q : Pool τ.T) (f : Fresh) (i : Job τ.T) (G : List Nat) (c h : Nat)
    (v : Changed τ) : Prop :=
  ∃ c', Layer X z t q f v.patch ((num X i).r :: G) c' ∧
    v.terminal.Real X ∧ v.terminal.val X = (scan (image X q) (num X i).r).last ∧
    v.work + block w*c ≤ block w*(fee h+c') ∧
    Bill X f z t p q (G.length+1) v.heap

variable {X : Times τ} {w : Params} {z : Fence τ} {t l r : Tree τ} {x : Token τ}
  {m h c : Nat} {p q : Pool τ.T} {f : Fresh} {G L R : List Nat} {i : Job τ.T}
  {s : Spine τ} {u : Book τ}

theorem newAbove (zone : Region X z t p) (e : Excise p i q)
    (old : Layer X z t p f u G c) :
    ∀ a ∈ (num X i).r :: G, (bound z).val X ≤ a := by
  intro a m
  rcases List.mem_cons.mp m with rfl | mem
  · exact zone.starts _ (List.mem_map.mpr ⟨i,excise_mem e,rfl⟩)
  exact old.here.above _ mem

theorem removed_sub (X : Times τ) (e : Excise p i q) : image X q ⊆ image X p := by
  obtain ⟨a,b,old,now⟩ := mapped_removal (X:=X) e
  rw [old,now]
  exact ((List.Sublist.refl _).append (.cons _ (.refl _))).subset

theorem lost_zero (e : Excise p i q) (ord : Sorted (image X q))
    (low : ¬Retention.high (image X q)) : phi X z p G = 0 := by
  obtain ⟨a,b,old,now⟩ := mapped_removal (X:=X) e
  rw [now] at ord low
  unfold phi Compact.Phi
  rw [old]
  exact Retention.vanishing ord low _ _

theorem tall_time {a b : Book τ} {cl cr : Nat} (le : Layer X z l (lower x p) f a L cl)
    (re : Layer X (some x) r (upper x p) f b R cr)
    (short : l.height ≤ Direct.height w.w) (small : r.height ≤ Direct.height w.w) :
    1+20*line w+(combineStarts x a b).tallCost ≤ block w := by
  have price := Locator.tall_bound (combineStarts x a b)
  have ll := le.here.short.1
  have rr := re.here.short.1
  simp only [combineStarts,Locator.fork,Locator.depth] at price ⊢
  unfold Direct.height block line at *
  omega

theorem recombine_ok {a b : Book τ} {cl cr cost space extra hl hr : Nat} {y : Point τ}
    (world : World w X) (zone : Region X z (.node m x l r) p) (e : Excise p i q)
    (old : Layer X z (.node m x l r) p f u G c)
    (idx : Index X z (.node m x l r) (older X f q) s)
    (le : Layer X z l (lower x q) f a L cl)
    (re : Layer X (some x) r (upper x q) f b R cr)
    (keep : Within (L++R) ((num X i).r :: G)) (real : y.Real X)
    (term : y.val X = (scan (image X q) (num X i).r).last)
    (ls : l.height ≤ Direct.height w.w) (rs : r.height ≤ Direct.height w.w)
    (ext : extra ≤ 20*line w)
    (bill : cost + block w*c ≤ block w*(fee h+cl+cr+phi X z p G))
    (left : Bill X f z l (lower x p) (lower x q) L.length hl)
    (right : Bill X f (some x) r (upper x p) (upper x q) R.length hr)
    (sp : space ≤ hl+hr) :
    Changed.Valid X w z (.node m x l r) p q f i G c (h+1)
      (recombine w z x u s a b y cost space extra) := by
  have zn := zone.remove e
  have joined := pair_facts zn le re
  have ch := deletion_change zone e G
  rw [← term] at ch
  have facts := joined.edit (base:=s.top) (old:=u.top.table) (p:=image X p) (G:=G)
    (A:=(num X i).r::G) (y:=y) (high:=(combineStarts x a b).tall)
    world zone.axis.point (le.here.fast world zone.axis.left.point ls)
      (re.here.fast world zone.axis.right.point rs)
  rw [mapped_parts X x zn.order] at facts
  have base := idx.root.page
  have prev := (zn.older f).regular
  rw [image_base] at base prev
  have paid := facts zn.sorted prev base keep.keep (List.length_pos_of_mem (List.mem_cons_self ..))
    (combine_ok zn le re).tall_iff old.here.data zone.sorted (removed_sub X e) real ch
      (lost_zero (z:=z) (G:=G) e zn.sorted)
  refine ⟨_,Layer.fork zn le re paid.good (newAbove zone e old) keep,real,term,?_,?_⟩
  · have pay := paid.time
    have := tall_time le re ls rs
    have step : fee (h+1) = fee h + 16 := by unfold fee; omega
    simp only [recombine,step,phi,Nat.mul_add] at bill pay ⊢
    omega
  · refine Bill.fork left right ?_ (List.length_pos_of_mem (List.mem_cons_self ..)) paid.alloc ?_
    · have := keep.size
      rwa [List.length_append] at this
    · simp only [recombine]; omega

end Interval.Live
