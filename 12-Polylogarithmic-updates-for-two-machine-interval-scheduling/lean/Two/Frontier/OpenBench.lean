module
public import Two.Frontier.Bench

@[expose] public section

variable {δ : Nat}
namespace Two.Machine
open Keys Duo Change Cell

structure ActiveBench (δ : Nat) (D : Context I) (m : I → Nat) (P : I → Int) (b : I → Bool)
    (s t : I → Station) (q : I → Toll) extends Bench δ D m P b s t q where
  added : Batch δ D m (fun i => (t i).active.diff (s i).active)
  data : BookBatch δ D m (fun i => BookDelta (pairOf (s i) (t i) Station.level))
  raw : BookBatch δ D m (fun i => BookDelta (pairOf (s i) (t i) (fun z => z.raw.pure)))

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {m : I → Nat} {P : I → Int} {b : I → Bool} {s t : I → Station} {q : I → Toll}
  {a : I → Site} {x : I → Keys}

def ActiveBench.atCtx (v : ActiveBench δ D m P b s t q) (r : Access E D e) :
    ActiveBench δ E (fun j => m (e j)) (fun j => P (e j)) (fun j => b (e j))
      (fun j => s (e j)) (fun j => t (e j)) (fun j => q (e j)) :=
  ⟨v.toBench.atCtx r,v.added.atCtx r,v.data.atCtx r,v.raw.atCtx r⟩

def coldKeys (h : Bool) (s : Keys) := if h then empty else s

def coldBatch {u : I → Bool} (p : Period δ D P) (h : Test δ D (fun i => u i = true))
    (v : SetRead δ D x) (k : ∀ i, Inside (P i) (x i))
    (a : ∀ i, u i=false → (x i).size ≤ 20) (z : ∀ i, 1 ≤ m i) :
    Batch δ D m (fun i => coldKeys (u i) (x i)) := by
  have t : SetRead δ D (fun i => coldKeys (u i) (x i)) := by
    apply h.choose
    · intro J E e _ g
      exact (Fast.empty E).eq (by intro j; simp [coldKeys,g])
    · intro J E e r g
      exact (v.atCtx r).eq (by intro j; simp [coldKeys,g])
  apply Batch.previous p z t
  · intro i
    rw [coldKeys]; split
    · exact fun _ e => (not_mem _ e).elim
    exact k i
  · intro i
    rw [coldKeys]; split
    · exact Nat.zero_le _
    next b => exact a i (by simp_all)

def Bench.activate (v : Bench δ D m P b s t q) (w : Batch δ D m x)
    (e : ∀ i, (t i).active=((s i).active.union (x i)).union (t i).raw.fronts) :
    ActiveBench δ D m P b s t q := by
  have old : Fast δ D (fun i => catalog (s i).raw.pure) := v.full.right.right.right.right.left
  have cold := coldBatch v.per (Fast.bitTest v.full.right.right.left)
    (x:=fun i => (s i).raw.fronts) (unpack old).1 (fun i => (v.done i).start.own.base.inside.1)
    (by
      intro i h
      have := ((v.done i).start.own.cold h).2.1
      unfold Marks.total at this
      unfold Station.raw; omega) v.pos
  refine ⟨v,Batch.retain ((w.union v.raw.base).union cold) v.full.right.right.right.left ?_,v.data,v.raw⟩
  intro i z
  have j : z ∈ (s i).raw.fronts → z ∈ (t i).raw.fronts :=
    ((v.done i).raised (v.per.pos _)).seen.1.2.2 z
  have a : (s i).site.mature=true → z ∈ (s i).raw.fronts → z ∈ (s i).active :=
    fun r => (v.done i).start.own.full r z
  simp only [e,coldKeys,mem_union,BookDelta,pairOf,Marks.pure,mem_diff]
  split <;> grind [not_mem]

def ActiveBench.green (v : ActiveBench δ D m P b s t q) :
    Test δ D (fun i => (s i).site.mature=true) :=
  Fast.bitTest v.full.right.right.left

def ActiveBench.shadow (v : ActiveBench δ D m P b s t q) :
    Batch δ D m (fun i => (t i).site.shadow.diff (s i).site.shadow) := by
  have r := v.full.right.right.right.right.right
  have u := Batch.unionChange v.raw.base v.raw.mid r.left
  have y := Batch.unionChange v.raw.side v.added r.right.left
  have g' (i : I) (h : (s i).site.mature=false) :
      (s i).site.base.held.size ≤ 20 ∧ (s i).site.base.margin.size ≤ 20 := by
    obtain ⟨k,f,_⟩ := (v.done i).start.own.cold h
    have := card_union (s i).site.base.seen.fronts (s i).site.base.seen.high
    have := card_union (s i).site.base.seen.middle (s i).site.base.onSet
    unfold Marks.total at f
    unfold Lamp.held Lamp.margin; omega
  have c := (coldBatch v.per v.green (x:=fun i => (s i).site.base.held)
    r.left (fun i => ((v.done i).raised (v.per.pos i)).held.1)
    (fun i h => (g' i h).1) v.pos).union (coldBatch v.per v.green
      (x:=fun i => (s i).site.base.margin) r.right.left
      (fun i => ((v.done i).raised (v.per.pos i)).margin.1)
      (fun i h => (g' i h).2) v.pos)
  refine Batch.retain ((u.union y).union c) r.right.right ?_
  intro i z
  have f := (v.done i).raised (v.per.pos i)
  have d := f.held.2.2 z
  have g := f.margin.2.2 z
  obtain ⟨_,_,_,k⟩ := (v.done i).renew
  have h : (t i).site.mature=true := by rw [k]; rfl
  change z ∈ (t i).site.shadow ↔ z ∈ (s i).site.shadow ∨
    z ∈ ((((t i).site.base.held.diff (s i).site.base.held).union
      ((t i).site.base.margin.diff (s i).site.base.margin)).union
        ((coldKeys (s i).site.mature (s i).site.base.held).union
          (coldKeys (s i).site.mature (s i).site.base.margin)))
  simp only [Site.shadow,h,ite_true,Lamp.backstop,coldKeys,mem_union,mem_diff]
  cases (s i).site.mature <;> simp <;> grind

end Two.Machine
