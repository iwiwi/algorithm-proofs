module
public import Two.Frontier.Ribbon

@[expose] public section
namespace Two
open Keys Duo Agenda Change

theorem radius_nonneg {P : Int} (p : 0 < P) (h : Nat) : 0 ≤ radius P h :=
  Int.mul_nonneg (Int.pow_nonneg (by decide)) (Int.le_of_lt p)

namespace Deck

variable {P : Int} {b : Bool} {H h j i : Nat} {d : Agenda}
  {l r : Ribbon} {x : Deck}

structure Local (P : Int) (b : Bool) (H h j : Nat) (d : Agenda)
    (l r : Ribbon) (x : Deck) : Prop where
  pos : 0 < P
  large : Large H
  len : h+1 ≤ H
  live : Agenda.Valid H d
  left : l.Valid P H h j d
  right : r.Valid P H h j d
  state : x.State P b H d l r

theorem State.good (hp : 0 < P) (v : x.State P b H d l r) (t : i ≤ d.len) :
    (x.site i).Good P b := by
  by_cases e : i=0
  · rw [e,v.unit]; exact Site.initial hp b
  exact (v.ready _ (by omega) t).own

theorem State.fits (v : x.State P b H d l r) (a : l.face 0=Face.unit)
    (c : r.face 0=Face.unit) (t : i ≤ d.len) :
    Site.Fits P (l.face i) (r.face i) (x.site i) := by
  by_cases e : i=0
  · rw [e,v.unit,a,c]; exact Site.unit_fit _
  exact (v.ready _ (by omega) t).fits

theorem State.add (v : x.State P b H d l r) (s : 1 ≤ i) (t : i ≤ d.len) :
    l.atAge d i+r.atAge d i ≤ d.after x.width i ∧
    l.space d i+r.space d i ≤ d.span x.width i := by
  have u := (Agenda.Valid.split v.charge i).1
  have := v.charge i s t
  unfold Ribbon.space span
  exact ⟨u,by omega⟩

theorem Local.ordinary (v : x.Local P b H h j d l r) (s : 1 ≤ i) (t : i ≤ d.len) :
    (x.site i).edge.data.Ordinary H (h+1) (x.width i+d.after x.width i) (d.after x.width i / H) := by
  have a := (Agenda.Valid.split v.state.charge i).1
  have y := v.state.charge i s t
  exact (v.state.plain i s t).ordinary v.large (Nat.le_trans (Nat.le_succ _) v.len)
    (v.left.plain i s t) (v.right.plain i s t) (by omega)
      ((Nat.le_div_iff_mul_le v.large.pos).mpr (by
        rw [Nat.add_mul]
        exact Nat.le_trans (Nat.add_le_add (Nat.div_mul_le_self ..) (Nat.div_mul_le_self ..)) a))

theorem Local.plainCosts (v : x.Local P b H h j d l r) (s : 1 ≤ i) (t : i ≤ d.len) :
    (x.atRank l r i).level.weight ≤ amp H 10 2 (d.span x.width i+d.span x.width i) ∧
    ((x.atRank l r i).link P).mass ≤ amp H 10 2 (d.span x.width i+d.span x.width i) := by
  have a := (Agenda.Valid.split v.state.charge i).1
  have y := v.state.charge i s t
  have u : d.after l.width i / H + d.after r.width i / H ≤ d.after x.width i / H :=
    (Nat.le_div_iff_mul_le v.large.pos).mpr (by
      rw [Nat.add_mul]
      exact Nat.le_trans (Nat.add_le_add (Nat.div_mul_le_self ..) (Nat.div_mul_le_self ..)) a)
  have z : x.width i+d.after x.width i + H*(d.after x.width i/H) ≤
      d.span x.width i+d.span x.width i := by
    have := v.live.lo x.width i
    have := Nat.mul_div_le (d.after x.width i) H
    unfold span
    omega
  have f := amp_mono H 10 2 z
  refine ⟨Nat.le_trans ((v.ordinary s t).sharp v.large v.len) f,Nat.le_trans ?_ f⟩
  exact (v.left.plain i s t).shipTotal v.large v.len (v.right.plain i s t) (by omega) u

theorem Local.reserve (v : x.Local P b H h j d l r) (s : 1 < i) (t : i ≤ d.len) :
    (x.site i).edge.data.base.size ≤ x.quota i ∧ H*x.quota i ≤ x.width i+d.after x.width i := by
  obtain ⟨w,u⟩ := v.state.reserve _ s t
  exact ⟨Nat.le_trans ((x.atRank l r i).cover_outside P) (Nat.le_trans
    (Nat.add_le_add_right (Nat.add_le_add (v.left.reserve _ s t).1 (v.right.reserve _ s t).1) _) w),u⟩

theorem Local.smallBill (v : x.Local P b H h j d l r) (s : 1 < i) (t : i ≤ d.len) :
    H*x.bills P l r i ≤ 2*(x.width i+d.after x.width i) := by
  obtain ⟨w,u⟩ := v.reserve s t
  have bound := (v.state.reserve _ s t).1
  have g := Nat.le_trans ((x.atRank l r i).localSize P) (v.right.reserve i s t).1
  have y := Nat.mul_le_mul_left H (show x.bills P l r i ≤ 2*x.quota i by
    change (x.site i).edge.data.base.size + ((x.atRank l r i).localMid P).size ≤ _
    omega)
  rw [Nat.mul_left_comm] at y
  exact Nat.le_trans y (Nat.mul_le_mul_left _ u)

theorem Local.active (v : x.Local P b H h j d l r) (s : 1 ≤ i) (t : i ≤ d.len) :
    (x.site i).base.spill.size ≤ amp H 16 0 (d.after x.width i)+1 := by
  apply Nat.le_of_mul_le_mul_left _ v.large.pos
  refine Nat.le_trans (v.state.allowance i s t) (Relay.cap v.large v.live _ ?_)
  intro n a c
  exact v.smallBill (i:=n) (by omega) c

def closed (P : Int) (b : Bool) (H h j : Nat) (d : Agenda)
    (l r : Ribbon) (x : Deck) (i : Nat) :=
  Station.Done P b H (h+1) (layer j b) (d.after x.width i) (d.span x.width i)
    (x.alarm i) (decide (i=1)) (x.atRank l r i)

theorem Local.closedAt (v : x.Local P b H h j d l r) (s : 1 ≤ i) (t : i ≤ d.len) :
    x.closed P b H h j d l r i := by
  induction i with
  | zero => omega
  | succ i ih =>
    have q := v.state.add s t
    have e := v.state.cold _ s t
    refine Station.Params.done (h:=h) (j:=j) (i:=l.atAge d (i+1)) (k:=r.atAge d (i+1))
      (l:=l.space d (i+1)) (r:=r.space d (i+1)) (a:=l.alarm (i+1)) (c:=r.alarm (i+1))
      ⟨v.pos,v.left.ok _ t,v.right.ok _ t,(v.plainCosts s t).1,(v.plainCosts s t).2,
        v.large,v.len,q.2,q.1,Nat.le_add_left ..,?_,v.active s t,fun z => (e z).2.1,?_,?_,
        ?_,v.state.ready _ s t,v.left.tier _ s t,v.right.tier _ s t,
        ⟨v.left.smallMiddle _ t,v.right.smallMiddle _ t⟩,inflate (v.state.book _ s t) (exposure_le v.live _ _)⟩
    · by_cases a : i=0
      · change (x.site i).shadow.size ≤ _
        rw [a,v.state.unit]
        exact Nat.zero_le _
      have u := v.live.older x.width (by omega : 1<i+1) t
      have w := (ih (by omega) (by omega)).shadow.prev u
      exact w
    · intro m
      by_cases y : d.after x.width (i+1) = 0
      · have u := (e y).1
        change (x.site (i+1)).mature = true at m
        rw [u] at m; contradiction
      omega
    · intro n
      change (x.site (i+1)).edge.other.size = 0
      rw [v.state.blank _ s t n]; rfl

    · exact Nat.le_trans (Nat.add_le_add (v.left.sent _ s t) (v.right.sent _ s t))
        (by rw [←Nat.mul_add]; exact Nat.mul_le_mul_left _ (group_sum H j q.2))

theorem Local.thin (v : x.Local P true H h j d l r) (s : 1≤i) (t : i≤d.len) :
    Thin P H (h+1) (d.span x.width i) ((x.site i).face P true) ((x.site (i-1)).face P true) := by
  have k : i-1≤d.len := by omega
  have f := v.state.fits v.left.unit v.right.unit k
  have y := v.left.thin i s t
  have z := v.right.thin i s t
  have w := (v.state.add s t).2
  have g := v.state.fits v.left.unit v.right.unit t
  by_cases p : d.span x.width i = 0
  · have o : Omit P (d.span x.width i) (x.site i).base.duo (x.site (i-1)).base.duo := by
      rw [g.duo,f.duo]
      exact y.1.cat v.pos z.1 w
    refine ⟨o,empty,?_,Nat.zero_le _⟩
    rw [v.state.blank i s t p]
    exact (Site.echo_peer ..).kept
  have u : ((x.site (i-1)).face P true).limit P H (h+1) (d.span x.width i) := by
    by_cases e : i=1
    · rw [e,show 1-1=0 by decide,v.state.unit,Site.unit_face]
      exact Face.small (Face.pure _) ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩ _ _ _
    have a := (v.closedAt (show 1≤i-1 by omega) k).next.labels
    have b := amp_dist H (h+1) 18 0 (show d.after x.width (i-1)+0 ≤ d.span x.width i from
      v.live.older _ (by omega) t)
    exact a.more (by omega)
  exact Thin.merge v.pos v.large (Nat.pos_of_ne_zero p) (v.left.ok _ t)
    (v.left.ok _ k) (v.right.ok _ t) (v.right.ok _ k)
    (v.left.settled _ k) (v.right.settled _ k) (v.state.good v.pos t) (v.state.good v.pos k)
    (v.state.peer _ s t) g f y z w u v.len

theorem Local.output (v : x.Local P b H h j d l r) (tag : b=true) :
    (x.ribbon P b).Valid P H (h+1) (layer j b) d := by
  refine ⟨?_,fun i t => (v.state.good v.pos t).view,?_,v.state.peer,
    fun i s t => (v.closedAt s t).next,?_,?_,
    fun i t => (v.state.good v.pos t).settled tag,?_,fun i => v.ordinary (i:=i),?_,fun i t => (v.state.good v.pos t).smallMiddle tag,fun _ => v.reserve,?_,?_⟩
  · simp only [ribbon,v.state.unit,Site.unit_face]
  · intro i t
    have w := v.state.fits v.left.unit v.right.unit t
    change ∀ z, z-radius P (h+1) ≤ (x.site i).base.duo.f z
    rw [w.duo,radius_next]
    exact (v.left.range i t).product (v.right.range i t)
  · intro i t a
    by_cases e : i=0
    · simp only [ribbon,e,v.state.unit,Site.unit_face]
      exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
    exact ((v.state.good v.pos t).cold (v.state.cold i (by omega) t a).1).2.2
  · intro i s t a
    simp only [ribbon,v.state.blank i s t a]; rfl

  · intro i s t
    change ∀ z ∈ (x.site i).exposed.fronts, z ∈ (x.site (i-1)).exposed.fronts
    rw [(v.state.good v.pos t).exactSet tag,(v.state.good v.pos
      (show i-1 ≤ d.len by omega)).exactSet tag]
    exact v.state.active i s t
  · intro i s t z m
    change z ∈ (x.site (i-1)).exposed.fronts
    rw [(v.state.good v.pos (show i-1 ≤ d.len by omega)).exactSet tag]
    exact v.state.watch i s t z ((mem_union ..).mpr (.inr m))

  · subst b; exact fun _ => v.thin
  · subst b
    intro i s t
    have q := Nat.le_trans (v.closedAt s t).next.count
      (group_grow _ _ (show d.after x.width i ≤ d.span x.width i from Nat.le_add_left ..))
    exact (v.thin s t).limit v.large v.len (v.state.good v.pos t).view.insideSent
      (v.state.stale _ s t) q

theorem Local.fits (v : x.Local P b H h j d l r) :
    Agenda.Fits H (layer j b) d x.width (x.bank P b d l r) := by
  intro i s t
  have a := Nat.le_trans (Nat.add_le_add (v.left.tier i s t).count
    (v.right.tier i s t).count) (group_sum H j (v.state.add s t).1)
  exact Station.ledger_cap v.large (v.closedAt s t) (Nat.le_add_left ..)
    (Nat.le_trans a (v.large.groupStep b _ _))

theorem Local.bill (v : x.Local P b H h j d l r) :
    x.score P b H (layer j b) d l r ≤
      amp H 37 2 (x.width 1)+amp H 18 0 (group H (layer j b) (d.age x.width 1)) :=
  v.fits.cap v.large v.live

end Deck
end Two
