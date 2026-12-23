module
public import Two.Frontier.PanelFace

@[expose] public section
namespace Two
open Keys Duo Change Lamp

namespace Face
variable {P : Int} {l r a b : Face}

theorem Good.plan (hp : 0 < P) (l : Face) (h : r.Good P) :
    (l.plan P r).Safe P := placards_safe hp _ _ _ _ h.mask

theorem Good.box (hp : 0 < P) (l b : Face) (h : r.Good P) :
    (l.box P r b).Safe P := ship_safe hp _ _ _ _ h.inside.1

theorem Good.shell (hp : 0 < P) (l : Face) (x : Site) (u : r.Good P)
    (v : x.edge.data.Valid P) {p : Keys} (e : Inside P p) :
    Inside P (l.shell P r x p).keys := wire_valid hp _ _ u.insideSent v e _

theorem Good.product (h : l.Good P) (k : r.Good P) : (l.product r).Ok P :=
  h.ok.product k.ok

theorem Good.flags (hp : 0 < P) (h : l.Good P) (k : r.Good P) {t : Marks}
    (q : (l.plan P r).Ready P t.pure) :
    Tags P (l.product r).duo (l.product r).mark t :=
  placards_tags (u:=l.val) (v:=r.val) hp h.ok.core k.ok.core k.ok.residual h.tags k.tags q

theorem Peer.supply (hp : 0 < P) (h : l.Good P) (k : r.Good P)
    (u : a.Good P) (v : b.Good P) (x : Peer P l a) (y : Peer P r b)
    {s : Book} (q : (l.box P r b).Ready P s) :
    Covers P (l.product r).duo (a.product b).duo s :=
  x.ordinary.cat hp h.ok.core k.ok.core u.ok.core v.ok.core y.ordinary
    (shipment hp h.ok.core k.ok.core v.ok.core q)

theorem Peer.stay (h : r.Good P) (x : Peer P l a) (y : Peer P r b) :
    Release P (r.sent.union (transmit P r.val l.sent)) (l.product r).mark (a.product b).mark := by
  constructor
  · intro z
    exact Int.le_trans (h.ok.residual.mono (x.kept.le z)) (y.kept.le _)
  · intro z e
    apply (mem_union ..).mpr
    by_cases w : l.val z = a.val z
    · change r.val (l.val z) ≠ b.val (a.val z) at e
      exact .inl (y.kept.whereAt _ (by rwa [←w] at e))
    · exact .inr (trans_hit h.ok.residual (x.kept.whereAt _ w))

end Face

namespace Site

def FullWall (P : Int) (l r pr : Face) (z x : Site) :=
  (l.box P r pr).Ready P x.edge.data ∧
  Parcel.Ready P (l.shell P r x z.shadow) x.edge.other

variable {P : Int} {b : Bool} {l r pl pr : Face} {x z : Site}

theorem FullWall.wall (h : FullWall P l r pr z x) : Wall P l r pr z x := by
  refine ⟨h.1,h.2.1,?_⟩
  intro y m
  apply h.2.2
  simp only [Face.shell,wire,Parcel.mix,quiet,cut,pulse,Parcel.loose,mem_union,not_mem,or_false] at m
  exact (mem_union ..).mpr (.inl (by simpa only [Parcel.mix,mem_union]))

def Delivered (P : Int) (b : Bool) (z x : Site) : Prop :=
  ∀ a ∈ restrictRise P (x.base.light P b) (z.base.light P b) x.edge.other, a ∈ x.sent

theorem FullWall.peer (hp : 0 < P) (h : FullWall P l r pr z x)
    (a : l.Good P) (c : r.Good P) (i : pl.Good P) (j : pr.Good P)
    (f : l.Peer P pl) (g : r.Peer P pr)
    (newData : Fits P l r x) (prev : Fits P pl pr z)
    (p : Good P b x) (u : Good P b z)
    (keep : ∀ w, x.base.q P w ≤ z.base.q P w)
    (noCap : z.base.cap = none)
    (rest : z.shadow = z.base.backstop) (out : Delivered P b z x) : (x.face P b).Peer P (z.face P b) := by
  have e := f.supply hp a c i j g h.1
  have w := f.stay c g
  rw [←newData.duo,←prev.duo] at e
  rw [←newData.raw,←prev.raw] at w
  have t : CrossTime P x.base z.base x.edge.data (r.sent.union (transmit P r.val l.sent)) :=
    ⟨p.base,u.base,e,keep,w,noCap⟩
  have d := h.2
  rw [rest] at d
  have a : Lifted P ⟨x.base.light P b,z.base.light P b⟩ x.edge.other :=
    ⟨p.base.light hp b,u.base.light hp b,p.view.inside.2,t.apply hp d b⟩
  exact ⟨⟨p.view.inside,e,a.moves⟩,(a.strict hp).moves.enlarge out⟩

theorem unit_shadow : unit.shadow = unit.base.backstop := by
  ext z
  simp [unit,shadow,backstop,held,margin,Marks.blank]

theorem unit_fit (P : Int) : Fits P Face.unit Face.unit unit := by
  refine ⟨?_,?_,?_,fun _ => rfl⟩
  · change Duo.mk id id = (Duo.mk id id).cat (Duo.mk id id)
    simp [Duo.cat]
    rfl
  · rfl
  · have h := Face.pure P
    change (Face.unit.plan P Face.unit).Ready P (Marks.blank.pure)
    have t : (Face.unit.plan P Face.unit).keys = Marks.blank.pure := by
      have e (f : Int → Int) : transmit P f empty = empty := by ext; simp [transmit]
      have g : empty.union empty = empty := by ext; simp
      simp only [Face.plan,placards,Face.unit,Parcel.mix,Parcel.image,Parcel.paired,
        Parcel.bank,Shipment.keys,Marks.blank,Marks.pure,e,g]
    rw [←t]
    have a : (Face.unit.plan P Face.unit).keys.Valid P := t.symm ▸ h.mask
    exact ⟨⟨a.1,fun _ => id⟩,⟨a.2.1,fun _ => id⟩,⟨a.2.2,fun _ => id⟩⟩

end Site
end Two
