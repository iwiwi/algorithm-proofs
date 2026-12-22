module

public import RangeMode.AgTint

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Ladder

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {p : I → Tint.Catalog} {m : I → Mem} {l n r L k : I → Nat}
  {u : I → Tint.Family} {y : I → Tape}

structure CatalogStats (e : Env I) (p : I → Tint.Catalog) : Prop where
  kit : KitStats e (fun i => (p i).p)
  R : Addr e (fun i => (p i).R)
  A : Addr e (fun i => (p i).A)
  F : Addr e (fun i => (p i).F)

theorem CatalogStats.pull (h : CatalogStats e p) (hf : Refines e g f) :
    CatalogStats g (fun i => p (f i)) :=
  ⟨h.kit.pull hf,h.R.pull hf,h.A.pull hf,h.F.pull hf⟩

theorem CatalogStats.room (h : CatalogStats e p) : Room e := h.kit.stats.stats.room

theorem CatalogStats.routes (h : CatalogStats e p) : Addr e (fun i => (p i).R*4) :=
  h.R.mul (Addr.literal h.room 4) h.room

theorem CatalogStats.Awords (h : CatalogStats e p) : Addr e (fun i => (p i).Awords) :=
  h.A.mul h.kit.big h.room

theorem CatalogStats.Bwords (h : CatalogStats e p) : Addr e (fun i => (p i).Bwords) :=
  h.A.mul h.kit.extended h.room

theorem CatalogStats.Fwords (h : CatalogStats e p) : Addr e (fun i => (p i).Fwords) :=
  h.F.mul h.kit.small h.room

theorem CatalogStats.words (h : CatalogStats e p) : Addr e (fun i => (p i).words) := by
  have hg := h.kit.stats.groups.addr
  have he := h.room
  exact h.routes.add (hg.add (hg.add (h.Awords.add (h.Bwords.add h.Fwords he) he) he) he) he

theorem CatalogStats.run (h : CatalogStats (e.showing l) p)
    (hm : Reader (e.showing l) m) (hr : Addr (e.showing l) r)
    (hy : Instant (e.showing l) y) (hd : Scratch e l n) (hl : ∀ i, 0<l i)
    (hn : ∀ i, 5300000000*(p i).p.B≤n i)
    (ha : ∀ i, Agrees (p i).words (m i) ((p i).write (u i)))
    (hi : ∀ i, r i < (p i).R) (hv : ∀ i, (p i).Valid (u i) (r i))
    (hs : ∀ i, Tint.Range (p i).p (p i).R (L i))
    (hg : ∀ i, Deep.Register (k i) (p i).p.t)
    (hj : ∀ i, ((u i).raw (r i)).Good (p i).p (k i)) :
    Eval e (fun i => ((p i).run (m i) (r i) (y i)).val)
      (fun i => (p i).p.B) := by
  have he := h.room
  have hh := hm.move h.routes
  have ht := hh.view h.kit.stats.groups
  have ht' : Instant (e.showing l) (fun i => (p i).saltsAt (m i)) :=
    ⟨fun hf hk => (ht.pull hf).nat (hk.mod (h.kit.stats.groups.pull hf))⟩
  have hc := ht.view h.kit.stats.groups
  have hb := hc.move h.Awords
  have hz := hb.move h.Bwords
  have hx := hm.move (hr.mul (Addr.literal he 4) he)
  have hd' (i) := Tint.Link.get_eq (pack_at (left_part (ha i)) (hi i))
  have h₀ : Know (e.showing l) (fun i => ((u i).route (r i)).first) :=
    (hx.nat (Know.zero _)).congr (fun i => congrArg Tint.Link.first (hd' i))
  have h₁ : Know (e.showing l) (fun i => ((u i).route (r i)).other) :=
    (hx.nat he.one).congr (fun i => congrArg Tint.Link.other (hd' i))
  have h₂ : Know (e.showing l) (fun i => ((u i).route (r i)).third) :=
    (hx.nat he.two).congr (fun i => congrArg Tint.Link.third (hd' i))
  have h₃ : Know (e.showing l) (fun i => ((u i).route (r i)).shift) :=
    (hx.nat he.three).congr (fun i => congrArg Tint.Link.shift (hd' i))
  apply (h.kit.tint (hc.move (h₀.addr.mul h.kit.big he))
    (h.kit.switched (hb.move (h₁.addr.mul h.kit.extended he)) hh h₃)
    (hz.move (h₂.addr.mul h.kit.small he)) ht' hy hd hl hn
    (fun i => Tint.allowed (hs i) (hi i) (hg i) (hj i))
    (fun i => Tint.Catalog.inputs (hs i) (hi i) (hg i) (hj i) (ha i))
    (fun i => Tint.Catalog.connect (ha i) (hv i))).congr
  intro i
  rw [Tint.Catalog.run,hd' i]; rfl

end RangeMode.AG
