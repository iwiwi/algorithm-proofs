module
public import Reach.ArcFeed
public import Reach.ChargeNet

@[expose] public section

/-! Derive the certificate for the computed input, with the same path
choosing strip signs, old seam bits and terminal prefix switches. -/
namespace Reach.Feed
open Flux Words Signs Contours Ribbons

variable {H X F B E : Type} [DecidableEq X]
  {g : Trace Bool H X F B} {w : Route g} {u : Splice w E} {L : List E}
  {a : Partition u L} {p : Ends Nat E} {s : Signal (Sum B H)}
  {U T : PredV Nat} {base : Nat} {A : Bool → PredV Nat}
  {child : Bool → Record E} {tab : Bool → List Arc} {N : B → Rel Nat}
  {c : Frame Nat} {names : List B} {arcs : B → List Arc}

theorem resume_at {d : Record E} {i : Bool} {out : List Arc} {D : PredV Nat}
    (ready : Holds p d out) (fits : Insertable a i d U D)
    (req : pairOnly (Picks g s i)) :
    ∃ P z, Saved p a s U D (cells d) d.D i P
      (graph (offerList (selected g s i) out)) z := by
  obtain ⟨P,t,rep,real,cert,marked⟩ := ready.real
  have usedP : uses P D := use_plain (rep.symm ▸ fits.real)
  have usedQ := inventory ready
  have all := enlarge cert usedP usedQ fits.owned (U := U) (by
    intro x m h
    exact Or.resolve_right h (fun k => Nat.not_lt_of_le k.1 (fits.free _ m)))
  rw [← fits.part] at real
  rcases req with quiet|⟨h,k,ne,select⟩
  · have off : selected g s i ≠ true := fun e => by
      obtain ⟨x,a⟩ := (picks _ _ _).mp e
      exact quiet x a
    rw [offerList,ite_eq_right off,clear_eq]
    refine ⟨_,_,?_,erase_usage usedP,erase_usage usedQ,(plain_disks _).trans rep,
        erase_voltage real,remove_signs all⟩
    constructor
    · exact fun _ _ => empty _
    · intro x own
      have q : s (.inr (g.hole x)) ≠ true := fun y => quiet _ ⟨own,y⟩
      rw [empty]
      simp [q]
  have active := (select h).mpr (.inl rfl)
  rw [offerList,ite_eq_left ((picks _ _ _).mpr ⟨h,active⟩)]
  have both := fits.count h k active.1 ((select k).mpr (.inr rfl)).1 ne
  obtain ⟨off,on⟩ := marked both.1
  refine ⟨P,t,?_,usedP,usedQ,rep,real,all⟩
  constructor
  · intro v m
    obtain ⟨y,h,eq⟩ := fits.hidden v m
    exact (perm eq t).trans (off _ h)
  · intro x own
    obtain ⟨j,l,same,member⟩ := fits.circle both.1 _ own
    have yes := ((select _).mpr (both.2 _ own)).2
    rw [yes]
    exact read_closing (on j) same x (member _ rfl)

theorem inputs (stage : Stage p a A N child U T base)
    (old : ∀ i, Holds p (child i) (tab i))
    (off : ∀ i, pairOnly (Picks g s i)) :
    ∃ (P : Bool → Net Nat) (z : Bool → Signal E), ∀ i,
      Saved p a s U (A i) (cells (child i)) (child i).D i (P i)
      (graph (offerList (selected g s i) (tab i))) (z i) := by
  have claim (i) := resume_at (old i) (stage.fits i) (off i)
  have second (i) := Classical.choose_spec (claim i)
  exact ⟨fun i => Classical.choose (claim i),fun i => Classical.choose (second i),
      fun i => Classical.choose_spec (second i)⟩

def Produced (p : Ends Nat E) (c : Frame Nat) (d : Record E) (l : List Arc) :=
  Holds p d (Code.compress c l d.base) ∧
  Code.meter c l d.base ≤ 12000*((total c).log2+1)^2*(l.length+total c+1)

variable [DecidableEq E] [DecidableEq H] [DecidableEq B] [DecidableEq F]
  {W : List F} {f : Bool → F} {d : Ends F E} {q : F → List E}
  {K : Bool → List (List E)} {b : Bool → Nat}

theorem disk (stage : Stage p a A N child U T base)
    (old : ∀ i, Holds p (child i) (tab i)) (cover : ∀ b, b ∈ names)
    (edge : ∀ b, plain (graph (arcs b)) = N b)
    {hidden : List (List E)} (chart : Disk c T p L hidden) (K : Bool → List (List E))
    (f : Bool → F) :
    Produced p c ⟨L,parent child N,T,base,total c,false,hidden,K⟩
      (feed tab names arcs w u.chunks c f false) := by
  have off : ∀ i, pairOnly (Picks g zero i) :=
    fun _ => .inl (fun _ s => Bool.false_ne_true s.2)
  obtain ⟨P,t,h⟩ := inputs stage old off
  let l := fun _ : B => false
  have physical := parts_cover l stage.linking
      (support_cover (fun i => (h i).real) stage.disjoint)
  have code := parts_cover l stage.linking (support_cover (fun i => (h i).code)
      (private_areas stage.reserved stage.terms))
  have saved := exact_parts (fun i => (h i).implements) N l
  have acts : InGraph (plain (join (parts P N l))) p L := by
    rintro x y ⟨b,d,i|j,e⟩
    · obtain ⟨v,k,s,_⟩ := (h i).respects _ _ e
      exact ⟨v,(a.old i _ k).2,s⟩
    · exact ⟨_,a.active j,stage.linking.via j x y e.1⟩
  have eq : plain (join (parts P N l)) = parent child N := by
    rw [assembled,show (fun i => plain (P i)) = (fun i => (child i).D) from
      funext (fun i => (h i).net)]; rfl
  have cert : Cert (separate (plain (join (parts P N l))))
      (graph (feed tab names arcs w u.chunks c f false)) T := by
    rw [feed,ite_eq_right (by decide),clear_eq,batch_eq cover edge (fun _ => rfl)]
    exact remove_signs ((glue physical code saved).restrict stage.keep)
  obtain ⟨n,lim,ok,bill⟩ := Code.compress_bound (disk_geometry chart acts) cert stage.free
  rw [eq] at acts ok
  exact ⟨disk_record n lim acts ok rfl,bill⟩

theorem annulus (stage : Stage p a A N child U T base)
    (old : ∀ i, Holds p (child i) (tab i)) (cover : ∀ b, b ∈ names)
    (edge : ∀ b, plain (graph (arcs b)) = N b)
    (pl : Plane p d L) (z : Chart c T p d L f W q b K)
    (exp : Ribbons.Expansion u q K) (exposed : ∀ j, ∃ x, g.face x = f j) :
    Produced p c ⟨L,parent child N,T,base,total c,true,W.map q,K⟩
      (feed tab names arcs w u.chunks c f true) := by
  let s := (path g f).result
  have h : Solution g f s := (solution exposed).1
  obtain ⟨P,zs,good⟩ := inputs stage old h.picks
  let l := fun i => s (.inl i)
  have physical := parts_cover l stage.linking (support_cover (fun i => (good i).real) stage.disjoint)
  have code := parts_cover l stage.linking (support_cover (fun i => (good i).code)
      (private_areas stage.reserved stage.terms))
  have localBits := paint (fun i => (good i).paint)
  have real := parts_respect (h := l) stage.linking a.active localBits.longSide
    (old_respects s (fun i => (good i).respects))
  have agreed := Ribbons.recover exp localBits h z.filled
  have saved := exact_parts (fun i => (good i).implements) N l
  have cert : Cert (gauge (switches c (reduced w s u.chunks)) (join (parts P N l)))
      (graph (feed tab names arcs w u.chunks c f true)) T := by
    simp only [feed,ite_true,flipped]
    rw [batch_eq cover edge (fun _ => rfl)]
    exact ((glue physical code saved).restrict stage.keep).rebase _
  obtain ⟨n,lim,ok,bill⟩ := Code.compress_bound (derive pl z agreed real) cert stage.free
  refine ⟨to_record ⟨n,lim,_,_,?_,refresh pl z agreed real,ok⟩,bill⟩
  rw [plain_gauge,assembled,show (fun i => plain (P i)) = (fun i => (child i).D) from
    funext (fun i => (good i).net)]; rfl

end Reach.Feed
