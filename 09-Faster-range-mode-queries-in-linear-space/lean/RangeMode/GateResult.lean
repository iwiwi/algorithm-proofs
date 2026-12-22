module

public import RangeMode.GateDirectory

@[expose] public section

namespace RangeMode.Gate
open Probe Packed Thin Digits Deep

namespace Plan

def bestCut (p : Plan) (C : Nat) (code : Book) (a : Menus) (P : Prefixes) (mem : Mem)
    (i j : Nat) :=
  let f := p.pick C code a P mem i j
  Directory.champion (fun z => score (p.localP a P i j) i j (f z).val) 4

def query (p : Plan) (C : Nat) (code : Book) (a : Menus) (P : Prefixes) (mem : Mem)
    (i j : Nat) : Work Nat :=
  let f := p.pick C code a P mem i j
  let z := p.bestCut C code a P mem i j
  ⟨(p.chosen a i j).key (f z).val,128+total 4 (fun z => 1024+(f z).time)⟩

def queryTime (p : Plan) := 128+4*(1088+p.runTime)

def Included (p : Plan) (a : Menus) (i j k : Nat) :=
  ∃ r < p.b.p.D, (p.chosen a i j).key r = k

def Top (P : Prefixes) (N i j k : Nat) :=
  ∀ r < N, score P i j r ≤ score P i j k

/-- The four windows use a single set of global products, even when
each left (or right) endpoint supplies a different list of coordinates. -/
theorem query_ok {p : Plan} {C i j : Nat} {code X : Book} {a : Menus} {P : Prefixes} {mem : Mem}
    (he : p.b.Enabled) (h : p.Linked C a P X code) (hij : i ≤ j) (hj : j < p.b.Q)
    (hm : Agrees (p.cells C) mem (p.write C a P X)) :
    let v := p.query C code a P mem i j
    v.time ≤ p.queryTime ∧ v.val < p.b.Q ∧
      ∀ k, p.Included a i j k → p.b.good P i j k → Top P p.b.Q i j k →
        score P i j k ≤ score P i j v.val := by
  let y := p.localP a P i j
  let f := p.pick C code a P mem i j
  let z := p.bestCut C code a P mem i j
  have hi := Nat.lt_of_le_of_lt hij hj
  have hx := slot_good h.valid hi hj
  have hy : p.b.Monotone y := h.row _ (slot_lt hi hj)
  have hf := fun s (hs : s < 4) => pick_spec he h hij hj hm hs
  have hz : z < 4 := (Directory.champion_spec (by decide : 0 < 4)
    (fun s => score y i j (f s).val)).1
  have htime : total 4 (fun s => 1024+(f s).time) ≤ 4*(1088+p.runTime) := by
    apply total_bound; intro s hs
    have h1 : (f s).time ≤ 64+p.runTime := (hf s hs).1; omega
  refine ⟨Nat.add_le_add_left htime _,hx.bound _ (hf _ hz).2.1,?_⟩
  rintro _ ⟨r,hr,rfl⟩ hg ht
  have hh : ∀ s < p.b.p.D, score y i j s ≤ score y i j r :=
    fun _ hs => ht _ (hx.bound _ hs)
  have hv : p.b.good y i j r := hg
  let c := p.b.center y (p.b.anchor i) (p.b.anchor j)
  let v := p.b.coarsePair y i j r
  have hu : v ≤ c :=
    (Directory.champion_spec he.pos (p.b.coarse y (p.b.anchor i) (p.b.anchor j))).2 _ hr
  have hl : ¬v+4 ≤ c := by
    intro hd
    obtain ⟨s,hs,hh'⟩ := Frame.far_loses hy hr hij hv hd
    exact Nat.not_le_of_gt hh' (hh _ hs)
  have hd : c-v < 4 := by omega
  have ha := (hf _ hd).2.2 r hr hv (show v = c-(c-v) by omega)
  exact Nat.le_trans ha ((Directory.champion_spec (by decide : 0 < 4)
    (fun s => score y i j (f s).val)).2 _ hd)

end Plan

end RangeMode.Gate
