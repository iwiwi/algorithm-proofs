module

public import Diameter.Cap

@[expose] public section

namespace Diameter

open Planar.QCircuit Planar.QPiece Planar.Credit Layout Cycles

namespace Separator

variable {V D F : Type} {A : Layout V D} {face : D → F}
  {n h f n' h' f' k : Nat} {w : F → Nat} [Inhabited V] [Inhabited D] [DecidableEq D]

theorem reindex (S : A.Sphere face n h f) (g : Data V D F n' h' f')
    (a : g.A = A) (b : g.face = face) (s : D) (cap : n'+h'+f'+2 < 2^k)
    (tri : A.Tri) (simple : A.Loopless) (pos : 0 < S.faces.weight w)
    (small : ∀ x, 4*w x ≤ S.faces.weight w) :
    let z := solve g s w k
    Short S w (10*side h+2) (color z.out) ∧ z.work ≤ cost n h f k := by
  cases g with
  | mk A' face' v d t =>
    change A' = A at a
    change face' = face at b
    subst A' face'
    obtain rfl := v.equal S.vertices
    obtain rfl := d.equal S.darts
    obtain rfl := t.equal S.faces
    let U : A.Sphere face _ _ _ := ⟨S.toValid,v,d,t,S.euler⟩
    rw [Enumeration.weights S.faces U.faces] at pos small
    obtain ⟨⟨bond,bal,len⟩,time⟩ := solve_spec U s cap tri simple pos small
    refine ⟨⟨bond,?_,?_⟩,time⟩
    · unfold Balanced at *
      rw [Enumeration.weights S.faces U.faces,Enumeration.mass S.faces U.faces,
        Enumeration.mass S.faces U.faces]
      exact bal
    rw [S.darts.equal_count U.darts]
    exact len

end Separator

namespace Decor

variable {p : Piece} {k : Nat} (s : Decor p)

def mode (b : Bool) := if b then Phase.marks else Phase.size

def ballots (c : Cap p) (b : Bool) : Meter (p.region.Tile → Nat) :=
  let t := Buckets.build p.G.darts (fun d => code c.tiles.ix (s.assign d))
    (fun d => if b && !s.port d then 0 else 1) c.tiles.n
  ⟨Slots.atKey c.tiles.ix t.out,t.work+2⟩

theorem ballots_spec (c : Cap p) (b : Bool) (room : c.tiles.n ≤ 2^k) :
    (s.ballots c b).out = p.region.votes p.G (mode b) ∧
    (s.ballots c b).work ≤ Buckets.fee p.h c.tiles.n k+2 := by
  obtain ⟨eq,cost⟩ := Buckets.build_spec p.G.darts
    (key:=fun d => code c.tiles.ix (s.assign d)) (fun _ => (c.tiles.ix.key _).isLt)
    (fun d => if b && !s.port d then 0 else 1) room
  refine ⟨?_,Nat.add_le_add_right cost _⟩
  funext t
  have e := eq (code c.tiles.ix t) (c.tiles.ix.key t).isLt
  refine e.trans ?_
  have iff (d) : code c.tiles.ix (s.assign d) = code c.tiles.ix t ↔ p.region.base d = t := by
    rw [s.assign_eq]; exact ⟨fun u => c.tiles.ix.inj (Fin.ext u),fun u => by rw [u]⟩
  cases b <;> simp only [mode,Bool.false_eq_true,↓reduceIte,Region.votes,
    Index.push,Index.count,Index.mass] <;> apply total_congr <;> intro d _ <;>
    cases a : s.port d <;> simp only [Bool.not_false,Bool.not_true,Bool.and_false,
      Bool.and_true,Bool.false_eq_true,↓reduceIte] <;>
    split <;> split <;> first | rfl | (rename_i u v; simp [iff,←s.marked,a] at u v <;> contradiction)

def cut (c : Cap p) (b : Bool) (k : Nat) : Meter (p.region.Tile → Bool) :=
  let w := s.ballots c b
  letI : Inhabited p.region.Ray := ⟨.edge s.start⟩
  letI : Inhabited p.region.Hub := ⟨.inl (p.A.vertex s.start)⟩
  letI := Enumeration.equal c.rays.ix
  (Separator.solve (s.data c) (.edge s.start) w.out k).add (w.work+6)

noncomputable def capH (p : Piece) := p.h+(p.marks+p.marks)
noncomputable def capN (p : Piece) := p.n+p.holes
noncomputable def capF (p : Piece) := p.G.faces.count (Layout.Neg p.region.hole)+p.marks

noncomputable def cutCost (p : Piece) (k : Nat) :=
  Buckets.fee p.h (capF p) k + 2 + 6 + Separator.cost (capN p) (capH p) (capF p) k

theorem cut_spec (c : Cap p) (b : Bool) (room : 7*p.h+2 < 2^k)
    (large : 12 ≤ p.load (mode b)) :
    let t := s.cut c b k
    Short (p.region.starSphere p.G) (p.region.votes p.G (mode b))
      (10*side (capH p)+2) (Separator.color t.out) ∧
    t.work ≤ cutCost p k := by
  obtain ⟨hn,hd,hf⟩ := sizes c
  obtain ⟨eq,bill⟩ := s.ballots_spec c b (k:=k) (by omega)
  let S := p.region.starSphere p.G
  let w := (s.ballots c b).out
  have all : S.faces.weight w = p.load (mode b) := by
    unfold w; rw [eq]; exact p.region.total_votes p.G _
  have small (x) : 4*w x ≤ S.faces.weight w := by
    rw [all]
    have q : w x ≤ 3 := by unfold w; rw [eq]; exact p.region.weights p.G _ _
    omega
  letI : Inhabited p.region.Ray := ⟨.edge s.start⟩
  letI : Inhabited p.region.Hub := ⟨.inl (p.A.vertex s.start)⟩
  letI := Enumeration.equal c.rays.ix
  obtain ⟨ans,cost⟩ := Separator.reindex S (s.data c) s.fan_eq s.tile_eq (.edge s.start)
    (k:=k) (by omega) p.region.tri p.region.no_loop (by omega) small
  refine ⟨?_,?_⟩
  · rw [←eq]; exact ans
  have bound : c.tiles.n = capF p := c.tiles.ix.equal S.faces
  rw [bound] at bill
  exact Nat.add_le_add (Nat.add_le_add_right bill _) cost

end Decor
end Diameter

namespace Diameter.Decor

open Planar.QCircuit Planar.QPiece Layout

variable {p : Piece} {k : Nat} (s : Decor p)

structure Choice (p : Piece) (b : Bool) where
  split : p.Split (mode b)
  test : p.region.Tile → Bool
  right : ∀ x, test x ↔ split.P x

def decideCut (b : Bool) (room : 7*p.h+2 < 2^k) (large : 12 ≤ p.load (mode b)) :
    Meter (Choice p b) :=
  let c := s.cap (k:=k) (by omega)
  let t := s.cut c.out b k
  let P := Separator.color t.out
  have ok := (s.cut_spec c.out b room large).1
  have len : p.region.boundary p.G P ≤ p.jump :=
    Nat.le_trans ok.size (p.region.fit_cost p.G)
  have pay : 12*p.region.share p.G P (mode b) ≤ 11*p.load (mode b)+12 ∧
      12*p.region.share p.G (Layout.Neg P) (mode b) ≤ 11*p.load (mode b)+12 := by
    have q : Balanced (p.region.tiles p.G) (p.region.votes p.G (mode b)) 12 P := ok.balance
    have eq := (p.region.tiles p.G).split_mass (p.region.votes p.G (mode b)) P
    unfold Balanced at q
    rw [p.region.picked,p.region.picked,p.region.total_votes] at eq q
    unfold Piece.load
    omega
  ⟨⟨⟨P,ok.bond,len,pay.1,pay.2⟩,t.out,fun _ => Iff.rfl⟩,c.work+t.work+3⟩

noncomputable def chooseCost (p : Piece) (k : Nat) :=
  2*Enumeration.fee p.f k+Enumeration.fee p.h k+9+cutCost p k+3

theorem choose_cost (b : Bool) (room : 7*p.h+2 < 2^k) (large : 12 ≤ p.load (mode b)) :
    (s.decideCut b room large).work ≤ chooseCost p k :=
  Nat.add_le_add_right (Nat.add_le_add (s.cap_cost _) (s.cut_spec _ b room large).2) _

end Diameter.Decor
