module
public import Planar.SSheet

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell QFast
open SCPU.Sheet (record seen tag)
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I}
   {A : I → Type} {e : (i : I) → A i → Nat} {p : (i : I) → Page (A i)}
   {s : I → Frame} {W j k a : I → Nat} {z : I → Option Nat} {x : I → Pos}

structure PageState (G : Ctx I) {A : I → Type} (e : (i : I) → A i → Nat)
    (p : (i : I) → Page (A i)) (s : I → Frame) (W : I → Nat) : Prop where
  info : G.Sheet e p
  scale : G.Count W
  rep : G.Fast (fun i => record (p i) (s i))
  lim : ∀ i, SCPU.Sheet.Range (p i) (s i) (W i)
  ok : ∀ i, (p i).Ok (s i)

theorem PairId.same (u : G.PairId x) {y : I → Pos} (q : ∀ i, x i = y i) :
    G.PairId y := funext q ▸ u
theorem Opt.join (t : G.Opt z) (h : G.Idx k) :
    G.PairId (fun i => (z i).map (fun y => (k i,y))) :=
  ⟨(cond t.present (h.1.pair t.rep) G.null).same
    (by intro i;cases z i <;> rfl),
   (h.2.max t.bound).mono (by intro i;cases z i <;> simp [Memo.width])⟩

theorem PageState.pull (u : G.PageState e p s W) (q : Access G H f) :
    H.PageState (A:=fun j => A (f j)) (fun j => e (f j)) (fun j => p (f j))
      (fun j => s (f j)) (fun j => W (f j)) :=
  ⟨u.info.pull q,u.scale.pull q,u.rep.pull q,fun _ => u.lim _,fun _ => u.ok _⟩

theorem PageState.machine (u : G.PageState e p s W) : G.Engine (fun i => (s i).engine) := by
  have a := u.info.size.2
  have b := a.log.add (Small.const _ 1)
  have v := u.rep.right
  exact ⟨⟨v.left,b.le (fun i => ((u.lim i).depth (u.ok i)).1),
    a.mono (fun i => (u.lim i).storage.row)⟩,
    ⟨v.right.left,b.le (fun i => ((u.lim i).depth (u.ok i)).2),
    a.mono (fun i => (u.lim i).storage.col)⟩,
    ⟨v.right.right,a.mono (fun i => (u.lim i).storage.box)⟩⟩

theorem PageState.lookup (u : G.PageState e p s W) (h : G.Idx j) :
    G.Opt (fun i => (s i).seen (j i)) := by
  refine ⟨(u.rep.left.get h).same ?_,u.scale.mono (fun i => (u.lim i).stamps _)⟩
  intro i
  change Trie.get (seen (p i) (s i)) (j i) = token ((s i).seen (j i))
  by_cases q : j i < (p i).size
  · exact Trie.entry _ q
  · simp [seen,Trie.array,Trie.get_from,q,(u.lim i).finite _ (Nat.le_of_not_lt q),token]

theorem PageState.price (u : G.PageState e p s W) :
    G.Prices (fun i => (s i).offset) := by
  intro J H f j q h
  exact ((u.pull q).lookup h).num.int

theorem PageState.enrolled (u : G.PageState e p s W) (i₁ : G.Idx k) (x : G.Idx a) :
    G.Prices (fun i => (enroll (s i) (k i) (a i)).offset) := by
  intro J H f j q h
  have r := (u.pull q).lookup h
  have y := Opt.choose (h.eq (i₁.pull q)) (x.pull q).some r
  apply Num.same y.num.int
  intro i
  simp only [Frame.offset,Frame.atRow,enroll,decide_eq_true_eq]

theorem PageState.front (u : G.PageState e p s W) :
    G.PairId (fun i => tag (e i) ((p i).front (s i))) := by
  have v := u.machine.top
  have i := v.row
  have j := v.col
  have y := (u.info.score (Access.refl G) i j).natural
  have h := (u.lookup i).num.add y
  have x := Opt.choose v.present h.some (Opt.none _)
  have r := Opt.choose (u.lookup (Idx.const _ 0)).present (Opt.none _) u.info.offer
  have z := Opt.choose u.info.seed r x
  have c := u.info.vertex (Access.refl G) (u.info.rows.add j)
  refine (z.join c).same ?_
  intro i
  simpa only [SCPU.Sheet.score,id,Int.toNat_natCast] using!
    SCPU.Sheet.offer_eq (e i) (p i) (s i)

theorem PageState.put (u : G.PageState e p s W) (i₁ : G.Idx k) (x : G.Idx a)
    (b : ∀ i, k i < (p i).size) :
    G.Fast (fun i => record (p i) ((p i).put (s i) (k i) (a i))) := by
  have y := u.enrolled i₁ x
  have g := u.info
  have m := u.machine
  have ins := m.insert g.score y g.rows g.cols i₁
  have del := m.erase g.score u.price g.rows g.cols (i₁.sub g.rows)
  have w := cond g.seed m.rep (cond (i₁.lt g.rows) ins.rep del.rep)
  have v : G.Fast (fun i => engine ((p i).put (s i) (k i) (a i)).engine) := by
    apply Fast.same w
    intro i
    rw [← SCPU.Sheet.update_engine]
    split <;> try split
    all_goals rfl
  refine Fast.pair ?_ v
  have tab : G.Fast (fun i => seen (p i) (s i)) := u.rep.left
  apply Fast.same (tab.put i₁ x.1)
  intro i
  unfold seen
  rw [← Trie.write (fun j => token ((s i).seen j))
    (fun j => token (((p i).put (s i) (k i) (a i)).seen j)) (b i)
      (by intro j _ ne;rw [Page.seen_put,ite_eq_right ne])]
  rw [Page.seen_put,ite_eq_left rfl]
  rfl

end Planar.SCPU.Ctx
