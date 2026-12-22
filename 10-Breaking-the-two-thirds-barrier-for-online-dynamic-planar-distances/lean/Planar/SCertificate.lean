module
public import Planar.QRoot

@[expose] public section

namespace Planar.QCircuit.Layout
open Planar.Target

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f : Nat}
  {a : A.Tree} {s : Stripe a face} {P : F → Prop} {e : D} {x y : F}

theorem Tree.has_level (a : A.Tree) (v : V) (i : Nat) (h : i ≤ a.depth v) : ∃ y, a.depth y = i := by
    by_cases t : i = a.depth v
    · exact ⟨v,t.symm⟩
    have ne : v ≠ a.root := fun u => by rw [u,a.zero] at h t; omega
    have := a.rise _ ne
    exact has_level a (a.parent v) i (by unfold Tree.parent;omega)
termination_by a.depth v
decreasing_by exact a.less ne

theorem Tree.level_lt (a : A.Tree) (I : Index V n) (x : V) : a.depth x < n := by
  have z := le_subset (xs:=List.range (a.depth x+1)) (ys:=I.list.map a.depth)
    List.nodup_range (by
      intro i m
      obtain ⟨y,p⟩ := a.has_level x i (Nat.le_of_lt_succ (List.mem_range.mp m))
      exact List.mem_map.mpr ⟨y,I.all _,p⟩)
  rwa [List.length_range,List.length_map,I.length] at z

def fill (A : Layout V D) (P : V → Prop) (x y : V) :=
  Neg (A.Component (Neg (A.Component P x)) y)

theorem fill_spec (ok : A.Valid face) {P : V → Prop} {x y : V} (p : P x) (q : ¬P y) :
    A.Bond (A.fill P x y) ∧ A.fill P x y x ∧ ¬ A.fill P x y y ∧
    ∀ d, A.Cut (A.fill P x y) d → A.Cut P d := by
  let C := A.Component P x
  let T := A.Component (Neg C) y
  have u : C x := Component.self _ p
  have v : T y := Component.self _ (show Neg C y from fun h => q h.2.1)
  have r : ¬T x := fun h => h.2.1 u
  have m := Component.complement ok (Component.connected ok P x) u y
  have l : A.Connected (Neg (Neg T)) := by
    rw [show Neg (Neg T) = T from by funext a; simp [Neg]]
    exact Component.connected ok _ _
  have no : ¬Neg T y := fun h => h v
  refine ⟨⟨m,l,change ok (show Neg T x from r) no⟩,r,no,?_⟩
  intro d h
  exact Component.sub ok ((neg_cut _ _ _).mp (Component.sub ok ((neg_cut _ _ _).mp h)))

theorem Cycle.fill_trim (c : Cycle a face P e) (b : Fits s P e) (G : A.Sphere face n h f)
    (hx : s.core x) (hy : s.core y) (p : P x) (q : ¬P y) :
    let B := (A.mirror face).fill (s.trim P) x y
    (A.mirror face).Bond B ∧ s.Sub P B ∧ ∀ v, s.core v → B v = P v := by
  intro B
  obtain ⟨w,u,v,k⟩ := fill_spec (P:=s.trim P) G.toValid.mirror (x:=x) (y:=y)
    ⟨hx,p⟩ (fun z => q z.2)
  have sub : s.Sub P B := k
  let R := residue (s.trim P) B
  have yes : s.trim P x := ⟨hx,p⟩
  have no : ¬R x := fun ne => ne (propext ⟨fun _ => u,fun _ => yes⟩)
  refine ⟨w,sub,fun t ht => ?_⟩
  apply Classical.byContradiction
  intro ne
  have diff : R t := by
    intro eq
    exact ne (by simpa only [Stripe.trim,ht,true_and] using eq.symm)
  obtain ⟨d,l,r⟩ := c.meet b G.darts sub sub.remains (s.core_transition G hx hy u v)
    (s.core_transition G ht hx diff no)
  exact sub.disjoint d l r

abbrev Ticket (F : Type) (n : Nat) := Bool × Fin (n+1) × Fin (n+1) × F × F × F × F

def Ticket.mask (a : A.Tree) {face : D → F} (b : (A.mirror face).Tree)
    (l u : Nat) (w z t : F) :=
  (Ice a face l w t ∧ ¬ Ice a face u (face (b.pick z)) t) ∧ b.Under z t

def Ticket.color (a : A.Tree) {face : D → F} (b : (A.mirror face).Tree)
    (r : Ticket F n) : F → Prop :=
  let (isIce,l,u,w,z,i,j) := r
  if isIce then Ice a face l.val w
  else (A.mirror face).fill (Ticket.mask a b l.val u.val w z) i j

def capLevel (n i : Nat) : Fin (n+1) := ⟨min i n,by omega⟩

theorem ice_empty (G : A.Sphere face n h f) (a : A.Tree) {i} (le : n ≤ i) (x y) :
    ¬Ice a face i x y := by
  intro m
  obtain ⟨d,g⟩ := G.regions.full x
  exact Nat.not_le_of_lt (a.level_lt G.vertices _) (Nat.le_trans le (m.1 d g))

theorem ice_cap (G : A.Sphere face n h f) (a : A.Tree) (i : Nat) (x) :
    Ice a face (capLevel n i).val x = Ice a face i x := by
  by_cases h : i ≤ n
  · simp [capLevel,Nat.min_eq_left h]
  · funext y
    have z : n ≤ (capLevel n i).val := by simp [capLevel];omega
    simp [ice_empty G a z x y,ice_empty G a (show n ≤ i by omega) x y]


variable {b : (A.mirror face).Tree} {z : F} {t : Nat}

theorem Ticket.fromBand (G : A.Sphere face n h f) (w : F → Nat)
    (pos : 0 < G.faces.weight w) (c : Cycle a face (b.Under z) (b.pick z))
    (bal : Balanced G.faces w 4 (b.Under z))
    (fit : Fits s (b.Under z) (b.pick z)) (l : Light G.faces w s.bottom)
    (r : Light G.faces w s.top)
    (q : G.darts.count (Horizontal a s.lo) ≤ t) (u : G.darts.count (Horizontal a s.hi) ≤ t)
    (band : s.hi ≤ s.lo+2*t) (j : F) (bot : s.bottom = Neg (Ice a face s.lo j))
    (top : (∀ v, ¬s.top v) ∨ s.top = Ice a face s.hi (face (b.pick z))) :
    ∃ r : Ticket F n, Short G w (10*t+2) (color a b r) := by
  have p := saved s G.faces w l r bal.1
  have v := saved s G.faces w l r bal.2
  obtain ⟨x,hx,g⟩ := G.faces.nonempty w (P:=s.trim (b.Under z)) (by omega)
  obtain ⟨y,hy,d⟩ := G.faces.nonempty w (P:=s.trim (Neg (b.Under z))) (by omega)
  obtain ⟨bond,sub,eq⟩ := c.fill_trim fit G hx hy g d
  have lim := c.length fit sub G.darts
  obtain ⟨m,hm⟩ : ∃ m : Fin (n+1), s.top = Ice a face m.val (face (b.pick z)) := by
    rcases top with tt|tt
    · refine ⟨⟨n,by omega⟩,?_⟩
      funext v
      exact propext ⟨fun e => False.elim (tt v e),
        fun e => False.elim (ice_empty G a (Nat.le_refl n) _ _ e)⟩
    · exact ⟨capLevel n s.hi,tt.trans (ice_cap G _ _ _).symm⟩
  let k := capLevel n s.lo
  have shape : mask a b k.val m.val j z = s.trim (b.Under z) := by
    funext v
    unfold mask Stripe.trim Stripe.core
    rw [bot,hm,show Ice a face k.val j = Ice a face s.lo j from ice_cap G _ _ _]
    simp [Neg]
  refine ⟨(false,k,m,j,z,x,y),?_⟩
  change Short G w _ ((A.mirror face).fill (mask a b k.val m.val j z) x y)
  rw [shape]
  refine ⟨bond,⟨?_,?_⟩,by omega⟩
  · exact Nat.le_trans p (Nat.mul_le_mul_left 12
      (G.faces.mono w (fun x h => Eq.mpr (eq x h.1) h.2)))
  · exact Nat.le_trans v (Nat.mul_le_mul_left 12
      (G.faces.mono w (fun x h p => h.2 (Eq.mp (eq x h.1) p))))

theorem Ticket.short (G : A.Sphere face n h f) (tri : A.Tri) (simple : A.Loopless)
    (w : F → Nat) (pos : 0 < G.faces.weight w) (c : Cycle a face (b.Under z) (b.pick z))
    (bal : Balanced G.faces w 4 (b.Under z)) (pt : 0 < t) (gt : h ≤ t*t) :
    ∃ r : Ticket F n, Short G w (10*t+2) (color a b r) := by
  obtain ⟨l,early,late⟩ := giant_last G a w pos
  obtain ⟨lo,u,v,slo⟩ := cheap_before a simple G.darts l pt gt
  obtain ⟨hi,j,k,shi⟩ := cheap_after a G.darts (l+1) pt gt
  obtain ⟨x,hx⟩ := early lo u
  have outside := late hi j
  by_cases light : ∀ y, Light G.faces w (Ice a face hi y)
  · obtain ⟨s,left,right,bot,top,good⟩ := c.select tri (show lo < hi by omega) x
    refine fromBand G w pos c bal good ?_ ?_ (by rwa [left]) (by rwa [right])
      (by omega) x (by rwa [left]) (by rwa [right])
    · unfold Light
      rw [bot]
      have := G.faces.split_mass w (Ice a face lo x)
      omega
    · rcases top with q|q
      · unfold Light; rw [G.faces.zero w q]; omega
      · rw [q]; exact light _
  · have no : ∃ y, ¬Light G.faces w (Ice a face hi y) :=
      Classical.byContradiction fun a => light (fun y => Classical.byContradiction fun u => a ⟨y,u⟩)
    obtain ⟨y,large⟩ := no
    let B := Ice a face hi y
    have left : G.faces.weight w < 12*G.faces.mass w B := Nat.lt_of_not_le large
    have len : 12*G.faces.mass w B ≤ 11*G.faces.weight w :=
      Nat.le_of_not_lt (fun h => outside ⟨y,h⟩)
    have sum := G.faces.split_mass w B
    obtain ⟨u,hu⟩ := G.faces.nonempty w (P:=B) (by omega)
    obtain ⟨v,hv⟩ := G.faces.nonempty w (P:=Neg B) (by omega)
    have yes : (A.mirror face).Connected B := Component.connected G.toValid.mirror _ _
    have rim := upper_rim G.toValid tri c.bfs (show 0 < hi by omega) y
    have small : G.darts.count (A.Cross face B) ≤ G.darts.count (Horizontal a hi) :=
      G.darts.mono _ rim.level
    refine ⟨(true,capLevel n hi,capLevel n 0,y,z,x,y),?_⟩
    change Short G w _ (Ice a face (capLevel n hi).val y)
    rw [ice_cap G]
    change Short G w _ B
    exact ⟨⟨yes,rim.outer,change G.toValid.mirror hu hv⟩,⟨by omega,by omega⟩,by omega⟩

theorem Ticket.exists_short (G : A.Sphere face n h f) (tri : A.Tri) (simple : A.Loopless)
    (a : A.Tree) (l : a.Shallow (fun _ => True)) (b : (A.mirror face).Tree) (ab : Pair a b)
    (w : F → Nat) (pos : 0 < G.faces.weight w) (small : ∀ x, 4*w x ≤ G.faces.weight w) :
    ∃ r : Ticket F n, Short G w (10*side h+2) (color a b r) := by
  obtain ⟨x,nx,bal⟩ := middle G.toValid tri b G.faces w pos small
  exact short G tri simple w pos ⟨G.toValid,l,simple _,ab.boundary G.toValid G.darts nx⟩
    bal (side_bounds h).1 (side_bounds h).2.1


namespace Region
variable (R : A.Region face) (G : A.Sphere face n h f)

def Accept (k : Phase) (P : R.Tile → Prop) :=
  (R.fan.mirror R.tile).Bond P ∧ R.boundary G P ≤ sepCost h ∧
  12*R.share G P k ≤ 11*R.tally G k+12 ∧
  12*R.share G (Neg P) k ≤ 11*R.tally G k+12

theorem ticket_split (large : 12 ≤ h) (k : Phase)
    (a : R.fan.Tree) (l₀ : a.Shallow (fun _ => True))
    (b₀ : (R.fan.mirror R.tile).Tree) (ab : Pair a b₀) :
    ∃ r : Ticket R.Tile (n + G.faces.count R.hole), R.Accept G k (Ticket.color a b₀ r) := by
  let l := if 12 ≤ R.tally G k then k else Phase.size
  have b : 12 ≤ R.tally G l := by
    unfold l
    split
    · assumption
    · exact large
  have q : (R.tiles G).weight (R.votes G l) ≥ 12 := by rwa [R.total_votes]
  obtain ⟨r,t⟩ := Ticket.exists_short (R.starSphere G) R.tri R.no_loop a l₀ b₀ ab (R.votes G l)
    (show 0 < (R.tiles G).weight _ by omega)
    (fun x => show 4*R.votes G l x ≤ (R.tiles G).weight _ from by
      have := R.weights G l x; omega)
  let P := Ticket.color a b₀ r
  have len : R.boundary G P ≤ 40*Layout.side h+2 := by
    have lim := R.fit_cost G
    unfold sepCost at lim
    exact Nat.le_trans t.size (by omega)
  refine ⟨r,?_⟩
  change R.Accept G k P
  refine ⟨t.bond,len,?_⟩
  by_cases kl : 12 ≤ R.tally G k
  · have el : l = k := ite_eq_left kl
    have eq := (R.tiles G).split_mass (R.votes G l) P
    have h0 : Balanced (R.tiles G) (R.votes G l) 12 P := t.balance
    unfold Balanced at h0
    rw [el,R.picked,R.picked,R.total_votes] at eq h0
    omega
  · have upper (v) : R.share G v k ≤ R.tally G k := by
      rw [←R.picked,←R.total_votes]
      exact (R.tiles G).sub _ _
    have := upper P
    have := upper (Neg P)
    omega

end Region
end Planar.QCircuit.Layout
