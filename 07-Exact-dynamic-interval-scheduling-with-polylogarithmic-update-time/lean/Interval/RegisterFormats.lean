module

public import Interval.RegisterHost

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Registers

open Storage (after entry Account Banks Sees Pathway valid)

/- A numeric field is classified by its actual use. Operands of
greedy addition in the search ports fit cap. The resulting tag can
hold twice cap in an assembly port. Index reads return to cap by
the clean-cell bound. Heap references are covered by BanksFit with
Storage.valid. Vector lengths of owned buffers follow from scratch. -/
def request (σ : Scale) (δ : Nat) : {a : Port} → Req τ a → Prop
  | _,.first _ n p a => n ≤ σ.cap ∧ Pointer (2*σ.cap) δ p ∧ a ≤ σ.cap
  | _,.border _ _ n p => n ≤ σ.cap ∧ Pointer (2*σ.cap) δ p
  | _,.meld _ k n p q => Pos δ k ∧ n ≤ σ.cap ∧ Pointer (2*σ.cap) δ p ∧ Pointer (2*σ.cap) δ q
  | _,.clip _ _ k n p => Pos δ k ∧ n ≤ σ.cap ∧ Pointer (2*σ.cap) δ p
  | _,.merge _ k p q => Pos δ k ∧ Pointer (2*σ.cap) δ p ∧ Pointer (2*σ.cap) δ q
  | _,.dye _ _ p v => PairFit (2*σ.cap) δ p ∧ Val (2*σ.cap) δ v
  | _,.spread _ k p q v => Pos δ k ∧ PairFit (2*σ.cap) δ p ∧ PairFit (2*σ.cap) δ q ∧ Val (2*σ.cap) δ v
  | _,.mask _ k p q => Pos δ k ∧ PairFit (2*σ.cap) δ p ∧ PairFit (2*σ.cap) δ q
  | _,.fuse _ k p q => Pos δ k ∧ PairFit (2*σ.cap) δ p ∧ PairFit (2*σ.cap) δ q
  | _,.slice _ _ k s => Pos δ k ∧ SourceFit (2*σ.cap) δ s
  | _,.assemble _ m s => PlanFit (2*σ.cap) δ m ∧ SourceFit (2*σ.cap) δ s
  | _,.point _ x n p => Pos δ x ∧ n ≤ σ.cap ∧ Pointer σ.cap δ p
  | _,.inverse _ k z n p a => k ≤ 2*σ.cap ∧ Pos δ z ∧ n ≤ σ.cap ∧ Pointer σ.cap δ p ∧ Pos δ a
  | _,.suffix _ x n p a => Pos δ x ∧ n ≤ σ.cap ∧ Pointer σ.cap δ p ∧ Label σ.cap δ a
  | _,.prefixPart _ x n p a => Pos δ x ∧ n ≤ σ.cap ∧ Pointer σ.cap δ p ∧ Label σ.cap δ a
  | _,.span _ x y n p => Pos δ x ∧ Pos δ y ∧ n ≤ σ.cap ∧ Pointer σ.cap δ p
  | _,.locate _ x n p => Pos δ x ∧ n ≤ σ.cap ∧ Pointer σ.cap δ p
  | _,.earlier _ y n p a => Pos δ y ∧ n ≤ σ.cap ∧ Pointer σ.cap δ p ∧ Pos δ a
  | _,.tall _ p q => Pointer σ.cap δ p ∧ Pointer σ.cap δ q
  | _,.observe _ t s x => Pointer σ.cap δ t ∧ Pointer σ.cap δ s ∧ Pos δ x
  | _,.seek _ u k z => WindowFit σ.cap δ u ∧ k ≤ 2*σ.cap ∧ Pos δ z
  | _,.ask _ u a b i j => WindowFit σ.cap δ u ∧ Pos δ a ∧ Pos δ b ∧ Val σ.cap δ i ∧ Val σ.cap δ j
  | _,.probe _ u v a b => WindowFit σ.cap δ u ∧ WindowFit σ.cap δ v ∧ Pos δ a ∧ Pos δ b
  | _,.both _ u v c k z => WindowFit σ.cap δ u ∧ WindowFit σ.cap δ v ∧ c ≤ σ.cap ∧ k ≤ 2*σ.cap ∧ Pos δ z
  | _,.joinTest _ u v a b => WindowFit σ.cap δ u ∧ WindowFit σ.cap δ v ∧ Pos δ a ∧ Pos δ b
  | _,.changeTest _ u v old y a b => WindowFit σ.cap δ u ∧ WindowFit σ.cap δ v ∧ Pointer σ.cap δ old ∧ Pos δ y ∧ Pos δ a ∧ Pos δ b
  | _,.emit _ test n a b rest => TestFit σ.cap δ test ∧ n ≤ σ.cap ∧ Pos δ a ∧ Pos δ b ∧ CommandsFit (2*σ.cap) δ rest
  | _,.send _ a n p rest => Pos δ a ∧ n ≤ σ.cap ∧ Pointer σ.cap δ p ∧ CommandsFit (2*σ.cap) δ rest
  | _,.plan d n xs => d ≤ σ.cap ∧ n ≤ σ.cap ∧ CommandsFit (2*σ.cap) δ xs
  | _,.compile _ s _ xs => SourceFit (2*σ.cap) δ s ∧ BatchFit σ.cap δ xs
  | _,.repair _ w x s test _ => Param σ w ∧ Pos δ x ∧ SourceFit (2*σ.cap) δ s ∧ TestFit σ.cap δ test
  | _,.copy _ _ m base => PairFit σ.cap δ m ∧ Pointer σ.cap δ base
  | _,.append xs ys => JobsFit (τ:=τ) σ.cap xs ∧ JobsFit (τ:=τ) σ.cap ys
  | _,.enumerate _ n p => n ≤ σ.cap ∧ Pointer σ.cap δ p
  | _,.partition x xs => TokenFit σ.cap x ∧ JobsFit (τ:=τ) σ.cap xs
  | _,.construct w z t _ xs s => Param σ w ∧ FenceFit σ.cap z ∧ TreeFit σ.cap t ∧ JobsFit (τ:=τ) σ.cap xs ∧ BaseFit σ.cap δ s
  | _,.rejoin w z x _ old s l r y size => Param σ w ∧ FenceFit σ.cap z ∧ TokenFit σ.cap x ∧ RegionFit σ.cap δ old ∧ BaseFit σ.cap δ s ∧ RegionFit σ.cap δ l ∧ RegionFit σ.cap δ r ∧ Pos δ y ∧ size ≤ σ.cap
  | _,.revise w z i t _ u s => Param σ w ∧ FenceFit σ.cap z ∧ i.key ≤ σ.cap ∧ TreeFit σ.cap t ∧ RegionFit σ.cap δ u ∧ BaseFit σ.cap δ s
  | _,.move w z path t _ u s => Param σ w ∧ FenceFit σ.cap z ∧ path.length ≤ σ.cap ∧ TreeFit σ.cap t ∧ RegionFit σ.cap δ u ∧ BaseFit σ.cap δ s
  | _,.sweep _ t _ u s => TreeFit σ.cap t ∧ RegionFit σ.cap δ u ∧ BaseFit σ.cap δ s
  | _,.owns _ i t p => i.key ≤ σ.cap ∧ TreeFit σ.cap t ∧ Pointer σ.cap δ p
  | _,.collect _ n p => n ≤ σ.cap ∧ Pointer σ.cap δ p
  | _,.reframe w path t _ n p => Param σ w ∧ path.length ≤ σ.cap ∧ TreeFit σ.cap t ∧ n ≤ σ.cap ∧ Pointer σ.cap δ p
  | _,.evacuate t _ _ n p => TreeFit σ.cap t ∧ n ≤ σ.cap ∧ Pointer σ.cap δ p
  | _,.pop w t i _ n p => Param σ w ∧ TreeFit σ.cap t ∧ i.key ≤ σ.cap ∧ n ≤ σ.cap ∧ Pointer σ.cap δ p
  | _,.push w t _ r xs p => Param σ w ∧ TreeFit σ.cap t ∧ r ≤ σ.cap ∧ JobsFit (τ:=τ) σ.cap xs ∧ Pointer σ.cap δ p
  | _,.carry w t _ r xs n p => Param σ w ∧ TreeFit σ.cap t ∧ r ≤ σ.cap ∧ JobsFit (τ:=τ) σ.cap xs ∧ n ≤ σ.cap ∧ Pointer σ.cap δ p
  | _,.lookup s d k => SlotsFit σ.cap s ∧ d ≤ σ.bits ∧ k ≤ σ.cap
  | _,.assign s v d k => SlotsFit σ.cap s ∧ ItemFit (τ:=τ) σ.cap v ∧ d ≤ σ.bits ∧ k ≤ σ.cap
  | _,.tabulate w xs => Param σ w ∧ JobsFit (τ:=τ) σ.cap xs
  | _,.bisect d xs => d ≤ σ.cap ∧ JobsFit (τ:=τ) σ.cap xs
  | _,.weave xs ys => JobsFit (τ:=τ) σ.cap xs ∧ JobsFit (τ:=τ) σ.cap ys
  | _,.sort d xs => d ≤ σ.cap ∧ JobsFit (τ:=τ) σ.cap xs
  | _,.map xs => JobsFit (τ:=τ) σ.cap xs
  | _,.split d xs => d ≤ σ.cap ∧ ToksFit σ.cap xs
  | _,.select d xs => d ≤ σ.cap ∧ ToksFit σ.cap xs
  | _,.flatten t => TreeFit σ.cap t
  | _,.concat xs ys => ToksFit σ.cap xs ∧ ToksFit σ.cap ys
  | _,.inject x xs => TokenFit σ.cap x ∧ ToksFit σ.cap xs
  | _,.replace t x => TreeFit σ.cap t ∧ TokenFit σ.cap x
  | _,.insert x t => TokenFit σ.cap x ∧ TreeFit σ.cap t
  | _,.retire t path => TreeFit σ.cap t ∧ path.length ≤ σ.cap
  | _,.setup w xs => Param σ w ∧ JobsFit (τ:=τ) σ.cap xs
  | _,.route w t s i => Param σ w ∧ TreeFit σ.cap t ∧ SlotsFit σ.cap s ∧ i.key ≤ σ.cap
  | _,.stage w _ s e => Param σ w ∧ CtlFit σ.cap δ s ∧ keySmall (τ:=τ) σ.n e
  | _,.build w xs => Param σ w ∧ JobsFit (τ:=τ) σ.cap xs
  | _,.reset w _ u => Param σ w ∧ CtlFit σ.cap δ u
  | _,.refresh _ u => CtlFit σ.cap δ u
  | _,.width n d => n ≤ σ.cap ∧ d ≤ σ.bits
  | _,.read _ p => Pointer σ.cap δ p
  | _,.init w xs => Param σ w ∧ JobsFit (τ:=τ) σ.cap xs
  | _,.edit w s e => Param σ w ∧ StateFit σ.cap δ s ∧ keySmall (τ:=τ) σ.n e
  | _,.query s => StateFit σ.cap δ s

def frame (σ : Scale) (δ : Nat) : {a d : Port} → Frame τ a d → Prop
  | _,_,.boundary k => Pos δ k
  | _,_,.balanceL k p => Pos δ k ∧ Pointer (2*σ.cap) δ p
  | _,_,.balanceR k p => Pos δ k ∧ Pointer (2*σ.cap) δ p
  | _,_,.increase n => n ≤ σ.cap
  | _,_,.clipJoin _ k p => Pos δ k ∧ Pointer (2*σ.cap) δ p
  | _,_,.seam _ k p q => Pos δ k ∧ Pointer (2*σ.cap) δ p ∧ Pointer (2*σ.cap) δ q
  | _,_,.cross _ p q n => Pointer (2*σ.cap) δ p ∧ Pointer (2*σ.cap) δ q ∧ n ≤ σ.cap
  | _,_,.trimmed k p n => Pos δ k ∧ Pointer (2*σ.cap) δ p ∧ n ≤ σ.cap
  | _,_,.fill _ _ p v => PairFit (2*σ.cap) δ p ∧ Val (2*σ.cap) δ v
  | _,_,.dyed _ k v n => Pos δ k ∧ Val (2*σ.cap) δ v ∧ n ≤ σ.cap
  | _,_,.coat k q v => Pos δ k ∧ PairFit (2*σ.cap) δ q ∧ Val (2*σ.cap) δ v
  | _,_,.coated k p n => Pos δ k ∧ Pointer (2*σ.cap) δ p ∧ n ≤ σ.cap
  | _,_,.sampleMask _ k p q => Pos δ k ∧ PairFit (2*σ.cap) δ p ∧ PairFit (2*σ.cap) δ q
  | _,_,.selected _ k p q a n => Pos δ k ∧ PairFit (2*σ.cap) δ p ∧ PairFit (2*σ.cap) δ q ∧ Label (2*σ.cap) δ a ∧ n ≤ σ.cap
  | _,_,.fuseFull k p q => Pos δ k ∧ PairFit (2*σ.cap) δ p ∧ PairFit (2*σ.cap) δ q
  | _,_,.fuseMask full n => Pointer (2*σ.cap) δ full ∧ n ≤ σ.cap
  | _,_,.sliceFull _ k mask base => Pos δ k ∧ Pointer (2*σ.cap) δ mask ∧ Pointer (2*σ.cap) δ base
  | _,_,.sliceMask _ k full base n => Pos δ k ∧ Pointer (2*σ.cap) δ full ∧ Pointer (2*σ.cap) δ base ∧ n ≤ σ.cap
  | _,_,.sliceBase mask full n => Pointer (2*σ.cap) δ mask ∧ Pointer (2*σ.cap) δ full ∧ n ≤ σ.cap
  | _,_,.halfL k l r s => Pos δ k ∧ PlanFit (2*σ.cap) δ l ∧ PlanFit (2*σ.cap) δ r ∧ SourceFit (2*σ.cap) δ s
  | _,_,.halfR k l r left n => Pos δ k ∧ PlanFit (2*σ.cap) δ l ∧ PlanFit (2*σ.cap) δ r ∧ SourceFit (2*σ.cap) δ left ∧ n ≤ σ.cap
  | _,_,.assembledL k r other n => Pos δ k ∧ PlanFit (2*σ.cap) δ r ∧ SourceFit (2*σ.cap) δ other ∧ n ≤ σ.cap
  | _,_,.assembledR k left n => Pos δ k ∧ PairFit (2*σ.cap) δ left ∧ n ≤ σ.cap
  | _,_,.united n => n ≤ σ.cap
  | _,_,.suffix _ y n p => Pos δ y ∧ n ≤ σ.cap ∧ Pointer σ.cap δ p
  | _,_,.pick v => Label σ.cap δ v
  | _,_,.firstHit _ p q => Pointer σ.cap δ p ∧ Pointer σ.cap δ q
  | _,_,.isSome => True
  | _,_,.atPoint _ s x => Pointer σ.cap δ s ∧ Pos δ x
  | _,_,.atJob x => Pos δ x
  | _,_,.threshold _ s k z => Pointer σ.cap δ s ∧ k ≤ 2*σ.cap ∧ Pos δ z
  | _,_,.later a => Pos δ a
  | _,_,.filter k => Pos δ k
  | _,_,.last => True
  | _,_,.probeFirst _ u v a b => WindowFit σ.cap δ u ∧ WindowFit σ.cap δ v ∧ Pos δ a ∧ Pos δ b
  | _,_,.probeSecond _ u v a b i => WindowFit σ.cap δ u ∧ WindowFit σ.cap δ v ∧ Pos δ a ∧ Pos δ b ∧ Val σ.cap δ i
  | _,_,.probeHit _ v x y => WindowFit σ.cap δ v ∧ Pos δ x ∧ Pos δ y
  | _,_,.probeValue => True
  | _,_,.probeL _ v x y => WindowFit σ.cap δ v ∧ Pos δ x ∧ Pos δ y
  | _,_,.probeR _ v x y i => WindowFit σ.cap δ v ∧ Pos δ x ∧ Pos δ y ∧ Val σ.cap δ i
  | _,_,.both _ u c => WindowFit σ.cap δ u ∧ c ≤ σ.cap
  | _,_,.joinL _ u v a b => WindowFit σ.cap δ u ∧ WindowFit σ.cap δ v ∧ Pos δ a ∧ Pos δ b
  | _,_,.joinR _ u v a b l => WindowFit σ.cap δ u ∧ WindowFit σ.cap δ v ∧ Pos δ a ∧ Pos δ b ∧ Val σ.cap δ l
  | _,_,.joinX _ u v a b l r => WindowFit σ.cap δ u ∧ WindowFit σ.cap δ v ∧ Pos δ a ∧ Pos δ b ∧ Val σ.cap δ l ∧ Val σ.cap δ r
  | _,_,.joinY _ u v a b l r p => WindowFit σ.cap δ u ∧ WindowFit σ.cap δ v ∧ Pos δ a ∧ Pos δ b ∧ Val σ.cap δ l ∧ Val σ.cap δ r ∧ Val σ.cap δ p
  | _,_,.joinHit _ u v c s t => WindowFit σ.cap δ u ∧ WindowFit σ.cap δ v ∧ c ≤ σ.cap ∧ Val (2*σ.cap) δ s ∧ Val (2*σ.cap) δ t
  | _,_,.splitOn => True
  | _,_,.changeL _ u v old y a b => WindowFit σ.cap δ u ∧ WindowFit σ.cap δ v ∧ Pointer σ.cap δ old ∧ Pos δ y ∧ Pos δ a ∧ Pos δ b
  | _,_,.changeR _ u v old y a b l => WindowFit σ.cap δ u ∧ WindowFit σ.cap δ v ∧ Pointer σ.cap δ old ∧ Pos δ y ∧ Pos δ a ∧ Pos δ b ∧ Val σ.cap δ l
  | _,_,.choice _ test n a b rest => TestFit σ.cap δ test ∧ n ≤ σ.cap ∧ Pos δ a ∧ Pos δ b ∧ CommandsFit (2*σ.cap) δ rest
  | _,_,.emitR _ test n a k => TestFit σ.cap δ test ∧ n ≤ σ.cap ∧ Pos δ a ∧ Pos δ k
  | _,_,.emitL r => r ≤ σ.cap
  | _,_,.sendR _ a n p => Pos δ a ∧ n ≤ σ.cap ∧ Pointer σ.cap δ p
  | _,_,.sendL r d => r ≤ σ.cap ∧ d ≤ σ.cap
  | _,_,.planL d n => d ≤ σ.cap ∧ n ≤ σ.cap
  | _,_,.planR k l d => Pos δ k ∧ PlanFit (2*σ.cap) δ l ∧ d ≤ σ.cap
  | _,_,.planned _ s _ time => SourceFit (2*σ.cap) δ s ∧ time ≤ σ.cap
  | _,_,.compiled _ time ticks => time ≤ σ.cap ∧ ticks ≤ σ.cap
  | _,_,.compile _ s _ => SourceFit (2*σ.cap) δ s
  | _,_,.cons i => i.key ≤ σ.cap
  | _,_,.listedL _ n p => n ≤ σ.cap ∧ Pointer σ.cap δ p
  | _,_,.listedR xs => JobsFit (τ:=τ) σ.cap xs
  | _,_,.partition i _ => i.key ≤ σ.cap
  | _,_,.divide w z x l r _ s => Param σ w ∧ FenceFit σ.cap z ∧ TokenFit σ.cap x ∧ TreeFit σ.cap l ∧ TreeFit σ.cap r ∧ BaseFit σ.cap δ s
  | _,_,.madeL w z x r ys base s => Param σ w ∧ FenceFit σ.cap z ∧ TokenFit σ.cap x ∧ TreeFit σ.cap r ∧ JobsFit (τ:=τ) σ.cap ys ∧ Pointer σ.cap δ base ∧ BaseFit σ.cap δ s
  | _,_,.madeR w z x l base d => Param σ w ∧ FenceFit σ.cap z ∧ TokenFit σ.cap x ∧ RegionFit σ.cap δ l ∧ Pointer σ.cap δ base ∧ d ≤ σ.cap
  | _,_,.height w z x _ l r base d => Param σ w ∧ FenceFit σ.cap z ∧ TokenFit σ.cap x ∧ RegionFit σ.cap δ l ∧ RegionFit σ.cap δ r ∧ Pointer σ.cap δ base ∧ d ≤ σ.cap
  | _,_,.makeNode x l r d => TokenFit σ.cap x ∧ RegionFit σ.cap δ l ∧ RegionFit σ.cap δ r ∧ d ≤ σ.cap
  | _,_,.newHeight w z x _ a base l r y size => Param σ w ∧ FenceFit σ.cap z ∧ TokenFit σ.cap x ∧ PairFit σ.cap δ a ∧ Pointer σ.cap δ base ∧ RegionFit σ.cap δ l ∧ RegionFit σ.cap δ r ∧ Pos δ y ∧ size ≤ σ.cap
  | _,_,.repaired x l r y size => TokenFit σ.cap x ∧ RegionFit σ.cap δ l ∧ RegionFit σ.cap δ r ∧ Pos δ y ∧ size ≤ σ.cap
  | _,_,.editL _ w z x old s right => Param σ w ∧ FenceFit σ.cap z ∧ TokenFit σ.cap x ∧ RegionFit σ.cap δ old ∧ BaseFit σ.cap δ s ∧ RegionFit σ.cap δ right
  | _,_,.editPoint w z x _ old s l r d => Param σ w ∧ FenceFit σ.cap z ∧ TokenFit σ.cap x ∧ RegionFit σ.cap δ old ∧ BaseFit σ.cap δ s ∧ RegionFit σ.cap δ l ∧ RegionFit σ.cap δ r ∧ d ≤ σ.cap
  | _,_,.editR w z x old s left => Param σ w ∧ FenceFit σ.cap z ∧ TokenFit σ.cap x ∧ RegionFit σ.cap δ old ∧ BaseFit σ.cap δ s ∧ RegionFit σ.cap δ left
  | _,_,.rebuild w z t _ s => Param σ w ∧ FenceFit σ.cap z ∧ TreeFit σ.cap t ∧ BaseFit σ.cap δ s
  | _,_,.moveL x old right => TokenFit σ.cap x ∧ PairFit σ.cap δ old ∧ RegionFit σ.cap δ right
  | _,_,.moveR x old left => TokenFit σ.cap x ∧ PairFit σ.cap δ old ∧ RegionFit σ.cap δ left
  | _,_,.sweepL _ x r old rest base s => TokenFit σ.cap x ∧ TreeFit σ.cap r ∧ PairFit σ.cap δ old ∧ RegionFit σ.cap δ rest ∧ Pointer σ.cap δ base ∧ BaseFit σ.cap δ s
  | _,_,.sweepR _ x old base left d => TokenFit σ.cap x ∧ PairFit σ.cap δ old ∧ Pointer σ.cap δ base ∧ RegionFit σ.cap δ left ∧ d ≤ σ.cap
  | _,_,.collected _ n p => n ≤ σ.cap ∧ Pointer σ.cap δ p
  | _,_,.reframed w path t rank old => Param σ w ∧ path.length ≤ σ.cap ∧ TreeFit σ.cap t ∧ rank ≤ σ.cap ∧ RegionFit σ.cap δ old
  | _,_,.saved rank p d => rank ≤ σ.cap ∧ Pointer σ.cap δ p ∧ d ≤ σ.cap
  | _,_,.evacuated _ t rank old => TreeFit σ.cap t ∧ rank ≤ σ.cap ∧ RegionFit σ.cap δ old
  | _,_,.found w t i _ n p rank old => Param σ w ∧ TreeFit σ.cap t ∧ i.key ≤ σ.cap ∧ n ≤ σ.cap ∧ Pointer σ.cap δ p ∧ rank ≤ σ.cap ∧ RegionFit σ.cap δ old
  | _,_,.popped w t i rank old => Param σ w ∧ TreeFit σ.cap t ∧ i.key ≤ σ.cap ∧ rank ≤ σ.cap ∧ RegionFit σ.cap δ old
  | _,_,.updated rank p d => rank ≤ σ.cap ∧ Pointer σ.cap δ p ∧ d ≤ σ.cap
  | _,_,.carryJobs w t _ r xs n p => Param σ w ∧ TreeFit σ.cap t ∧ r ≤ σ.cap ∧ JobsFit (τ:=τ) σ.cap xs ∧ n ≤ σ.cap ∧ Pointer σ.cap δ p
  | _,_,.carryNext w t _ r n p => Param σ w ∧ TreeFit σ.cap t ∧ r ≤ σ.cap ∧ n ≤ σ.cap ∧ Pointer σ.cap δ p
  | _,_,.assignL s => SlotsFit σ.cap s
  | _,_,.assignR s => SlotsFit σ.cap s
  | _,_,.tabulate w i => Param σ w ∧ i.key ≤ σ.cap
  | _,_,.bisect i => i.key ≤ σ.cap
  | _,_,.cut d => d ≤ σ.cap
  | _,_,.sortL d ys => d ≤ σ.cap ∧ JobsFit (τ:=τ) σ.cap ys
  | _,_,.sortR xs => JobsFit (τ:=τ) σ.cap xs
  | _,_,.map x => TokenFit σ.cap x
  | _,_,.split x => TokenFit σ.cap x
  | _,_,.select d => d ≤ σ.cap
  | _,_,.selectL d x ys => d ≤ σ.cap ∧ TokenFit σ.cap x ∧ ToksFit σ.cap ys
  | _,_,.selectR x l => TokenFit σ.cap x ∧ TreeFit σ.cap l
  | _,_,.flatL x r => TokenFit σ.cap x ∧ TreeFit σ.cap r
  | _,_,.flatR xs x => ToksFit σ.cap xs ∧ TokenFit σ.cap x
  | _,_,.inject x => TokenFit σ.cap x
  | _,_,.replaced => True
  | _,_,.inserted => True
  | _,_,.insertL y r => TokenFit σ.cap y ∧ TreeFit σ.cap r
  | _,_,.insertR y l => TokenFit σ.cap y ∧ TreeFit σ.cap l
  | _,_,.retire r => TreeFit σ.cap r
  | _,_,.sorted w xs => Param σ w ∧ JobsFit (τ:=τ) σ.cap xs
  | _,_,.keys w xs => Param σ w ∧ JobsFit (τ:=τ) σ.cap xs
  | _,_,.spatial w xs => Param σ w ∧ JobsFit (τ:=τ) σ.cap xs
  | _,_,.dictionary t => TreeFit σ.cap t
  | _,_,.insertedAt w t s i => Param σ w ∧ TreeFit σ.cap t ∧ SlotsFit σ.cap s ∧ i.key ≤ σ.cap
  | _,_,.retired w s i t path => Param σ w ∧ SlotsFit σ.cap s ∧ i.key ≤ σ.cap ∧ TreeFit σ.cap t ∧ path.length ≤ σ.cap
  | _,_,.assigned t path => TreeFit σ.cap t ∧ path.length ≤ σ.cap
  | _,_,.routed w _ p i => Param σ w ∧ Pointer σ.cap δ p ∧ i.key ≤ σ.cap
  | _,_,.located w _ c => Param σ w ∧ CtlFit σ.cap δ c
  | _,_,.removed w t _ p i => Param σ w ∧ TreeFit σ.cap t ∧ Pointer σ.cap δ p ∧ i.key ≤ σ.cap
  | _,_,.ready w t s xs path => Param σ w ∧ TreeFit σ.cap t ∧ SlotsFit σ.cap s ∧ JobsFit (τ:=τ) σ.cap xs ∧ path.length ≤ σ.cap
  | _,_,.final t s d => TreeFit σ.cap t ∧ SlotsFit σ.cap s ∧ d ≤ σ.cap
  | _,_,.setup w xs => Param σ w ∧ JobsFit (τ:=τ) σ.cap xs
  | _,_,.opened t s rank => TreeFit σ.cap t ∧ SlotsFit σ.cap s ∧ rank ≤ σ.cap
  | _,_,.reset w => Param σ w
  | _,_,.refresh t s => TreeFit σ.cap t ∧ SlotsFit σ.cap s
  | _,_,.width => True
  | _,_,.report => True
  | _,_,.started w xs => Param σ w ∧ JobsFit (τ:=τ) σ.cap xs
  | _,_,.staged w s e => Param σ w ∧ StateFit σ.cap δ s ∧ keySmall (τ:=τ) σ.n e
  | _,_,.start => True
  | _,_,.settle w age seed delta => Param σ w ∧ age ≤ σ.cap ∧ seed ≤ σ.cap ∧ delta ≤ σ.cap
  | _,_,.install age dropped mid _ => age ≤ σ.cap ∧ dropped ≤ σ.cap ∧ CtlFit σ.cap δ mid
  | _,_,.finish _ c age seed delta dropped mid _ => CtlFit σ.cap δ c ∧ age ≤ σ.cap ∧ seed ≤ σ.cap ∧ delta ≤ σ.cap ∧ dropped ≤ σ.cap ∧ CtlFit σ.cap δ mid

def result (σ : Scale) (δ : Nat) : (a : Port) → Payload τ a → Prop
  | .first,v => Label (2*σ.cap) δ v.1 ∧ v.2 ≤ σ.cap
  | .border,v => May δ v.1 ∧ v.2 ≤ σ.cap
  | .rope,v => Pointer (2*σ.cap) δ v.value ∧ v.bill ≤ σ.cap
  | .panel,v => PairFit (2*σ.cap) δ v.value ∧ v.bill ≤ σ.cap
  | .source,v => SourceFit (2*σ.cap) δ v.value ∧ v.bill ≤ σ.cap
  | .tag,v => Label σ.cap δ v
  | .key,v => Pos δ v
  | .maybe,v => May δ v
  | .flag,_ => True
  | .value,v => Val σ.cap δ v
  | .choice,v => ChoiceFit (2*σ.cap) δ v
  | .batch,v => BatchFit σ.cap δ v
  | .median,v => MedianFit σ.cap δ v
  | .table,v => PairFit (2*σ.cap) δ v.value.out ∧ v.value.heap ≤ σ.cap
  | .jobs,v => JobsFit (τ:=τ) σ.cap v
  | .halves,v => JobsFit (τ:=τ) σ.cap v.1 ∧ JobsFit (τ:=τ) σ.cap v.2
  | .region,v => RegionFit σ.cap δ v.value.out ∧ v.value.heap ≤ σ.cap
  | .revision,v => RegionFit σ.cap δ v.value.out.1 ∧ Pos δ v.value.out.2 ∧ v.value.heap ≤ σ.cap
  | .stack,v => Pointer σ.cap δ v.value.out ∧ v.value.heap ≤ σ.cap
  | .item,v => ItemFit (τ:=τ) σ.cap v
  | .slots,v => SlotsFit σ.cap v
  | .tokens,v => ToksFit σ.cap v
  | .split,v => ToksFit σ.cap v.1 ∧ ToksFit σ.cap v.2
  | .tree,v => TreeFit σ.cap v
  | .path,v => v.length ≤ σ.cap
  | .moved,v => TreeFit σ.cap v.1 ∧ v.2.length ≤ σ.cap
  | .routed,v => TreeFit σ.cap v.1 ∧ SlotsFit σ.cap v.2.2 ∧ v.2.1.length ≤ σ.cap
  | .setup,v => TreeFit σ.cap v.1 ∧ SlotsFit σ.cap v.2
  | .operation,v => CtlFit σ.cap δ v.value.out ∧ v.value.heap ≤ σ.cap
  | .depth,v => v ≤ σ.bits
  | .finished,v => DoneFit σ.cap δ v
  | .number,v => v ≤ 2*σ.cap

variable {a c : Port}

def command (σ : Scale) (δ : Nat) : Instr τ a → Prop
  | .ret v => result σ δ a v
  | .go q => request σ δ q
  | .push q k => request σ δ q ∧ frame σ δ k

def stack (σ : Scale) (δ : Nat) : {a : Port} → Stack τ .finished a → Prop
  | _,.empty => True
  | _,.more k s => frame σ δ k ∧ stack σ δ s

def fields (σ : Scale) (δ : Nat) : Config τ .finished → Prop
  | .live i s => command σ δ i ∧ stack σ δ s
  | .halt v => DoneFit σ.cap δ v

attribute [local simp] request frame result command

end Registers
end Engine
end Interval.Live
