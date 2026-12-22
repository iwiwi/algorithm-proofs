module

public import Interval.StepTransactions

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

def dispatch : {a : Port} → Req τ a → Instr τ a
  | _,.first x0 x1 x2 x3 => op_first x0 x1 x2 x3
  | _,.border x0 x1 x2 x3 => op_border x0 x1 x2 x3
  | _,.meld x0 x1 x2 x3 x4 => op_meld x0 x1 x2 x3 x4
  | _,.clip x0 x1 x2 x3 x4 => op_clip x0 x1 x2 x3 x4
  | _,.merge x0 x1 x2 x3 => op_merge x0 x1 x2 x3
  | _,.dye x0 x1 x2 x3 => op_dye x0 x1 x2 x3
  | _,.spread x0 x1 x2 x3 x4 => op_spread x0 x1 x2 x3 x4
  | _,.mask x0 x1 x2 x3 => op_mask x0 x1 x2 x3
  | _,.fuse x0 x1 x2 x3 => op_fuse x0 x1 x2 x3
  | _,.slice x0 x1 x2 x3 => op_slice x0 x1 x2 x3
  | _,.assemble x0 x1 x2 => op_assemble x0 x1 x2
  | _,.point x0 x1 x2 x3 => op_point x0 x1 x2 x3
  | _,.inverse x0 x1 x2 x3 x4 x5 => op_inverse x0 x1 x2 x3 x4 x5
  | _,.suffix x0 x1 x2 x3 x4 => op_suffix x0 x1 x2 x3 x4
  | _,.prefixPart x0 x1 x2 x3 x4 => op_prefixPart x0 x1 x2 x3 x4
  | _,.span x0 x1 x2 x3 x4 => op_span x0 x1 x2 x3 x4
  | _,.locate x0 x1 x2 x3 => op_locate x0 x1 x2 x3
  | _,.earlier x0 x1 x2 x3 x4 => op_earlier x0 x1 x2 x3 x4
  | _,.tall x0 x1 x2 => op_tall x0 x1 x2
  | _,.observe x0 x1 x2 x3 => op_observe x0 x1 x2 x3
  | _,.seek x0 x1 x2 x3 => op_seek x0 x1 x2 x3
  | _,.ask x0 x1 x2 x3 x4 x5 => op_ask x0 x1 x2 x3 x4 x5
  | _,.probe x0 x1 x2 x3 x4 => op_probe x0 x1 x2 x3 x4
  | _,.both x0 x1 x2 x3 x4 x5 => op_both x0 x1 x2 x3 x4 x5
  | _,.joinTest x0 x1 x2 x3 x4 => op_joinTest x0 x1 x2 x3 x4
  | _,.changeTest x0 x1 x2 x3 x4 x5 x6 => op_changeTest x0 x1 x2 x3 x4 x5 x6
  | _,.emit x0 x1 x2 x3 x4 x5 => op_emit x0 x1 x2 x3 x4 x5
  | _,.send x0 x1 x2 x3 x4 => op_send x0 x1 x2 x3 x4
  | _,.plan x0 x1 x2 => op_plan x0 x1 x2
  | _,.compile x0 x1 x2 x3 => op_compile x0 x1 x2 x3
  | _,.repair x0 x1 x2 x3 x4 x5 => op_repair x0 x1 x2 x3 x4 x5
  | _,.copy x0 x1 x2 x3 => op_copy x0 x1 x2 x3
  | _,.append x0 x1 => op_append x0 x1
  | _,.enumerate x0 x1 x2 => op_enumerate x0 x1 x2
  | _,.partition x0 x1 => op_partition x0 x1
  | _,.construct x0 x1 x2 x3 x4 x5 => op_construct x0 x1 x2 x3 x4 x5
  | _,.rejoin x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 => op_rejoin x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
  | _,.revise x0 x1 x2 x3 x4 x5 x6 => op_revise x0 x1 x2 x3 x4 x5 x6
  | _,.move x0 x1 x2 x3 x4 x5 x6 => op_move x0 x1 x2 x3 x4 x5 x6
  | _,.sweep x0 x1 x2 x3 x4 => op_sweep x0 x1 x2 x3 x4
  | _,.owns x0 x1 x2 x3 => op_owns x0 x1 x2 x3
  | _,.collect x0 x1 x2 => op_collect x0 x1 x2
  | _,.reframe x0 x1 x2 x3 x4 x5 => op_reframe x0 x1 x2 x3 x4 x5
  | _,.evacuate x0 x1 x2 x3 x4 => op_evacuate x0 x1 x2 x3 x4
  | _,.pop x0 x1 x2 x3 x4 x5 => op_pop x0 x1 x2 x3 x4 x5
  | _,.push x0 x1 x2 x3 x4 x5 => op_push x0 x1 x2 x3 x4 x5
  | _,.carry x0 x1 x2 x3 x4 x5 x6 => op_carry x0 x1 x2 x3 x4 x5 x6
  | _,.lookup x0 x1 x2 => op_lookup x0 x1 x2
  | _,.assign x0 x1 x2 x3 => op_assign x0 x1 x2 x3
  | _,.tabulate x0 x1 => op_tabulate x0 x1
  | _,.bisect x0 x1 => op_bisect x0 x1
  | _,.weave x0 x1 => op_weave x0 x1
  | _,.sort x0 x1 => op_sort x0 x1
  | _,.map x0 => op_map x0
  | _,.split x0 x1 => op_split x0 x1
  | _,.select x0 x1 => op_select x0 x1
  | _,.flatten x0 => op_flatten x0
  | _,.concat x0 x1 => op_concat x0 x1
  | _,.inject x0 x1 => op_inject x0 x1
  | _,.replace x0 x1 => op_replace x0 x1
  | _,.insert x0 x1 => op_insert x0 x1
  | _,.retire x0 x1 => op_retire x0 x1
  | _,.setup x0 x1 => op_setup x0 x1
  | _,.route x0 x1 x2 x3 => op_route x0 x1 x2 x3
  | _,.stage x0 x1 x2 x3 => op_stage x0 x1 x2 x3
  | _,.build x0 x1 => op_build x0 x1
  | _,.reset x0 x1 x2 => op_reset x0 x1 x2
  | _,.refresh x0 x1 => op_refresh x0 x1
  | _,.width x0 x1 => op_width x0 x1
  | _,.read x0 x1 => op_read x0 x1
  | _,.init x0 x1 => op_init x0 x1
  | _,.edit x0 x1 x2 => op_edit x0 x1 x2
  | _,.query x0 => op_query x0

def resume : {a b : Port} → Frame τ a b → Payload τ a → Instr τ b
  | _,_,.boundary x0,out => k_boundary x0 out
  | _,_,.balanceL x0 x1,out => k_balanceL x0 x1 out
  | _,_,.balanceR x0 x1,out => k_balanceR x0 x1 out
  | _,_,.increase x0,out => k_increase x0 out
  | _,_,.clipJoin x0 x1 x2,out => k_clipJoin x0 x1 x2 out
  | _,_,.seam x0 x1 x2 x3,out => k_seam x0 x1 x2 x3 out
  | _,_,.cross x0 x1 x2 x3,out => k_cross x0 x1 x2 x3 out
  | _,_,.trimmed x0 x1 x2,out => k_trimmed x0 x1 x2 out
  | _,_,.fill x0 x1 x2 x3,out => k_fill x0 x1 x2 x3 out
  | _,_,.dyed x0 x1 x2 x3,out => k_dyed x0 x1 x2 x3 out
  | _,_,.coat x0 x1 x2,out => k_coat x0 x1 x2 out
  | _,_,.coated x0 x1 x2,out => k_coated x0 x1 x2 out
  | _,_,.sampleMask x0 x1 x2 x3,out => k_sampleMask x0 x1 x2 x3 out
  | _,_,.selected x0 x1 x2 x3 x4 x5,out => k_selected x0 x1 x2 x3 x4 x5 out
  | _,_,.fuseFull x0 x1 x2,out => k_fuseFull x0 x1 x2 out
  | _,_,.fuseMask x0 x1,out => k_fuseMask x0 x1 out
  | _,_,.sliceFull x0 x1 x2 x3,out => k_sliceFull x0 x1 x2 x3 out
  | _,_,.sliceMask x0 x1 x2 x3 x4,out => k_sliceMask x0 x1 x2 x3 x4 out
  | _,_,.sliceBase x0 x1 x2,out => k_sliceBase x0 x1 x2 out
  | _,_,.halfL x0 x1 x2 x3,out => k_halfL x0 x1 x2 x3 out
  | _,_,.halfR x0 x1 x2 x3 x4,out => k_halfR x0 x1 x2 x3 x4 out
  | _,_,.assembledL x0 x1 x2 x3,out => k_assembledL x0 x1 x2 x3 out
  | _,_,.assembledR x0 x1 x2,out => k_assembledR x0 x1 x2 out
  | _,_,.united x0,out => k_united x0 out
  | _,_,.suffix x0 x1 x2 x3,out => k_suffix x0 x1 x2 x3 out
  | _,_,.pick x0,out => k_pick x0 out
  | _,_,.firstHit x0 x1 x2,out => k_firstHit x0 x1 x2 out
  | _,_,.isSome,out => k_isSome out
  | _,_,.atPoint x0 x1 x2,out => k_atPoint x0 x1 x2 out
  | _,_,.atJob x0,out => k_atJob x0 out
  | _,_,.threshold x0 x1 x2 x3,out => k_threshold x0 x1 x2 x3 out
  | _,_,.later x0,out => k_later x0 out
  | _,_,.filter x0,out => k_filter x0 out
  | _,_,.last,out => k_last out
  | _,_,.probeFirst x0 x1 x2 x3 x4,out => k_probeFirst x0 x1 x2 x3 x4 out
  | _,_,.probeSecond x0 x1 x2 x3 x4 x5,out => k_probeSecond x0 x1 x2 x3 x4 x5 out
  | _,_,.probeHit x0 x1 x2 x3,out => k_probeHit x0 x1 x2 x3 out
  | _,_,.probeValue,out => k_probeValue out
  | _,_,.probeL x0 x1 x2 x3,out => k_probeL x0 x1 x2 x3 out
  | _,_,.probeR x0 x1 x2 x3 x4,out => k_probeR x0 x1 x2 x3 x4 out
  | _,_,.both x0 x1 x2,out => k_both x0 x1 x2 out
  | _,_,.joinL x0 x1 x2 x3 x4,out => k_joinL x0 x1 x2 x3 x4 out
  | _,_,.joinR x0 x1 x2 x3 x4 x5,out => k_joinR x0 x1 x2 x3 x4 x5 out
  | _,_,.joinX x0 x1 x2 x3 x4 x5 x6,out => k_joinX x0 x1 x2 x3 x4 x5 x6 out
  | _,_,.joinY x0 x1 x2 x3 x4 x5 x6 x7,out => k_joinY x0 x1 x2 x3 x4 x5 x6 x7 out
  | _,_,.joinHit x0 x1 x2 x3 x4 x5,out => k_joinHit x0 x1 x2 x3 x4 x5 out
  | _,_,.splitOn,out => k_splitOn out
  | _,_,.changeL x0 x1 x2 x3 x4 x5 x6,out => k_changeL x0 x1 x2 x3 x4 x5 x6 out
  | _,_,.changeR x0 x1 x2 x3 x4 x5 x6 x7,out => k_changeR x0 x1 x2 x3 x4 x5 x6 x7 out
  | _,_,.choice x0 x1 x2 x3 x4 x5,out => k_choice x0 x1 x2 x3 x4 x5 out
  | _,_,.emitR x0 x1 x2 x3 x4,out => k_emitR x0 x1 x2 x3 x4 out
  | _,_,.emitL x0,out => k_emitL x0 out
  | _,_,.sendR x0 x1 x2 x3,out => k_sendR x0 x1 x2 x3 out
  | _,_,.sendL x0 x1,out => k_sendL x0 x1 out
  | _,_,.planL x0 x1,out => k_planL x0 x1 out
  | _,_,.planR x0 x1 x2,out => k_planR x0 x1 x2 out
  | _,_,.planned x0 x1 x2 x3,out => k_planned x0 x1 x2 x3 out
  | _,_,.compiled x0 x1 x2,out => k_compiled x0 x1 x2 out
  | _,_,.compile x0 x1 x2,out => k_compile x0 x1 x2 out
  | _,_,.cons x0,out => k_cons x0 out
  | _,_,.listedL x0 x1 x2,out => k_listedL x0 x1 x2 out
  | _,_,.listedR x0,out => k_listedR x0 out
  | _,_,.partition x0 x1,out => k_partition x0 x1 out
  | _,_,.divide x0 x1 x2 x3 x4 x5 x6,out => k_divide x0 x1 x2 x3 x4 x5 x6 out
  | _,_,.madeL x0 x1 x2 x3 x4 x5 x6,out => k_madeL x0 x1 x2 x3 x4 x5 x6 out
  | _,_,.madeR x0 x1 x2 x3 x4 x5,out => k_madeR x0 x1 x2 x3 x4 x5 out
  | _,_,.height x0 x1 x2 x3 x4 x5 x6 x7,out => k_height x0 x1 x2 x3 x4 x5 x6 x7 out
  | _,_,.makeNode x0 x1 x2 x3,out => k_makeNode x0 x1 x2 x3 out
  | _,_,.newHeight x0 x1 x2 x3 x4 x5 x6 x7 x8 x9,out => k_newHeight x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 out
  | _,_,.repaired x0 x1 x2 x3 x4,out => k_repaired x0 x1 x2 x3 x4 out
  | _,_,.editL x0 x1 x2 x3 x4 x5 x6,out => k_editL x0 x1 x2 x3 x4 x5 x6 out
  | _,_,.editPoint x0 x1 x2 x3 x4 x5 x6 x7 x8,out => k_editPoint x0 x1 x2 x3 x4 x5 x6 x7 x8 out
  | _,_,.editR x0 x1 x2 x3 x4 x5,out => k_editR x0 x1 x2 x3 x4 x5 out
  | _,_,.rebuild x0 x1 x2 x3 x4,out => k_rebuild x0 x1 x2 x3 x4 out
  | _,_,.moveL x0 x1 x2,out => k_moveL x0 x1 x2 out
  | _,_,.moveR x0 x1 x2,out => k_moveR x0 x1 x2 out
  | _,_,.sweepL x0 x1 x2 x3 x4 x5 x6,out => k_sweepL x0 x1 x2 x3 x4 x5 x6 out
  | _,_,.sweepR x0 x1 x2 x3 x4 x5,out => k_sweepR x0 x1 x2 x3 x4 x5 out
  | _,_,.collected x0 x1 x2,out => k_collected x0 x1 x2 out
  | _,_,.reframed x0 x1 x2 x3 x4,out => k_reframed x0 x1 x2 x3 x4 out
  | _,_,.saved x0 x1 x2,out => k_saved x0 x1 x2 out
  | _,_,.evacuated x0 x1 x2 x3,out => k_evacuated x0 x1 x2 x3 out
  | _,_,.found x0 x1 x2 x3 x4 x5 x6 x7,out => k_found x0 x1 x2 x3 x4 x5 x6 x7 out
  | _,_,.popped x0 x1 x2 x3 x4,out => k_popped x0 x1 x2 x3 x4 out
  | _,_,.updated x0 x1 x2,out => k_updated x0 x1 x2 out
  | _,_,.carryJobs x0 x1 x2 x3 x4 x5 x6,out => k_carryJobs x0 x1 x2 x3 x4 x5 x6 out
  | _,_,.carryNext x0 x1 x2 x3 x4 x5,out => k_carryNext x0 x1 x2 x3 x4 x5 out
  | _,_,.assignL x0,out => k_assignL x0 out
  | _,_,.assignR x0,out => k_assignR x0 out
  | _,_,.tabulate x0 x1,out => k_tabulate x0 x1 out
  | _,_,.bisect x0,out => k_bisect x0 out
  | _,_,.cut x0,out => k_cut x0 out
  | _,_,.sortL x0 x1,out => k_sortL x0 x1 out
  | _,_,.sortR x0,out => k_sortR x0 out
  | _,_,.map x0,out => k_map x0 out
  | _,_,.split x0,out => k_split x0 out
  | _,_,.select x0,out => k_select x0 out
  | _,_,.selectL x0 x1 x2,out => k_selectL x0 x1 x2 out
  | _,_,.selectR x0 x1,out => k_selectR x0 x1 out
  | _,_,.flatL x0 x1,out => k_flatL x0 x1 out
  | _,_,.flatR x0 x1,out => k_flatR x0 x1 out
  | _,_,.inject x0,out => k_inject x0 out
  | _,_,.replaced,out => k_replaced out
  | _,_,.inserted,out => k_inserted out
  | _,_,.insertL x0 x1,out => k_insertL x0 x1 out
  | _,_,.insertR x0 x1,out => k_insertR x0 x1 out
  | _,_,.retire x0,out => k_retire x0 out
  | _,_,.sorted x0 x1,out => k_sorted x0 x1 out
  | _,_,.keys x0 x1,out => k_keys x0 x1 out
  | _,_,.spatial x0 x1,out => k_spatial x0 x1 out
  | _,_,.dictionary x0,out => k_dictionary x0 out
  | _,_,.insertedAt x0 x1 x2 x3,out => k_insertedAt x0 x1 x2 x3 out
  | _,_,.retired x0 x1 x2 x3 x4,out => k_retired x0 x1 x2 x3 x4 out
  | _,_,.assigned x0 x1,out => k_assigned x0 x1 out
  | _,_,.routed x0 x1 x2 x3,out => k_routed x0 x1 x2 x3 out
  | _,_,.located x0 x1 x2,out => k_located x0 x1 x2 out
  | _,_,.removed x0 x1 x2 x3 x4,out => k_removed x0 x1 x2 x3 x4 out
  | _,_,.ready x0 x1 x2 x3 x4,out => k_ready x0 x1 x2 x3 x4 out
  | _,_,.final x0 x1 x2,out => k_final x0 x1 x2 out
  | _,_,.setup x0 x1,out => k_setup x0 x1 out
  | _,_,.opened x0 x1 x2,out => k_opened x0 x1 x2 out
  | _,_,.reset x0,out => k_reset x0 out
  | _,_,.refresh x0 x1,out => k_refresh x0 x1 out
  | _,_,.width,out => k_width out
  | _,_,.report,out => k_report out
  | _,_,.started x0 x1,out => k_started x0 x1 out
  | _,_,.staged x0 x1 x2,out => k_staged x0 x1 x2 out
  | _,_,.start,out => k_start out
  | _,_,.settle x0 x1 x2 x3,out => k_settle x0 x1 x2 x3 out
  | _,_,.install x0 x1 x2 x3,out => k_install x0 x1 x2 x3 out
  | _,_,.finish x0 x1 x2 x3 x4 x5 x6 x7,out => k_finish x0 x1 x2 x3 x4 x5 x6 x7 out

attribute [local simp] dispatch resume
/-- The rule-by-rule dispatcher agrees with the consolidated table. -/
theorem fromTable (τ : Domain) : program τ = ⟨dispatch,resume⟩ := rfl

end Engine
end Interval.Live
