module

public import ProverAsm.Bus.X64.Products.RL.E.Drain

/-!
# `gkr::prove_products_with`: `RL`'s part e, the serial fold's closure (`sl → sf`)

With one chunk of tasks or none (`map_reduce`'s serial branch) the code calls `vertical::fold`'s
task itself at 7779, on the chunk in RBX (`sl`), its results at 672 (`sf`):

- `TaskPost.rtPost`: a closure's return (`TaskPost`) as a runtime call that keeps the runtime's state
  (`RtPost` from `σ` to `σ`, the closure given its outputs);
- `VSerial`: what the closure's contract (`VFoldSpec`) needs at the call that part e's facts do not
  give yet;
- `sl_sf`: from `sl` to `sf`, or a stop, by `rl_callGS`.
-/

namespace ProverAsm.Bus.X64.Products.RL.E

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Model.Gkr
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverAsm.Contract.Bus.Callees (LaneReps)
open R BIN RL

set_option Elab.async false

@[expose] public section

/-- **What `vertical::fold`'s task needs at its call on this thread** (7779, the serial fold) that
part e's facts do not give yet: its inputs (`VIn`, the environment at 1344), the chunk (1402) one of
the tasks, the inputs none of the results' bytes (672 to 960). -/
def VSerial [Kraken.Labels] (Rp : LaneReps) (T : Nat) (bk : BitVec 64 × Nat → Prop) (l : BitVec 64)
    (g : Nat → BitVec 64) (σ : RtState) (L : Nat → BitVec 64 × Nat) (d : DataMem) : Prop :=
  ∃ (inputs : Fin 3 → Vertical.Input) (r : E) (eq : SplitEq) (dst : Fin 3 → BitVec 64) (inp : BitVec 64 → Prop),
    VIn Rp T bk l 1344 g σ L (0, 0) d inputs r eq dst inp ∧
    (g 1402).toNat < (vfoldTasks (vNOut inputs)).length ∧ ∀ p, inp p → ¬InRange (off l 672) 288 p

/-- A task of `vertical::fold` folds groups of one tree, in order. -/
theorem vfoldGroups_pairwise (inputs : Fin 3 → Vertical.Input) (i : Nat) :
    (vfoldGroups inputs i).Pairwise fun j j' => j.1 = j'.1 ∧ j.2 < j'.2 := by
  unfold vfoldGroups
  dsimp only
  split
  · exact List.Pairwise.map _ (fun _ _ h => ⟨rfl, h⟩) (List.Pairwise.filter _ List.pairwise_lt_range')
  · exact List.Pairwise.nil

theorem off_toNat_lt {a : BitVec 64} {k : Nat} (h : a.toNat + k < 2 ^ 64) : (off a k).toNat = a.toNat + k :=
  toNat_add_ofNat a k h

/-- Two output groups of one tree, the first before the second, are apart. -/
theorem vfoldOut_apart {dst : Fin 3 → BitVec 64} {n : Nat} {j j' : Fin 3 × Nat}
    (hnw : NoWrap (dst j.1) (1536 * n)) (h : j.1 = j'.1 ∧ j.2 < j'.2) (hn : j'.2 < n) :
    Apart (vfoldOut dst j).1 (vfoldOut dst j).2 (vfoldOut dst j').1 (vfoldOut dst j').2 := by
  unfold vfoldOut Apart
  unfold NoWrap at hnw
  dsimp only
  rw [← h.1, off_toNat_lt (by omega), off_toNat_lt (by omega)]
  omega

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **A closure's return as a runtime call** that keeps the runtime at `σ` (`RtPost`, the caller
giving it the outputs): entered from the local area's base with the runtime at `σ` (`RtAtM`), memory
changed only in the outputs, none of the runtime's nor its GOT slots', and the callee's stack
(`TaskPost`). -/
theorem TaskPost.rtPost (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {d1 d2 : MachineData} (hd : rspOf d1 = l - 8#64)
    {σ : RtState} (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d1) {outs : List (BitVec 64 × Nat)}
    {Q : DataMem → Prop} (hpost : TaskPost Sr outs Q d1 d2) (hown : ∀ p, InRegions outs p → ¬σ.own p)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬InRegions outs (gotAddr l + BitVec.ofNat 64 i)) :
    RtPost rt Sr σ σ (InRegions outs) d1 d2 := by
  obtain ⟨-, hsv, hso, -⟩ := hpost
  have hst : ∀ p, scratch d1 Sr p → scratchRet m0 S p := fun p h =>
    (callee_stack hpre hSr hl hd (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))).1
  have hR : ∀ p, InRegions outs p ∨ scratch d1 Sr p → ¬σ.own p := fun p h ho =>
    h.elim (fun h => hown p h ho) fun h => rtMemT_not_stack hpre (hrt.2.2 p ho) (hst p h)
  obtain ⟨hg1, hg2, hg3⟩ := hrt.2.1.2
  refine ⟨hsv, rt.inv_frame σ _ _ hrt.1 fun p ho => hso p fun h => hR p h ho,
    ⟨hrt.2.1.1.1, hrt.2.1.1.2.1, fun b hb => ⟨fun i hi => hsv.2 _ ((hrt.2.1.1.2.2 b hb).1 i hi),
      (hrt.2.1.1.2.2 b hb).2⟩⟩,
    fun p hp => hso p fun h => hp (h.elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inl h)),
    fun p h => .inl h, ⟨fun l hl => ⟨WordAt.of_agree (hg1 l hl).1 fun i hi => hso _ fun h =>
      h.elim (hgot l hl i hi) fun h => (pre_rt hpre).2.2.2.2.2 l hl i hi (hst _ h), (hg1 l hl).2⟩, hg2, hg3⟩⟩

/-- **From `sl` to `sf`, or a stop** (`vertical::fold`'s task on this thread at 7779): its contract
(`VFoldSpec`) on the chunk in RBX, its environment at 1344, its results at 672, from `VSerial`
(`hsite`); the task's return a runtime call that keeps the runtime's state (`TaskPost.rtPost`), the
outputs a block part e holds or the results' bytes; part e's facts (`XE`) carried. -/
theorem sl_sf (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) {Rp : LaneReps} {enc : GroupEnc Rp}
    (hvf : VFoldSpec Rp enc Sr)
    (hsite : ∀ (g : Nat → BitVec 64) (d : MachineData) σ L, RtAtM rt σ0 m0 T sc.lines (freedB a) σ d →
      PoolReady σ T pool wp cell { sc with lines := L } d.dmem →
      XE T sc (Blk σ0 m0 T pool wp cell sc a) σ g d →
      VSerial Rp T (Blk σ0 m0 T pool wp cell sc a) (g 24) g σ L d.dmem)
    {st : MachineState} (hA : AtE k rt S σ0 T pool wp cell dtpoff sc a m0 sl st) :
    Eventually (step1 Host.exe) (fun st' => AtE k rt S σ0 T pool wp cell dtpoff sc a m0 sf st' ∨ AtStop st')
      st := by
  obtain ⟨g, hA⟩ := hA
  cases hw : run code jumpTargets stopsE sl.i sl.S with
  | none => have := weSl; rw [hw] at this; cases this
  | some lv =>
    have hok := weSl
    have hgl := glSl
    have hlb := lbSl
    have hcr := crSl
    rw [hw] at hok hgl hlb hcr
    refine rl_walkR hp hpre hS sl_plain (Bs := []) (fun _ h => absurd h List.not_mem_nil) hA hw hok (fun _ h => absurd h List.not_mem_nil)
      (X' := fun B => xeAt T sc (Blk σ0 m0 T pool wp cell sc a) B.i)
      (fun _ _ _ hB => absurd hB List.not_mem_nil) (fun h => absurd rfl h)
      (fun _ hB => absurd hB List.not_mem_nil) ?_ (fun _ _ _ hn => absurd hn List.not_mem_nil)
    rintro lf hlf lb C hC hs he st1 ⟨hm, hc, hpc⟩
    simp only [List.mem_singleton] at hC
    subst hC
    rw [hs] at hpc
    have hlb' : lb = vFoldLabel := lbOk_leaf hlb hlf hs
    subst hlb'
    obtain ⟨hkeys, hres, hp26, hkp, hexf, hlim, hrsp, hregs⟩ := callR_leaf hcr hlf hs
    have hex : ∀ j, rlKeep j = true → (exOf (callee sf.i).res (callee sf.i).resM).contains j = false :=
      fun j hj => Bool.eq_false_iff.mpr fun h => by
        have := List.any_eq_true.mpr ⟨j, List.contains_iff_mem.mp h, hj⟩
        rw [hexf] at this; cases this
    let env := sl.envAt k g st.data
    have hb := hA.p.1
    have hl := hb.loc
    have hs0 := pre_stack hpre
    have := hs0.1
    have := hs0.2.1
    have := hl.2.1
    have := hl.2.2
    have := (rspOf m0).isLt
    have hl3 : NoWrap (g 24) 3072 := by unfold NoWrap; omega
    have h8 : sl.rs[8]? = some (24, 3072) := by rw [sl_plain.rs]; rfl
    have e8 : env.regions[8]? = some (g 24, 3072) := R.regions_some h8
    have eb : env.base 8 = g 24 := Env.base_eq e8
    have hr : rspOf st1.data = g 24 - 8#64 := E.rsp_call sl_plain.std hm hrsp
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
    have hso1 : SameOutside st.data.dmem st1.data.dmem (InLim env (limOf lf.S)) :=
      hm.sameOutside_within hA.wf (E.writes_of_call he)
    have h41 : g 41 = sc.tbs 0 + dtpoff := hA.p.2.inTask.2
    /- the constants in place at the call: the leaf writes the stack and `IN_TASK`'s byte -/
    have hro0 : RodataIn st.data.dmem := E.rodataIn hpre hS sl_plain.std hA fun x hx' hr' => by
      rw [sl_plain.dirty] at hx'
      rw [sl_plain.task_eq hx', h41] at hr'
      exact rodata_task hpre hr'
    have hro : RodataIn st1.data.dmem := fun t ht => by
      obtain ⟨hby, hnw, hal⟩ := hro0 t ht
      refine ⟨ProverAsm.Transcript.X64Tier.BytesAt.keep hby hso1 fun i hi hx' => ?_, hnw, hal⟩
      have hx : RodataBytes ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) :=
        ⟨_, List.mem_map_of_mem ht, inRange_add_self hi⟩
      obtain ⟨q, hq, hxq⟩ := hx'
      rcases hlim q (List.mem_append_left _ hq) with h | rfl
      · exact (E.rodata_not hpre hx).1 (E.stackLim_scratch hpre hS sl_plain.std hA.fixed hb (lim := [q])
          (fun q' hq' => by rw [List.mem_singleton.mp hq']; exact h) ⟨q, List.mem_singleton_self _, hxq⟩)
      · rw [sl_plain.task_eq ⟨_, List.mem_singleton_self _, hxq⟩, h41] at hx
        exact rodata_task hpre hx
    refine Eventually.mono (rl_callGS hpre hS hSr sl_plain (by decide) sf_plain hA hm hrsp hpc he hp26 hkeys hres
        (fun j hj => rlKeep_lookup hkp (rlKeep_PRG hj)) (fun j hj => hex j (rlKeep_PRG hj)) hlim
        (Stp := AtStop) (X' := xeAt T sc (Blk σ0 m0 T pool wp cell sc a) sf.i) ?_)
      fun s h => h.imp_left fun h => ⟨_, h⟩
    intro σ hrt hlive hpool hc1 hx
    rw [xeAt_E (i := sl.i) (by decide) (by decide)] at hx
    obtain ⟨L, hpr, hLi⟩ := hpool
    have hla := hrt.2.1.1
    have hx1 : XE T sc (Blk σ0 m0 T pool wp cell sc a) σ g st1.data := by
      obtain ⟨cap, hcap, ho⟩ := hx
      exact ⟨cap, hcap, ho.keep hc1 fun _ h => h⟩
    obtain ⟨inputs, r, eq, dst, inp, ⟨hdst, henv, hinp⟩, hi, hinl⟩ := hsite g st1.data σ L hrt hpr hx1
    /- the trees' output groups, in blocks part e holds -/
    have hW : ∀ p, vfoldW inputs dst p → Held (Blk σ0 m0 T pool wp cell sc a) σ T L (0, 0) p := by
      rintro p ⟨t, hp⟩
      rw [(hdst t).1, (hdst t).2.1] at hp
      exact (xe_grp hx1 hpr hla t).2 p hp
    have hnwd : ∀ t, NoWrap (dst t) (1536 * Vertical.nOutOf inputs t) := fun t => by
      rw [(hdst t).1, (hdst t).2.1]
      exact (xe_grp hx1 hpr hla t).1
    /- the closure's outputs: the results at 672, the groups it folds -/
    let i := (g 1402).toNat
    let outs : List (BitVec 64 × Nat) := (off (g 24) 672, 288) :: (vfoldGroups inputs i).map (vfoldOut dst)
    have hres672 : ∀ q, InRange (off (g 24) 672) 288 q → InRange (g 24) 3072 q := fun q hq =>
      inRange_off_le hl3 (by omega) hq
    have hgrp : ∀ r ∈ (vfoldGroups inputs i).map (vfoldOut dst), r.2 = 1536 ∧ NoWrap r.1 r.2 ∧
        ∀ q, InRange r.1 r.2 q → vfoldW inputs dst q := by
      intro r hr
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
      have hlt := vfoldGroups_lt hj
      have hn := hnwd j.1
      unfold NoWrap at hn
      refine ⟨rfl, ?_, fun q hq => ⟨j.1, inRange_off_le (k := 1536 * j.2) (m := 1536) (hnwd j.1) (by omega) hq⟩⟩
      unfold vfoldOut NoWrap
      dsimp only
      rw [off_toNat_lt (by omega)]
      omega
    have hout : ∀ q, InRegions outs q → InRange (off (g 24) 672) 288 q ∨ vfoldW inputs dst q := by
      rintro q ⟨r, hr, hq⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact .inl hq
      · exact .inr ((hgrp r hr).2.2 q hq)
    have hcs : ∀ q, scratchRet st1.data Sr q → scratchRet m0 S q ∧ q.toNat < (g 24).toNat := fun q hq =>
      ⟨(callee_stack hpre hSr hl hr hq).1, BL.callee_below hpre hSr hl hr hq⟩
    have hloc : ∀ q, InRange (g 24) 3072 q → (g 24).toNat ≤ q.toNat := fun q hq => by
      rw [ProverX64V3Clmul.Runtime.inRange_iff hl3] at hq
      exact hq.1
    /- a byte of the outputs is off the callee's stack, none of the runtime's, apart from its GOT slots,
      mapped, not a constant's -/
    have hob : ∀ q, InRegions outs q → ¬scratchRet st1.data Sr q ∧ ¬σ.own q ∧ GotApart q 1 ∧
        (st1.data.dmem.get? q).isSome ∧ ¬RodataBytes q := by
      intro q hq
      rcases hout q hq with h | h
      · have hsk := loc_stack hpre hS hl (hres672 q h)
        refine ⟨fun h' => by have := (hcs q h').2; have := hloc q (hres672 q h); omega,
          fun ho => rtMemT_not_stack hpre (hrt.2.2 q ho) hsk,
          fun l' hl' j hj hx => (pre_rt hpre).2.2.2.2.2 l' hl' j hj (by rw [BL.inRange_one hx]; exact hsk),
          ?_, fun hro' => (E.rodata_not hpre hro').1 hsk⟩
        have hm' := stack_mapped hs0 (b := q) (n := 1) (by rw [scratchRet_iff hs0] at hsk; omega)
          (by rw [scratchRet_iff hs0] at hsk; omega) 0 (by omega)
        rw [BitVec.add_zero] at hm'
        exact hk0 _ hm'
      · obtain ⟨h1, -, -, h4, h5, h6⟩ := held_facts hpre hrt hpr (hW q h)
        exact ⟨fun h' => rtMemT_not_stack hpre h1 (hcs q h').1, h5, h6, h4, fun hro' => rodata_not_heap hpre hro' h1⟩
    have hoNW : ∀ r ∈ outs, NoWrap r.1 r.2 ∧ 0 < r.2 := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · refine ⟨?_, Nat.succ_pos 287⟩
        unfold NoWrap at hl3 ⊢
        rw [off_toNat_lt (by omega)]
        omega
      · obtain ⟨e, hnw, -⟩ := hgrp r hr
        exact ⟨hnw, by omega⟩
    have hrdi : reg st1.data .rdi = off (g 24) 672 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ (hregs (.rdi, .ptr 8 672) (by simp))]
      show env.base 8 + BitVec.ofInt 64 672 = _
      rw [eb]
      rfl
    have hrsi : reg st1.data .rsi = off (g 24) 1344 := by
      rw [show reg st1.data .rsi = _ from hm.regs .rsi _ (hregs (.rsi, .ptr 8 1344) (by simp))]
      show env.base 8 + BitVec.ofInt 64 1344 = _
      rw [eb]
      rfl
    have hstk : ∀ i < Sr + 8, scratchRet st1.data Sr (stackOf st1.data Sr + BitVec.ofNat 64 i) := fun i hi =>
      inRange_add_self hi
    refine ⟨VFoldPre Rp Sr inputs r eq dst i inp, _, hvf inputs r eq dst i inp, ?_, ?_⟩
    · unfold VFoldPre TaskPre
      rw [hrdi, hrsi]
      refine ⟨⟨hm.df.trans hb.df, callee_stackOk hpre hSr hl hr hk0, ?_, ⟨fun t ht => ?_, ?_⟩, ?_, henv,
        fun r hr => ⟨?_, (hoNW r hr).1, ?_⟩, ?_, fun p hp => ⟨?_, ?_⟩⟩, ?_, hi, fun t => (hdst t).2.2⟩
      · rw [hr, toNat_sub_ofNat (by omega)]
        have := hl.1
        omega
      · /- the constants in place, apart from the callee's stack -/
        obtain ⟨hby, hnw, hal⟩ := hro t ht
        have hpos : 0 < t.2.length := by
          have : ∀ t ∈ productsRodata, 0 < t.2.length := by decide
          exact this t ht
        refine ⟨hby, ⟨fun j hj => by rw [hby j hj]; rfl, hnw, LayoutTables.apart_of_sep (Q := RodataBytes)
          hpos (by omega) (fun j hj => ⟨_, List.mem_map_of_mem ht, inRange_add_self hj⟩)
          fun j hj hro' => (E.rodata_not hpre hro').1 (hcs _ (hstk j hj)).1⟩, hal⟩
      · intro q hq hq'
        exact (hob q hq').2.2.2.2 hq
      · exact (RtPre.gotAt (callee_rtPreM hpre hSr hl hr hk0 hrt) (syms := ["memcpy", "memset"]) (by decide)
          (areas := outs) fun x hx => ⟨(hoNW x hx).1, (hoNW x hx).2, fun l' hl' j hj hin =>
            (hob _ ⟨x, hx, hin⟩).2.2.1 l' hl' j hj (by unfold InRange; simp)⟩).1
      · intro j hj
        exact (hob _ ⟨r, hr, inRange_add_self hj⟩).2.2.2.1
      · exact LayoutTables.apart_of_sep (Q := fun q => ¬scratchRet st1.data Sr q) (hoNW r hr).2 (by omega)
          (fun j hj => (hob _ ⟨r, hr, inRange_add_self hj⟩).1) fun j hj h => h (hstk j hj)
      · refine List.pairwise_cons.mpr ⟨fun r hr => ?_, ?_⟩
        · obtain ⟨e, -, hw'⟩ := hgrp r hr
          exact LayoutTables.apart_of_sep (Q := fun q => InRange (g 24) 3072 q) (Nat.succ_pos 287) (by omega)
            (fun j hj => hres672 _ (inRange_add_self hj)) fun j hj hin =>
              rtMemT_not_stack hpre (held_facts hpre hrt hpr (hW _ (hw' _ (inRange_add_self hj)))).1
                (loc_stack hpre hS hl hin)
        · refine List.Pairwise.map _ (fun j j' h => ?_) (List.Pairwise.imp_of_mem
            (S := fun j j' : Fin 3 × Nat => (j.1 = j'.1 ∧ j.2 < j'.2) ∧ j'.2 < Vertical.nOutOf inputs j'.1)
            (fun _ hj' h => ⟨h, vfoldGroups_lt hj'⟩) (vfoldGroups_pairwise inputs i))
          exact vfoldOut_apart (n := Vertical.nOutOf inputs j'.1) (by rw [h.1.1]; exact hnwd j'.1) h.1 h.2
      · /- an input is off the callee's stack -/
        intro hsr
        have hc' := hcs p hsr
        obtain ⟨-, -, hloc' | hro' | hh⟩ := hinp p hp
        · have := hloc p hloc'
          omega
        · exact (E.rodata_not hpre hro').1 hc'.1
        · exact rtMemT_not_stack hpre (held_facts hpre hrt hpr hh).1 hc'.1
      · intro ho
        rcases hout p ho with h | h
        · exact hinl p hp h
        · exact (hinp p hp).2.1 h
      · rw [show reg st1.data .rdx = _ from hm.regs .rdx _ (hregs (.rdx, BIN.v 1402) (by simp))]
        rfl
    · /- after the call -/
      intro st2 hq
      refine ⟨σ, _, fun _ => True, TaskPost.rtPost hpre hSr hl hr hrt hq
          (fun q hq' => (hob q (by rw [hrdi] at hq'; exact hq')).2.1)
          (fun l' hl' j hj hin => (hob _ (by rw [hrdi] at hin; exact hin)).2.2.1 l' hl' j hj (by unfold InRange; simp)),
        fun x hx' => ?_, fun x _ ho => hrt.2.2 x ho, fun b hb _ => hb, fun _ _ _ _ => trivial,
        fun _ _ _ _ _ => trivial, hq.1, fun hc => ?_⟩
      · rw [hrdi] at hx'
        rcases hout x hx' with h | h
        · refine .inl ⟨(8, 672, 960), List.mem_singleton_self _, g 24, 3072, e8, ?_⟩
          rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold NoWrap at hl3; rw [off_toNat_lt (by omega)]; omega),
            off_toNat_lt (by unfold NoWrap at hl3; omega)] at h
          dsimp only
          omega
        · obtain ⟨h1, h2, -⟩ := held_facts hpre hrt hpr (hW x h)
          exact .inr ⟨h1, h2⟩
      · rw [xeAt_E (i := sf.i) (by decide) (by decide)]
        exact xe_carry (fun j hj => gC_keep (rlKeep_lookup hkp hj) (hex j hj))
          (fun j hj => have h := glOk_call hgl hlf (List.mem_singleton_self _) hs (eKeep_gl hj); gC_keep h.1 h.2)
          hc (fun _ h => h) hx

end

end

end ProverAsm.Bus.X64.Products.RL.E
