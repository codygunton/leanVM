module

public import ProverAsm.Bus.X64.Products.BL.Disp
public import ProverAsm.Bus.X64.Products.BL.Walks.Disp0
public import ProverAsm.Bus.X64.Products.BL.Walks.Disp1
public import ProverAsm.Bus.X64.Products.BL.Walks.Disp2

/-!
# `gkr::prove_products_with`: `BL`'s inline `next_level` dispatch (directive 704 to 723)

- `ok704`: `c704`'s walk check per tree; `tasksS_toNat`: the chunks' count the code passes;
- `NextInv.keep`: the job's invariant across writes that miss the job's bytes (`NextJ`);
- `claim704`: at the inline call of the trampoline (`tramp5`), the claim of every task by the
  dispatcher's worker `w < T` meets `ClaimPre`, the job's invariant `NextInv` among it.
-/

namespace ProverAsm.Bus.X64.Products.BL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

theorem ok704 : ∀ t < 3, ((run code jumpTargets stops (c704 t).i (c704 t).S).getD []).all (fun l =>
    (l.stop != .call tramp5 723 || (callOk2 [] [] [] (c704 t) (c723 t) 25 l.S [(9, 0, 8), (24, 0, 1)] [] [] &&
      l.S.reg .rsp == some (.ptr 8 (-8)) && l.S.reg .rdi == some (.ptr 8 992) &&
      l.S.reg .rsi == some (.lit 0) && l.S.reg .rdx == some tasksS)) &&
    (l.stop != .at 748 || (edgeOk2 (σOf [] (c704 t) (c748 t) l.S) (c704 t) (c748 t)
      (pOf (σOf [] (c704 t) (c748 t) l.S) [] (c704 t) (c748 t)) l.S (limOf l.S) &&
      (σOf [] (c704 t) (c748 t) l.S).map (·.1) == [69]))) &&
    ((run code jumpTargets stops (c704 t).i (c704 t).S).getD []).any (·.stop == .call tramp5 723) = true
  | 0, _ => ok704_0
  | 1, _ => ok704_1
  | 2, _ => ok704_2
  | _ + 3, h => absurd h (by omega)

/-- **The chunks' count the code passes** (RDX at the call): `⌈⌊|cur| / 4⌋ / 512⌉`. -/
theorem tasksS_toNat [Kraken.Labels] (env : Env) (h : (env.vars 62).toNat < 2 ^ 63) :
    (tasksS.eval env).toNat = ((env.vars 62).toNat / 4 + 511) / 512 := by
  have h2 : shiftCount .W64 (BitVec.ofNat 64 2) = 2 := by decide
  have h9 : shiftCount .W64 (BitVec.ofNat 64 9) = 9 := by decide
  simp only [tasksS, Sym.eval, BinOp.apply, low_W64, ext_W64, h2, h9]
  rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add,
    BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := 511) (by decide), Nat.mod_eq_of_lt (by omega)]

/-- **The job's invariant across writes** that miss the job's bytes (`NextJ`: the view's words, the
destination, the constants, the inputs). -/
theorem NextInv.keep [Kraken.Labels] {y : ChunksView} {cp : BitVec 64} {cur : List E}
    {inputs : BitVec 64 → Prop} {d d' : DataMem} (h : NextInv y cp cur inputs d) (hk : Kept d d')
    {W : BitVec 64 → Prop} (hs : SameOutside d d' W) (hW : ∀ p, W p → ¬NextJ y inputs p) :
    NextInv y cp cur inputs d' := by
  obtain ⟨⟨hw, hm, hnw, hpos⟩, hro, hr, hap⟩ := h
  have hsame : ∀ p, NextJ y inputs p → d'.get? p = d.get? p := fun p hp => hs p fun h => hW p h hp
  refine ⟨⟨fun w hw' => ?_, fun i hi => hk _ (hm i hi), hnw, hpos⟩, fun t ht => ?_,
    fun d'' hd'' => hr d'' fun p hp => (hd'' p hp).trans (hsame p (.inr (.inr hp))), hap⟩
  · obtain ⟨h1, h2, h3⟩ := hw w hw'
    exact ⟨WordAt.of_agree h1 fun i hi => hsame _ (.inl (.inr ⟨w, hw', inRange_add_self hi⟩)), h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := hro t ht
    exact ⟨fun i hi => (hsame _ (.inr (.inl ⟨_, List.mem_map_of_mem ht,
      inRange_add_self (by simpa using hi)⟩))).trans (h1 i hi), h2, h3⟩

/-- **A dispatch as a runtime call** (`RtPost`): the runtime from `σ` to `σ'` with the workers'
scratches from `lines` to `lines'` (`RtStep`), the callee-saved registers kept, memory changed only
on the stack of `Sr` bytes, in memory the runtime may change (`RtMem`) and in `W`. The bytes it gives
the runtime are the scratches' old lines and `W`. -/
theorem RtStep.rtPost [Kraken.Labels] {rt : Runtime} {T : Nat} {tbs : Nat → BitVec 64} {off Sr : Nat}
    {σ σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (hs : RtStep rt T tbs off σ lines σ' lines' m m') (hsv : Saved m m') {W : BitVec 64 → Prop}
    (hso : SameOutside m.dmem m'.dmem (fun p => scratch m Sr p ∨ RtMem σ T lines m.dmem p ∨ W p)) :
    RtPost rt Sr σ σ' (fun p => (∃ i < T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p) ∨ W p)
      m m' :=
  ⟨hsv, hs.1.1, hs.1.2.1, fun p hp => hso p fun h => hp (by
      rcases h with h | (h | h | h) | h
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr (.inr h))
      · exact .inr (.inr (.inl (.inl h)))
      · exact .inr (.inr (.inl (.inr h)))),
    fun p hp => (hs.2.2.2.2.1 p hp).imp_right (Or.imp_right .inl), hs.1.2.2⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- A callee's stack and return address, entered from the local area's base `l`, are below `l`. -/
theorem callee_below (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {d : MachineData} (hd : rspOf d = l - 8#64)
    {x : BitVec 64} (hx : scratchRet d Sr x) : x.toNat < l.toNat := by
  have hs := pre_stack hpre
  have := hs.1
  have := hs.2.1
  obtain ⟨-, hl1, hl2⟩ := hl
  have h8 : (l - 8#64).toNat = l.toNat - 8 := toNat_sub_ofNat (by omega)
  unfold scratchRet at hx
  rw [hd, inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)] at hx
  omega

/-- `IN_TASK`'s byte is off the stack (`Regions`). -/
theorem task_not_stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) :
    ¬scratchRet m0 S (sc.tbs 0 + dtpoff) := by
  have hreg := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 (sc.tbs 0 + dtpoff, 1)
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))))
  obtain ⟨⟨hnw, hst⟩, -, -⟩ := hreg
  have hs := pre_stack hpre
  have := hs.1
  have := hs.2.1
  exact ProverAsm.Commit.X64.not_inRange_of_apart' hst hnw (by unfold NoWrap; rw [rsp_sub_toNat hs le_rfl]; omega)
    (by unfold InRange; simp)

omit [Host] in
/-- A byte of the heap of a call (memory it may change at the entry, a block it may free) is the
heap's as the entry has it (`R.Heapy`). -/
theorem heap_heapy {x : BitVec 64} (h : RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x) :
    R.Heapy σ0 m0 T sc a x := by
  rcases h with (h | h | h) | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr (line_blocks h)))
  · exact .inr (.inr (.inl (freed_regions h)))

/-- **At `c704`'s inline call** (`tramp5`, back at `c723`), from the local area's base with `Sr`
bytes of stack: the dispatch's view of the current level `cur` (`disp_view`), the dispatcher's
worker `w < T` (`hw0`, `PoolReady`'s `WORKER_ID` word below `T`), and the claim of every task by `w`
meeting the trampoline's precondition (`ClaimPre`), the job's invariant across the leaf's writes (the
return slot, `IN_TASK`'s byte). -/
theorem claim704 (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) (t : Fin 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c704 t.val)
      (fun g d => Base m0 g d ∧ PB rt S σ0 m0 T pool wp cell dtpoff sc a t.val (XD σ0 m0 T sc.lines a t) g d) g st)
    {l : Leaf} (hl : l ∈ (run code jumpTargets stops (c704 t.val).i (c704 t.val).S).getD [])
    (hstop : l.stop = .call tramp5 723) {st1 : MachineState}
    (hm : Match ((c704 t.val).envAt k g st.data) l.S st1.data)
    (hend : (g 60).toNat + 24 * ((g 62).toNat / 4) < 2 ^ 64)
    (hw0 : ∃ w0, WordAt st1.data.dmem cell 8 w0 ∧ w0 < T) (vt : BitVec 64) :
    ∃ cur : List E, ∃ w < T, cur.length = (g 62).toNat ∧
      StoresLevel cur ((LeanVM.Prover.treeLayers a.D (a.P t)).getD (g 58).toNat #[]) ∧
      NextOk (dispView (g 24) (g 60) (cur.length / 4) (g 61) cur.length) (off (g 24) 2944) (off (g 24) 1728)
        (g 61) cur (InRange (g 61) (24 * cur.length)) ∧
      (∀ p, InRange (g 61) (24 * cur.length) p ∨ InRange (g 60) (24 * (cur.length / 4)) p →
        RtMem σ0 T sc.lines m0.dmem p ∨ InRegions (freedB a) p) ∧
      ClaimPre Sr (nextJob (dispView (g 24) (g 60) (cur.length / 4) (g 61) cur.length) vt) cell
        (NextInv (dispView (g 24) (g 60) (cur.length / 4) (g 61) cur.length) (g 61) cur
          (InRange (g 61) (24 * cur.length)))
        (NextJ (dispView (g 24) (g 60) (cur.length / 4) (g 61) cur.length) (InRange (g 61) (24 * cur.length)))
        (fun _ _ => True) ⟨0, (dispView (g 24) (g 60) (cur.length / 4) (g 61) cur.length).tasks, w⟩ st1.data := by
  have hb := hA.p.1
  have hpb := hA.p.2
  have hAs : Std (c704 t.val) := cB_std
  let env := (c704 t.val).envAt k g st.data
  have h704 := ok704 t.val t.isLt
  rw [Bool.and_eq_true] at h704
  have hok' := List.all_eq_true.mp h704.1 l hl
  rw [hstop] at hok'
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hok'
  obtain ⟨⟨⟨⟨⟨hok, hrsp⟩, hrdi⟩, hrsi⟩, hrdx⟩, -⟩ := hok'
  have hr : rspOf st1.data = g 24 - 8#64 := E.rsp_call hAs hm hrsp
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hso1 := hm.sameOutside_within hA.wf (E.writes_of_call hok)
  have hbig : 8192 ≤ (g 62).toNat := by
    obtain ⟨σ, -, hxd⟩ := hpb.rt
    exact hxd.big
  obtain ⟨cur, hlen, hst, hnok, hinv, hheap⟩ := disp_view hpre hS hAs hA (fun σ h => h.xn)
    (fun w hw => List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hw))))))
    (by omega) hend (task_not_rodata hpre rfl (R.cut3_task g) hpb.task)
  obtain ⟨w, hw, hwT⟩ := hw0
  have hl := hb.loc
  have := (rspOf m0).isLt
  have := hl.2.1
  have := hl.2.2
  have := (pre_stack hpre).1
  have h8 : (c704 t.val).rs[8]? = some (24, 3072) := by
    obtain ⟨t', ht⟩ := hAs.rs
    rw [ht]
    rfl
  have eb : env.base 8 = g 24 := Env.base_eq (R.regions_some h8)
  have hsmall := hnok.small
  /- the job's bytes: the level's and the destination's (the heap), the view's words (the local
    area), the constants -/
  have hJ : ∀ p, NextJ (dispView (g 24) (g 60) (cur.length / 4) (g 61) cur.length)
      (InRange (g 61) (24 * cur.length)) p →
      (RtMem σ0 T sc.lines m0.dmem p ∨ InRegions (freedB a) p) ∨
        ((g 24).toNat + 992 ≤ p.toNat ∧ p.toNat < (g 24).toNat + 2952) ∨ RodataBytes p := by
    rintro p ((hd | ⟨wd, hwd, hin⟩) | hro | hin)
    · exact .inl (hheap p (.inr hd))
    · refine .inr (.inl ?_)
      simp only [ChunksView.words, dispView, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hwd
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hin
      rcases hwd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
        simp only [off_off] <;> (rw [loc_off hl (by omega)]; omega)
    · exact .inr (.inr hro)
    · exact .inl (hheap p (.inl hin))
  refine ⟨cur, w, hwT, hlen, hst, hnok, hheap, ?_, ?_, ?_, callee_stackOk hpre hSr hl hr hk0, ?_, ?_, hw, ?_,
    trivial, hm.df.trans hb.df⟩
  · rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show env.base 8 + BitVec.ofInt 64 992 = off (g 24) 992
    rw [eb]
    rfl
  · rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi]
    rfl
  · rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx, tasksS_toNat env (by
      show (g 62).toNat < 2 ^ 63
      omega)]
    simp only [ChunksView.tasks, dispView]
    show _ = (cur.length / 4 + 512 - 1) / 512
    rw [hlen]
    rfl
  · rw [hr, toNat_sub_ofNat (by omega)]
    have := hl.1
    omega
  · /- the callee's stack is below the local area, apart from the job's bytes -/
    intro p hp hj
    have hlt := callee_below hpre hSr hl hr hp
    rcases hJ p hj with h | h | h
    · exact rtMemT_not_stack hpre h (callee_stack hpre hSr hl hr hp).1
    · omega
    · exact (E.rodata_not hpre h).1 (callee_stack hpre hSr hl hr hp).1
  · /- the job's invariant across the leaf's writes: the return slot (the stack below the local
      area) and `IN_TASK`'s byte -/
    refine NextInv.keep hinv hk1 hso1 fun p hp hj => ?_
    obtain ⟨q, hq, b, sz, hrb, h1, h2⟩ := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · /- the return slot -/
      have e9 : env.regions[9]? = some (g 25, 8) := R.regions_some rfl
      have hsr : scratchRet m0 S p := E.stackLim_scratch hpre hS hAs hA.fixed hb (lim := [(9, 0, 8)]) (by decide)
        ⟨_, List.mem_singleton_self _, b, sz, hrb, h1, h2⟩
      change env.regions[9]? = some (b, sz) at hrb
      rw [e9] at hrb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
      have hr25 : (g 25).toNat = (g 24).toNat - 8 := by rw [hb.ret, toNat_sub_ofNat (by omega)]
      simp only at h1 h2
      rcases hJ p hj with h | h | h
      · exact rtMemT_not_stack hpre h hsr
      · omega
      · exact (E.rodata_not hpre h).1 hsr
    · /- `IN_TASK`'s byte -/
      have e24 : ((c704 t.val).regions g)[24]? = some (g taskG, 1) := R.cut3_task g
      change ((c704 t.val).regions g)[24]? = some (b, sz) at hrb
      rw [e24] at hrb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
      obtain rfl : p = g taskG := BitVec.eq_of_toNat_eq (by simp only at h1 h2; omega)
      rw [hpb.task] at hj
      rcases hJ _ hj with h | h | h
      · exact R.task_not_heapy hpre (heap_heapy h)
      · exact task_not_stack hpre ((scratchRet_iff (pre_stack hpre)).mpr (by
          have := (pre_stack hpre).1
          omega))
      · exact rodata_task hpre h

end

end

end ProverAsm.Bus.X64.Products.BL
