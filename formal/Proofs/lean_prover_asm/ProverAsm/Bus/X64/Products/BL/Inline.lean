module

public import ProverAsm.Bus.X64.Products.BL.Disp
public import ProverAsm.Bus.X64.Products.BL.Walks.Disp0
public import ProverAsm.Bus.X64.Products.BL.Walks.Disp1
public import ProverAsm.Bus.X64.Products.BL.Walks.Disp2
public import ProverAsm.Bus.X64.Products.R.Reserve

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

omit [Host] in
/-- **A byte of the dispatch's view's words** (`dispView`'s, from the local area's base `l`) is in
the local area's bytes 992 to 2952. -/
theorem view_word {l : BitVec 64} (hl : LocOk m0 l) {dst cp : BitVec 64} {len n : Nat}
    {wd : BitVec 64 × Nat} (hwd : wd ∈ (dispView l dst len cp n).words) {p : BitVec 64} (hin : InRange wd.1 8 p) :
    l.toNat + 992 ≤ p.toNat ∧ p.toNat < l.toNat + 2952 := by
  have := (rspOf m0).isLt
  have := hl.2.1
  simp only [ChunksView.words, dispView, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hwd
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hin
  rcases hwd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
    simp only [off_off] <;> (rw [loc_off hl (by omega)]; omega)

/-- **The leaf from `c704` to its call writes** the return slot (on the stack) and `IN_TASK`'s
byte. -/
theorem leaf704 (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    (t : Fin 3) {X : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c704 t.val)
      (fun g d => Base m0 g d ∧ PB rt S σ0 m0 T pool wp cell dtpoff sc a t.val X g d) g st)
    {x : BitVec 64} (hx : InLim ((c704 t.val).envAt k g st.data) [(9, 0, 8), (24, 0, 1)] x) :
    scratchRet m0 S x ∨ x = g taskG := by
  have hAs : Std (c704 t.val) := cB_std
  obtain ⟨q, hq, b, sz, hrb, h1, h2⟩ := hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact .inl (E.stackLim_scratch hpre hS hAs hA.fixed hA.p.1 (lim := [(9, 0, 8)]) (by decide)
      ⟨_, List.mem_singleton_self _, b, sz, hrb, h1, h2⟩)
  · have e24 : ((c704 t.val).regions g)[24]? = some (g taskG, 1) := R.cut3_task g
    change ((c704 t.val).regions g)[24]? = some (b, sz) at hrb
    rw [e24] at hrb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
    exact .inr (BitVec.eq_of_toNat_eq (by simp only at h1 h2; omega))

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
    · exact .inr (.inl (view_word hl hwd hin))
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
    rcases leaf704 hpre hS t hA hp with hsr | rfl
    · /- the return slot: on the stack below the local area -/
      have hlt : p.toNat < (g 24).toNat := by
        obtain ⟨q, hq, b, sz, hrb, h1, h2⟩ := hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · have e9 : env.regions[9]? = some (g 25, 8) := R.regions_some rfl
          change env.regions[9]? = some (b, sz) at hrb
          rw [e9] at hrb
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
          have hr25 : (g 25).toNat = (g 24).toNat - 8 := by rw [hb.ret, toNat_sub_ofNat (by omega)]
          simp only at h1 h2
          omega
        · have e24 : ((c704 t.val).regions g)[24]? = some (g taskG, 1) := R.cut3_task g
          change ((c704 t.val).regions g)[24]? = some (b, sz) at hrb
          rw [e24] at hrb
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
          obtain rfl : p = g taskG := BitVec.eq_of_toNat_eq (by simp only at h1 h2; omega)
          rw [hpb.task] at hsr
          exact absurd hsr (task_not_stack hpre)
      rcases hJ p hj with h | h | h
      · exact rtMemT_not_stack hpre h hsr
      · omega
      · exact (E.rodata_not hpre h).1 hsr
    · /- `IN_TASK`'s byte -/
      rw [hpb.task] at hj
      rcases hJ _ hj with h | h | h
      · exact R.task_not_heapy hpre (heap_heapy h)
      · exact task_not_stack hpre ((scratchRet_iff (pre_stack hpre)).mpr (by
          have := (pre_stack hpre).1
          omega))
      · exact rodata_task hpre h


omit [Host] in
theorem inRange_one {p x : BitVec 64} (h : InRange p 1 x) : x = p := by
  unfold InRange at h
  have e : x - p = 0 := BitVec.eq_of_toNat_eq (show (x - p).toNat = 0 by omega)
  rw [← BitVec.sub_add_cancel x p, e]
  simp

omit [Host] in
theorem inRange_mono {b x : BitVec 64} {n m : Nat} (h : InRange b n x) (hle : n ≤ m) : InRange b m x := by
  unfold InRange at *
  omega

omit [Host] in
/-- **Two different live blocks share no byte** (`LiveDisjoint`). -/
theorem apart_live {σ : RtState} {d : DataMem} (hla : LiveApart σ d) {b c : BitVec 64 × Nat} (hb : b ∈ σ.live)
    (hc : c ∈ σ.live) (hne : b ≠ c) {x : BitVec 64} (h1 : InRange b.1 b.2 x) (h2 : InRange c.1 c.2 x) : False :=
  haveI : Std.Symm fun b b' : BitVec 64 × Nat => Apart b.1 b.2 b'.1 b'.2 :=
    ⟨fun _ _ h => ProverAsm.Transcript.X64Tier.Apart.symm h⟩
  not_both (hla.2.2 b hb).2.1 (hla.2.2 c hc).2.1 (hla.2.1.forall hb hc hne) h1 h2

/-- **`IN_TASK`'s byte is off the heap** (`OffHeap`): `Regions` keeps it apart from the arguments,
the round constants and the GOT slots, `SharedApart` and `ScratchPre` from `PoolReady`'s bytes. -/
theorem task_off (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) :
    OffHeap σ0 m0 T pool wp cell sc a (sc.tbs 0 + dtpoff) := by
  have hmem : (sc.tbs 0 + dtpoff, 1) ∈ a.regions m0 ++ [(sc.tbs 0 + dtpoff, 1)] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have hrs : (sc.tbs 0 + dtpoff, 1) ∈ a.regions m0 ++ [(sc.tbs 0 + dtpoff, 1)] ++
      ProverAsm.Statement.tlsIndexRegions [tlsIndex] ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] :=
    List.mem_append_left _ (List.mem_append_left _ hmem)
  have hreg := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 _ hrs
  have hin : InRange (sc.tbs 0 + dtpoff) 1 (sc.tbs 0 + dtpoff) := by unfold InRange; simp
  have hh := R.task_not_heapy hpre
  refine ⟨fun h => hh (.inl h), fun h => hh (.inr (.inl h)), ?_, fun h => hh (.inr (.inr (.inr h))), ?_,
    fun l hl i hi e => hreg.2.2 l hl i hi (by rw [e]; exact hin)⟩
  · rintro ⟨r, hr, hxr⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact hh (.inr (.inr (.inl ⟨r, hr, hxr⟩)))
    · obtain rfl := List.mem_singleton.mp hr
      have hP := (List.pairwise_append.mp hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2).2.2 _
        (List.mem_append_left _ hmem) _ (List.mem_singleton_self _)
      obtain ⟨⟨hnwr, -⟩, -, -⟩ := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 _
        (List.mem_append_right _ (List.mem_singleton_self (TranscriptTier.rcAddr, TranscriptTier.rcSize)))
      exact not_both hreg.1.1 hnwr hP hin hxr
  · intro hf
    have sh : DispatchReads pool wp T cell m0.dmem (sc.tbs 0 + dtpoff) → False := fun hd =>
      (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2 _ hd).2.2.2
        ⟨_, List.mem_append_right _ (List.mem_append_left _ hrs), hin⟩
    rcases hf with h | h | (h | h | h) | h | ⟨i, hi, h⟩
    · exact sh (.inl (.inl h))
    · exact sh (.inl (.inr (.inl h)))
    · exact sh (.inr (.inl h))
    · exact sh (.inr (.inr (.inl h)))
    · exact sh (.inr (.inr (.inr (.inr h))))
    · exact sh (.inr (.inr (.inr (.inl h))))
    · exact hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _
        ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self ..⟩, h⟩ ⟨_, List.mem_append_left _ hrs, hin⟩

/-- **A heap byte is none of the `Leaves`'** (their 288 bytes, an argument's region apart from the
blocks the call may free). -/
theorem heap_not_leaves (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {x : BitVec 64}
    (hx : RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x) : ¬InRange (reg m0 .rsi) (3 * leavesBytes) x := by
  have hm : (reg m0 .rsi, 3 * leavesBytes) ∈ a.regions m0 := by simp [ProductsArgs.regions]
  intro h
  rcases hx with hx | ⟨r, hr, hxr⟩
  · exact R.regions_not_rtMem hpre ⟨_, hm, h⟩ hx
  · exact not_both (region_ok hpre hm).1 (region_ok hpre (freed_mem hr)).1 (leaves_freed hpre hr) h hxr

/-! ### The job's bytes off the runtime's state (`OffRt`) -/

/-- **A byte of a live block** that no worker's current lines are, memory a call may change at the
entry or a block it may free, is off the runtime's state. -/
theorem offRt_live (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {σ : RtState}
    {d : MachineData} (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d) {L : Nat → BitVec 64 × Nat}
    (hpr : PoolReady σ T pool wp cell { sc with lines := L } d.dmem) {b : BitVec 64 × Nat} (hb : b ∈ σ.live)
    (hne : ∀ i < T, 0 < (L i).2 → b ≠ lineBlock (L i)) {p : BitVec 64} (hin : InRange b.1 b.2 p)
    (hp : RtMem σ0 T sc.lines m0.dmem p ∨ InRegions (freedB a) p) : OffRt σ T sc.tbs sc.off L p := by
  have hla := hrt.2.1.1
  refine ⟨fun ho => ?_, fun l hl i hi h => hrt.2.1.2.2.1 b hb l hl i hi (by rw [inRange_one h]; exact hin),
    fun i hi hs => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hin
    exact hla.1 b hb j hj ho
  rcases hs with hc | hl
  · exact R.heap_not_pool hpre hp (.inr (.inr (.inr (.inr ⟨i, hi, hc⟩))))
  · by_cases h0 : (L i).2 = 0
    · unfold InRange lineBlock at hl
      simp only [h0, Nat.mul_zero] at hl
      exact Nat.not_lt_zero _ hl
    · exact apart_live hla hb ((hpr.2.2.2 i hi).2.1 (Nat.pos_of_ne_zero h0)) (hne i hi (Nat.pos_of_ne_zero h0))
        hin hl

/-- **A byte of the stack** is off the runtime's state, the scratches' lines memory a call may
change (`LinesIn`). -/
theorem offRt_stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {σ : RtState}
    {d : MachineData} (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d) {L : Nat → BitVec 64 × Nat}
    (hLi : LinesIn σ0 m0 T sc (freedB a) L) {p : BitVec 64} (hp : scratchRet m0 S p) :
    OffRt σ T sc.tbs sc.off L p := by
  refine ⟨fun ho => rtMemT_not_stack hpre (hrt.2.2 p ho) hp,
    fun l hl i hi h => (pre_rt hpre).2.2.2.2.2 l hl i hi (by rw [inRange_one h]; exact hp), fun i hi hs => ?_⟩
  rcases hs with hc | hl
  · exact PoolFoot.not_stack hpre hp (.inr (.inr (.inr (.inr ⟨i, hi, hc⟩))))
  · rcases hLi i hi p hl with h | h | h | h
    · exact new_not_stack hpre (.inl h) hp
    · exact new_not_stack hpre (.inr h) hp
    · exact line_not_stack hpre h hp
    · exact regions_not_stack hpre (freed_regions h) hp

/-- **A constant's byte** is off the runtime's state, the constants apart from the GOT slots
(`hgot`). -/
theorem offRt_rodata (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {σ : RtState}
    {d : MachineData} (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d) {L : Nat → BitVec 64 × Nat}
    (hLi : LinesIn σ0 m0 T sc (freedB a) L) (hgot : ∀ r ∈ tableRegions productsRodata, GotApart r.1 r.2)
    {p : BitVec 64} (hp : RodataBytes p) : OffRt σ T sc.tbs sc.off L p := by
  obtain ⟨-, hno, hsome, -, hnr, hns⟩ := E.rodata_not hpre hp
  have hnu : ¬Unm m0 p := fun h => by
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at hsome
    cases hsome
  refine ⟨fun ho => ?_, fun l hl i hi h => ?_, fun i hi hs => ?_⟩
  · rcases hrt.2.2 p ho with (h | h | h) | h
    · exact hno h
    · exact hnu h
    · exact hns (blocks_regions (line_blocks h))
    · exact hnr (freed_regions h)
  · obtain ⟨r, hr, hxr⟩ := hp
    exact hgot r hr l hl i hi (by rw [inRange_one h]; exact hxr)
  rcases hs with hc | hl
  · exact hns ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self ..⟩, hc⟩
  · rcases hLi i hi p hl with h | h | h | h
    · exact hno h
    · exact hnu h
    · exact hns (blocks_regions h)
    · exact hnr (freed_regions h)

/-- **The pool ready now across a dispatch** (`RtStep` from the lines `L` to `L'`): `PoolReady`'s
pool, statics and `WORKER_ID` kept across writes that miss its bytes, the scratches holding `L'`
(`RtStep.entry`). -/
theorem PoolNow.dispatch {σ σ' : RtState}
    {d1 d2 : MachineData} (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d1) (hk0 : Kept m0.dmem d1.dmem)
    {L L' : Nat → BitVec 64 × Nat} (hpr : PoolReady σ T pool wp cell { sc with lines := L } d1.dmem)
    (hLi : LinesIn σ0 m0 T sc (freedB a) L) (hk : Kept d1.dmem d2.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside d1.dmem d2.dmem W) (hW : ∀ q, W q → ¬PoolFoot T pool wp cell sc q)
    (hstep : RtStep rt T sc.tbs sc.off σ L σ' L' d1 d2) :
    PoolNow σ0 m0 σ' T pool wp cell sc (freedB a) d2.dmem := by
  have h2 := PoolReady.keep hpr hk hs hW (fun i hi h0 => (hpr.2.2.2 i hi).2.1 h0) fun _ _ _ _ h => h
  obtain ⟨-, hts, hli⟩ := RtStep.entry hrt hLi hk0 hstep
  exact ⟨L', ⟨h2.1, h2.2.1, h2.2.2.1, hts⟩, hli⟩

/-- `next`'s block (ghost 60, `NextBlk`'s capacity). -/
abbrev nextB (g : Nat → BitVec 64) : BitVec 64 × Nat :=
  (g 60, 24 * (((g 62).toNat / 4 + (g 84).toNat + 3) / 4 * 4))

/-- **`XN` across a runtime call** (`RtPost`, the caller giving it `G`) entered at `d1` from the
local area's base, that keeps the live blocks `BL` tracks (`OldBlk`) and `next`'s, `G` missing the
former. -/
theorem XN.rtCallF (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {t : Fin 3} {σ σ' : RtState}
    {g : Nat → BitVec 64} {d1 d2 : MachineData} (hd : rspOf d1 = l - 8#64)
    (hB : RtB rt S σ0 m0 T pool wp cell sc a t.val σ g d1) (h : XN σ0 m0 T sc.lines a t σ g d1)
    {G : BitVec 64 → Prop} (hpost : RtPost rt Sr σ σ' G d1 d2)
    (hkl : ∀ b ∈ σ.live, OldBlk σ0 T sc.lines a t.val g d1 b → b ∈ σ'.live) (hkn : nextB g ∈ σ'.live)
    (hG : ∀ x, G x → ∀ b ∈ σ.live, OldBlk σ0 T sc.lines a t.val g d1 b → ¬InRange b.1 b.2 x) :
    XN σ0 m0 T sc.lines a t σ' g d2 := by
  have hla := hB.rt.2.1.1
  have hla' := hpost.2.2.1
  have hso := hpost.2.2.2.1
  have hk : Kept d1.dmem d2.dmem := hpost.1.2
  have hbl := h.loop.built
  have hO44 : OldBlk σ0 T sc.lines a t.val g d1 (g 44, 24 * (a.D + 1)) := .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
  /- a byte of a block `BL` tracks, handed out during the call and live: off the call's frame -/
  have hfr : ∀ {p : BitVec 64} {n : Nat}, (p, n) ∈ σ.live → NewBlkM σ0 m0 T sc.lines a.taken σ d1 p n →
      OldBlk σ0 T sc.lines a t.val g d1 (p, n) → ∀ i < n,
      ¬(σ.own (p + BitVec.ofNat 64 i) ∨ scratch d1 Sr (p + BitVec.ofNat 64 i) ∨ G (p + BitVec.ofNat 64 i) ∨
        (d1.dmem.get? (p + BitVec.ofNat 64 i)).isNone) := fun hlv hnew hO i hi hr => by
    have hf := R.blk_not_foot hpre hSr hl hd hla hlv (hnew.mono fun _ => taken_freed) hi
    rcases hr with hr | hr | hr | hr
    · exact hf (.inl hr)
    · exact hf (.inr (.inl hr))
    · exact hG _ hr _ hlv hO (inRange_add_self hi)
    · exact hf (.inr (.inr hr))
  have hword : ∀ {o v : Nat}, o + 8 ≤ 24 → UsizeAt d1.dmem (off (hdrL g) o) v → UsizeAt d2.dmem (off (hdrL g) o) v :=
    fun {o v} ho hu => R.UsizeAt.keep hu hso fun i hi => by
      rw [off, addr_add, (h.loop.hdr (i := o + i) (by omega)).2]
      exact hfr hbl.1 hbl.2.1 hO44 _ (h.loop.hdr (i := o + i) (by omega)).1
  have hnb := h.next
  simp only [NextBlk] at hnb
  refine ⟨⟨Built.rtCallF hpre hSr hl hd hbl hla hpost (F := OldBlk σ0 T sc.lines a t.val g d1)
      (fun b hb => hb.elim (fun e => by rw [e]; exact hO44)
        fun ⟨j, hj, c, q, h0, h8, e⟩ => .inr (.inr (.inr (.inr (.inr (.inr ⟨j, hj, c, q, h0, h8, e⟩)))))) hkl hG,
      h.loop.even, h.loop.next, h.loop.le⟩,
    ⟨hword (by decide) h.cur.1, hword (by decide) h.cur.2.1, h.cur.2.2⟩, ?_⟩
  simp only [NextBlk]
  refine ⟨hkn, ⟨fun i hi => hk _ (hnb.2.1.1 i hi), hnb.2.1.2.1, fun i hi => ⟨(hnb.2.1.2.2 i hi).1, hla'.1 _ hkn i hi⟩⟩,
    hnb.2.2.1, hnb.2.2.2.1, fun b hb => hnb.2.2.2.2 b (OldBlk.frame hso (fun t' ht j hj i hi hw => ?_)
      (fun j hj i hi hw => ?_) hb)⟩
  · obtain ⟨ls, hL, -⟩ := hB.layers t' ht
    obtain ⟨hlt, e⟩ := LayersAt.hdr hL hj hi
    rw [e] at hw
    exact hfr hL.2.2.1 hL.2.2.2.1 (.inr (.inr (.inr (.inr (.inl ⟨t', ht, .inl rfl⟩))))) _ hlt hw
  · rw [off, addr_add] at hw
    exact hfr hbl.1 hbl.2.1 hO44 _ (by omega) hw

/-- **At `c723`**, after the inline `next_level`: `XN`, and `next`'s block holding the level's
products (`mulPairsA` twice) of the current level `cur`, `build_layers`' stored level. -/
def X723 (σ0 : RtState) (m0 : MachineData) (T : Nat) (lines : Nat → BitVec 64 × Nat) (a : ProductsArgs)
    (t : Fin 3) : RtState → (Nat → BitVec 64) → MachineData → Prop :=
  fun σ g d => XN σ0 m0 T lines a t σ g d ∧ ∃ cur : List E, cur.length = (g 62).toNat ∧
    StoresLevel cur ((LeanVM.Prover.treeLayers a.D (a.P t)).getD (g 58).toNat #[]) ∧
    EsAt d.dmem (g 60) (LeanVM.Prover.mulPairsA (LeanVM.Prover.mulPairsA cur.toArray)).toList

/-- **`c704 → c723`**, the inline `next_level` (`tramp5` on every task by the dispatcher's worker,
`next_inline`): `X723`. The runtime keeps every block `BL` tracks and `next`'s, which are no
worker's current lines (`hln`; `hln0` for an empty line and an empty block, which union 7's
nonempty live blocks will rule out); the constants are apart from the GOT slots (`hgot`). -/
theorem c704_c723 (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hjob : NextLevelJobSpec rt Sr sc.off cell)
    (hgot : ∀ r ∈ tableRegions productsRodata, GotApart r.1 r.2) (t : Fin 3) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c704 t.val)
      (fun g d => Base m0 g d ∧ PB rt S σ0 m0 T pool wp cell dtpoff sc a t.val (XD σ0 m0 T sc.lines a t) g d) g st)
    {l : Leaf} (hl : l ∈ (run code jumpTargets stops (c704 t.val).i (c704 t.val).S).getD [])
    (hstop : l.stop = .call tramp5 723) {st1 : MachineState}
    (hm : Match ((c704 t.val).envAt k g st.data) l.S st1.data)
    (hpc : Stop.Ok ((c704 t.val).envAt k g st.data) k st1 (.call tramp5 (c723 t.val).i))
    (hend : (g 60).toNat + 24 * ((g 62).toNat / 4) < 2 ^ 64)
    (hw0 : ∃ w0, WordAt st1.data.dmem cell 8 w0 ∧ w0 < T)
    (hln : ∀ i < T, ∀ cap q, WordAt st1.data.dmem (scratchCell (sc.tbs i) sc.off + 8#64) 8 cap →
      WordAt st1.data.dmem (scratchCell (sc.tbs i) sc.off + 16#64) 8 q.toNat → 0 < cap →
      ¬(OldBlk σ0 T sc.lines a t.val g st1.data (lineBlock (q, cap)) ∨ lineBlock (q, cap) = nextB g))
    (hln0 : ∀ i < T, ∀ q, WordAt st1.data.dmem (scratchCell (sc.tbs i) sc.off + 8#64) 8 0 →
      WordAt st1.data.dmem (scratchCell (sc.tbs i) sc.off + 16#64) 8 q.toNat →
      ¬OldBlk σ0 T sc.lines a t.val g st1.data (lineBlock (q, 0))) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c723 t.val)
      (fun g d => Base m0 g d ∧ PB rt S σ0 m0 T pool wp cell dtpoff sc a t.val (X723 σ0 m0 T sc.lines a t) g d)
      (gC [] [] [] ((c704 t.val).envAt k g st.data) st2.data) st2 ∨ AtStop st2) st1 := by
  have hb := hA.p.1
  have hpb := hA.p.2
  have hAs : Std (c704 t.val) := cB_std
  have hBs : Std (c723 t.val) := cB_std
  let env := (c704 t.val).envAt k g st.data
  have hlo := hb.loc
  obtain ⟨cur, w, hwT, hlen, hst, hnok, hheap, hcp⟩ := claim704 hpre hS hSr t hA hl hstop hm hend hw0 0
  have h704 := ok704 t.val t.isLt
  rw [Bool.and_eq_true] at h704
  have hok' := List.all_eq_true.mp h704.1 l hl
  rw [hstop] at hok'
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hok'
  obtain ⟨⟨⟨⟨⟨hok, hrsp⟩, -⟩, -⟩, -⟩, -⟩ := hok'
  have hr : rspOf st1.data = g 24 - 8#64 := E.rsp_call hAs hm hrsp
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hso1 := hm.sameOutside_within hA.wf (E.writes_of_call hok)
  have hW1 : ∀ x, InLim env [(9, 0, 8), (24, 0, 1)] x → scratchRet m0 S x ∨ OffHeap σ0 m0 T pool wp cell sc a x :=
    fun x hx => (leaf704 hpre hS t hA hx).imp_right fun e => by rw [e, hpb.task]; exact task_off hpre
  /- the runtime and the loop at the call -/
  obtain ⟨σ, hB0, hxd0⟩ := hpb.rt
  have hB := hB0.frameT hpre (fun _ _ => rfl) hso1 hk1 hW1
  have hxn := hxd0.xn.frameT hpre hB0 (fun _ _ => rfl) hso1 hk1 hW1
  have hbig := hxd0.big
  have hrt := hB.rt
  have hla := hrt.2.1.1
  obtain ⟨L, hpr, hLi⟩ := hB.pool
  have hnb := hxn.next
  simp only [NextBlk] at hnb
  /- the current level's buffer, a block `BL` tracks -/
  have hlvD : (g 58).toNat ≤ a.D := by have := hxn.loop.next; have := hxn.loop.le; omega
  obtain ⟨lv, ⟨capc, qc, u0, u8, u16, hle, -, hblk⟩, -⟩ := hxn.loop.built.2.2 _ hlvD
  obtain rfl : qc = g 61 := BitVec.eq_of_toNat_eq (UsizeAt.unique u8 hxn.cur.1)
  have hlv : lv.length = (g 62).toNat := UsizeAt.unique u16 hxn.cur.2.1
  have hOc : OldBlk σ0 T sc.lines a t.val g st1.data (g 61, 24 * capc) :=
    .inr (.inr (.inr (.inr (.inr (.inr ⟨_, hlvD, capc, g 61, u0, u8, rfl⟩)))))
  have hlvc : (g 61, 24 * capc) ∈ σ.live := by
    rcases hblk with h0 | ⟨h, -⟩
    · omega
    · exact h
  /- the blocks `BL` tracks and `next`'s are no worker's current lines -/
  have hne : ∀ b, (OldBlk σ0 T sc.lines a t.val g st1.data b ∨ b = nextB g) → ∀ i < T, b ≠ lineBlock (L i) := by
    intro b hb' i hi e
    obtain ⟨-, w8, w16, -⟩ := (hpr.2.2.2 i hi).1
    subst e
    by_cases h0 : (L i).2 = 0
    · have eL : L i = ((L i).1, 0) := Prod.ext rfl h0
      rcases hb' with hb' | hb'
      · rw [eL] at hb'
        exact hln0 i hi (L i).1 (h0 ▸ w8) w16 hb'
      · have := congrArg Prod.snd hb'
        simp only [lineBlock, h0, Nat.mul_zero] at this
        omega
    · exact hln i hi (L i).2 (L i).1 w8 w16 (Nat.pos_of_ne_zero h0) hb'
  have hne' : ∀ b, (OldBlk σ0 T sc.lines a t.val g st1.data b ∨ b = nextB g) → ∀ i < T, 0 < (L i).2 →
      b ≠ lineBlock (L i) := fun b hb' i hi _ => hne b hb' i hi
  /- the trampoline's precondition -/
  have hoff : ∀ p, NextJ (dispView (g 24) (g 60) (cur.length / 4) (g 61) cur.length)
      (InRange (g 61) (24 * cur.length)) p ∨ scratchRet st1.data Sr p → OffRt σ T sc.tbs sc.off L p := by
    rintro p (((hd | ⟨wd, hwd, hin⟩) | hro | hin) | hsr)
    · exact offRt_live hpre hrt hpr hnb.1 (hne' _ (.inr rfl))
        (inRange_mono (b := g 60) (n := 24 * (cur.length / 4)) hd (by omega)) (hheap p (.inr hd))
    · exact offRt_stack hpre hrt hLi ((scratchRet_iff (pre_stack hpre)).mpr (by
        have := view_word hlo hwd hin
        have := hlo.2.1
        have := hlo.2.2
        have := (pre_stack hpre).1
        omega))
    · exact offRt_rodata hpre hrt hLi hgot hro
    · exact offRt_live hpre hrt hpr hlvc (hne' _ (.inl hOc))
        (inRange_mono (b := g 61) (n := 24 * cur.length) hin (by omega)) (hheap p (.inl hin))
    · exact offRt_stack hpre hrt hLi (callee_stack hpre hSr hlo hr hsr).1
  have e5 : tramp5 = trampoline 5 := rfl
  have hpos : 0 < (dispView (g 24) (g 60) (cur.length / 4) (g 61) cur.length).len := by
    show 0 < cur.length / 4
    omega
  have hspec : ∀ m, (ClaimPre Sr (nextJob (dispView (g 24) (g 60) (cur.length / 4) (g 61) cur.length) 0) cell
        (NextInv (dispView (g 24) (g 60) (cur.length / 4) (g 61) cur.length) (g 61) cur (InRange (g 61) (24 * cur.length)))
        (NextJ (dispView (g 24) (g 60) (cur.length / 4) (g 61) cur.length) (InRange (g 61) (24 * cur.length)))
        (fun _ _ => True) ⟨0, (dispView (g 24) (g 60) (cur.length / 4) (g 61) cur.length).tasks, w⟩ m ∧
      ProverAsm.Runtime.RtAt rt σ m.dmem ∧ TlsScratch σ T sc.tbs sc.off L m.dmem ∧
      ∀ p, NextJ (dispView (g 24) (g 60) (cur.length / 4) (g 61) cur.length) (InRange (g 61) (24 * cur.length)) p ∨
        scratchRet m Sr p → OffRt σ T sc.tbs sc.off L p) →
      Eventually (step1 Host.exe) (fun st => (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
        (NextPost (dispView (g 24) (g 60) (cur.length / 4) (g 61) cur.length) cur (InlineFrame Sr σ T L) m st.data ∧
          ∃ σ' lines', RtStep rt T sc.tbs sc.off σ L σ' lines' m st.data)) ∨ AtStop st)
        ⟨m, Kraken.Labels.label! tramp5⟩ := fun m hm' => by
    rw [e5]
    exact next_inline hjob hnok hpos hwT m hm'
  refine pcallS hpre hS hAs hBs hA hm hpc (Stp := AtStop)
    (Qc := fun m d => NextPost (dispView (g 24) (g 60) (cur.length / 4) (g 61) cur.length) cur (InlineFrame Sr σ T L) m d ∧
      ∃ σ' lines', RtStep rt T sc.tbs sc.off σ L σ' lines' m d) hspec ⟨hcp, RtAtM.rtAt hrt, hpr.2.2.2, hoff⟩
    (σ := []) (res := []) (p := 25) (lim := [(9, 0, 8), (24, 0, 1)]) (clim := []) hok (by decide) (by decide)
    (fun q hq => ?_)
    (Rc := fun x => RtFoot σ Sr st1.data x ∨ ((∃ i < T, InRange (lineBlock (L i)).1 (lineBlock (L i)).2 x) ∨
      InRange (g 60) (24 * (cur.length / 4)) x))
    (Q' := PB rt S σ0 m0 T pool wp cell dtpoff sc a t.val (X723 σ0 m0 T sc.lines a t)) fun st2 hq => ?_
  · simp only [show (c704 t.val).dirty.tail = [(24, 0, 1)] from rfl, List.cons_append, List.nil_append,
      List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inr fun x h st2 => .inl (R.task_dirty (R.cut3_task g) (R.cut3_task _)
        (show (24, 0, 1) ∈ [(0, 0, 48), (24, 0, 1)] by simp) rfl h)
    · exact .inl rfl
    · exact .inr fun x h st2 => .inl (R.task_dirty (R.cut3_task g) (R.cut3_task _)
        (show (24, 0, 1) ∈ [(0, 0, 48), (24, 0, 1)] by simp) rfl h)
  /- after the call -/
  obtain ⟨hnp, σ', L', hstep⟩ := hq
  have hsv : Saved st1.data st2.data := hnp.2.1
  have hdf2 : st2.data.df = false := hnp.2.2
  have hso2 : SameOutside st1.data.dmem st2.data.dmem (fun p => scratch st1.data Sr p ∨
      RtMem σ T L st1.data.dmem p ∨ InRange (g 60) (24 * (cur.length / 4)) p) := fun p hp => by
    classical
    rw [hnp.1 p (fun h => hp (h.imp_right .inl))]
    exact ite_eq_right_iff.mpr fun h => absurd (.inr (.inr h)) hp
  have hpost := RtStep.rtPost hstep hsv hso2
  /- the bytes the call is given: the old lines, `next`'s -/
  have hE : ∀ x, ((∃ i < T, InRange (lineBlock (L i)).1 (lineBlock (L i)).2 x) ∨
      InRange (g 60) (24 * (cur.length / 4)) x) → RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x := by
    rintro x (hx | hx)
    · exact RtMem.entry hrt hLi hk0 (.inr (.inr hx))
    · exact hheap x (.inr hx)
  have hAborn : ∀ r ∈ (c704 t.val).born, r = 8 ∨ r = 9 ∨ 25 ≤ r := fun r hr => by
    simp [c704, dispC, cB, cut3, cut2] at hr; omega
  have hap := rt_apart hpre hS hSr hAs hAborn (R.cut3_task g) hA hpb.task hk1 hr hrt
    (fun r hr' b n hbr => absurd (R.regions_lt hbr) (by
      rw [show (c704 t.val).rs.length = 25 from rfl]
      omega))
  obtain ⟨hce, hrt2⟩ := rt_callEffE hpre hSr hA hm hr (List.Subset.refl _) hrt hpost hE (clim := [])
    (fun x h => .inr h) (fun x h _ => hE x h)
    (fun r b n hbr i hi h => h.elim (hap r b n hbr i hi) fun hg => by
      have hr25 : r < 25 := (show (c704 t.val).rs.length = 25 from rfl) ▸ R.regions_lt hbr
      exact R.heap_apart hpre hS hAs hAborn (R.cut3_task g) hA hpb.task hr25 hbr hi (hE _ hg))
    (B := c723 t.val) (p := 25) (g' := gC [] [] [] env st2.data)
  /- the blocks kept, the bytes given apart from them -/
  have hkl : ∀ b ∈ σ.live, (OldBlk σ0 T sc.lines a t.val g st1.data b ∨ b = nextB g) → b ∈ σ'.live :=
    fun b hb' hO => hstep.2.2.2.1 b hb' (hne b hO)
  have hG : ∀ x, ((∃ i < T, InRange (lineBlock (L i)).1 (lineBlock (L i)).2 x) ∨
      InRange (g 60) (24 * (cur.length / 4)) x) → ∀ b ∈ σ.live, OldBlk σ0 T sc.lines a t.val g st1.data b →
      ¬InRange b.1 b.2 x := by
    rintro x (⟨i, hi, hx⟩ | hx) b hb' hO hin
    · by_cases h0 : (L i).2 = 0
      · unfold InRange lineBlock at hx
        simp only [h0, Nat.mul_zero] at hx
        exact Nat.not_lt_zero _ hx
      · exact apart_live hla hb' ((hpr.2.2.2 i hi).2.1 (Nat.pos_of_ne_zero h0)) (hne b (.inl hO) i hi) hin hx
    · obtain ⟨j, hj, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hx
      exact hnb.2.2.2.2 b hO j (by omega) hin
  have hk2 : Kept st1.data.dmem st2.data.dmem := hpost.1.2
  have hpool := PoolNow.dispatch hrt hk0 hpr hLi hk2 hpost.2.2.2.1 (fun q hq hf => by
      rcases hq with hq | hq | hq | hq
      · exact foot_not_pool hpre hSr hlo hr hrt hpr hf (.inl hq)
      · exact foot_not_pool hpre hSr hlo hr hrt hpr hf (.inr (.inl hq))
      · exact R.heap_not_pool hpre (hE q hq) hf
      · exact foot_not_pool hpre hSr hlo hr hrt hpr hf (.inr (.inr hq))) hstep
  have hB2 := hB.rtCallF hpre hSr hlo hr hk0 hpost (fun b hb' hO => hkl b hb' (.inl hO))
    (fun x hx => ⟨fun h => R.psRc_not_heap hpre h (hE x hx), heap_not_leaves hpre (hE x hx), hG x hx⟩) hrt2 hpool
    (fun _ _ => rfl)
  have hxn2 := hxn.rtCallF hpre hSr hlo hr hB hpost (fun b hb' hO => hkl b hb' (.inl hO)) (hkl _ hnb.1 (.inr rfl)) hG
  /- `next`'s block holds the level's products -/
  have hes := NextPost.esAt hnp rfl (by
      have := hnb.2.1.2.1
      unfold NoWrap at this ⊢
      show (g 60).toNat + 24 * (cur.length / 4) ≤ 2 ^ 64
      omega) fun i hi hf => by
    show False
    have hi' : i < 24 * (((g 62).toNat / 4 + (g 84).toNat + 3) / 4 * 4) := by
      change i < 24 * (cur.length / 4) at hi
      omega
    rcases hf with hf | (hf | hf | ⟨j, hj, hx⟩)
    · exact rtMemT_not_stack hpre ((hnb.2.1.2.2 i hi').1.imp_right taken_freed)
        (callee_stack hpre hSr hlo hr (Nat.lt_of_lt_of_le hf (Nat.le_add_right _ _))).1
    · exact hla.1 _ hnb.1 i hi' hf
    · have := hnb.2.1.1 i hi'
      change (st1.data.dmem.get? (g 60 + BitVec.ofNat 64 i)).isNone = true at hf
      rw [Option.isNone_iff_eq_none.mp hf] at this
      cases this
    · by_cases h0 : (L j).2 = 0
      · unfold InRange lineBlock at hx
        simp only [h0, Nat.mul_zero] at hx
        exact Nat.not_lt_zero _ hx
      · exact apart_live hla hnb.1 ((hpr.2.2.2 j hj).2.1 (Nat.pos_of_ne_zero h0)) (hne _ (.inr rfl) j hj)
          (inRange_add_self hi') hx
  have e : gC [] [] [] ((c704 t.val).envAt k g st.data) st2.data = g := funext fun _ => rfl
  refine ⟨hce, fresh2_none (Nat.le_of_eq (rfl : (c723 t.val).rs.length = 25)), fun q hq => ?_, fun q hq => ?_,
    hdf2, ?_⟩
  · simp [c723, dispC, cB, cut3, cut2] at hq
  · exact absurd hq (by
      rw [List.drop_eq_nil_of_le (by simp [c723, dispC, cB, cut3, cut2, alignB, constAl, consts_length])]
      exact List.not_mem_nil)
  rw [e]
  exact ⟨Base.next (fun _ _ => rfl) hb hdf2, hpb.ones, hpb.D, hpb.D64, hpb.task, σ', hB2, hxn2, cur, hlen, hst, hes⟩

end

end

end ProverAsm.Bus.X64.Products.BL
