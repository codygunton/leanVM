module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Hints.Dlog.Ends
public import ProverX64V3Clmul.Hints.Addr
public import ProverX64V3Clmul.Hints.IndexNew

/-!
# `bounded_dlog`'s entry and the table's initialization

`to_b1`: from the entry with `DlogPre`, `b0` pushes five registers and reads `TABLE`'s `Once` word.
Complete (`0`, the table built), on to `b1`; else `b18` calls `OnceLock::initialize`
(`TableInitSpec`), which builds it, and `b19` restores the arguments, on to `b1`. Either way at `b1`
(`Mid`): the table built at `h`, the run's effect from the entry a `Frame` on its stack and the
table's memory, the pushes in place, the lookup's bytes kept, `out` off the table.
-/

namespace ProverX64V3Clmul.Hints.DlogProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Execute.HintsBoundedDlog
open ProverX64V3Clmul.Runtime ProverAsm.Model.Hints LeanVM.Parameters ProverX64V3Clmul.Hints
open ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.Hints.FindProof (not_both add_sub_toNat)
open ProverAsm.Runtime.LibcWitness (wordAt_of_byteOf)
open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

variable [Kraken.Labels]

/-- The stack of `bounded_dlog` with its frame, for `TABLE`'s closure with `S` bytes below its frame. -/
abbrev dlogStack (S : Nat) : Nat := Init.initStack S + dlogFrame

/-- **At `bounded_dlog`'s entry** under the run `C`: `out`'s 32 bytes, `TABLE` as the run sees it, the constants. -/
structure DlogIn (C : RunCfg) (V : TableView) (S : Nat) (σ : RtState) (tb : Option GPowHdr) (m : MachineData) : Prop where
  rt : RtPre C.rt (dlogStack S) σ m
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8
  consts : HintsConsts σ m (dlogStack S)
  out : HeapOk σ m (dlogStack S) (reg m .rdi, 32) []
  outMine : ∀ q, InRange (reg m .rdi) 32 q → C.Mine q
  outOff : OffTable tb [(reg m .rdi, 32)]
  tab : TabAt V σ m.dmem tb
  tabOff : TableOffStack m (dlogStack S)
  blkOff : TableBlocksOffStack tb m (dlogStack S)
  vt : VtableAt m.dmem
  vtOff : VtableOffStack σ m (dlogStack S)
  off : ConstsOffTable
  rd : ∀ q, ConstByte q ∨ InRange (addrOf vtableLabel + 32#64) 8 q → ∀ d, C.Rd d q

/-- **At `b1`**, from the entry `m0` with `S` bytes of stack: the arguments in place, the table published in the blocks of `h`,
the run's effect a `Frame` on the stack and the table's memory, the pushes, the lookup's bytes, and `out` off the table. -/
structure Mid [Host] (C : RunCfg) (V : TableView) (k S : Nat) (σ σ1 : RtState) (tb : Option GPowHdr)
    (h : GPowHdr) (m0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b1Offset)
  rsp : reg st.data .rsp = rspOf m0 - 40#64
  rdi : reg st.data .rdi = reg m0 .rdi
  rsi : reg st.data .rsi = reg m0 .rsi
  rdx : reg st.data .rdx = reg m0 .rdx
  r13 : reg st.data .r13 = reg m0 .r13
  df : st.data.df = false
  frame : Frame C.rt σ σ1 (scratch m0 S) (TableMem (some h)) m0 st.data
  keptTab : ∀ p, TableMem (some h) p → ¬ σ.own p → (m0.dmem.get? p).isSome → (st.data.dmem.get? p).isSome
  out : TabOut C V S σ σ1 tb h m0 st.data
  pushed : DPushed m0 st.data.dmem
  lookup : BytesAt st.data.dmem (addrOf lookupL) Field.Inv.spillBytes
  outOff : ∀ p, InRange (reg m0 .rdi) 32 p → ¬ TableMem (some h) p

end

public section

/-- The pushes stay where memory agrees on the frame from `E - 40` and the return address. -/
theorem DPushed.of_agree {m0 : MachineData} {d d' : DataMem} (h : DPushed m0 d)
    (hT : 48 ≤ (rspOf m0).toNat) (htop : (rspOf m0).toNat + 8 ≤ 2 ^ 64)
    (hag : ∀ p, (rspOf m0).toNat - 40 ≤ p.toNat → p.toNat < (rspOf m0).toNat + 8 →
      d'.get? p = d.get? p) : DPushed m0 d' := by
  have h48 : (stackBelow m0 48).toNat = (rspOf m0).toNat - 48 := KeccakGkr.toNat_sub_of_le hT
  have hw : ∀ o v, 8 ≤ o → o + 8 ≤ 48 →
      WordAt d (stackBelow m0 48 + BitVec.ofNat 64 o) 8 v →
      WordAt d' (stackBelow m0 48 + BitVec.ofNat 64 o) 8 v := fun o v ho1 ho2 hw ↦
    hw.of_agree fun i hi ↦ hag _
      (by rw [toNat_add_of_lt (by rw [toNat_add_of_lt (by rw [h48]; omega), h48]; omega),
        toNat_add_of_lt (by rw [h48]; omega), h48]; omega)
      (by rw [toNat_add_of_lt (by rw [toNat_add_of_lt (by rw [h48]; omega), h48]; omega),
        toNat_add_of_lt (by rw [h48]; omega), h48]; omega)
  exact ⟨hw 8 _ (by decide) (by decide) h.rbx, hw 16 _ (by decide) (by decide) h.r12,
    hw 24 _ (by decide) (by decide) h.r14, hw 32 _ (by decide) (by decide) h.r15,
    hw 40 _ (by decide) (by decide) h.rbp, fun j hj ↦ by
      rw [hag _ (by rw [toNat_add_of_lt (by omega)]; omega)
        (by rw [toNat_add_of_lt (by omega)]; omega)]
      exact h.ret j hj⟩

/-- The table's bytes and its blocks are off a call's stack. -/
theorem tab_off_stack [Kraken.Labels] {V : TableView} {σ : RtState} {m : MachineData} {n : Nat} {tb : Option GPowHdr} (hstk : StackOk m n)
    (htab : TabAt V σ m.dmem tb) (htoff : TableOffStack m n) (htboff : TableBlocksOffStack tb m n) :
    ∀ p, TableMem tb p → ¬ scratchRet m n p := by
  have key : ∀ (a : BitVec 64) (l : Nat), NoWrap a l → Apart a l (rspOf m - BitVec.ofNat 64 n) (n + 8) →
      ∀ p, InRange a l p → ¬ scratchRet m n p := by
    intro a l hnw hap p hp hs
    unfold Apart at hap; unfold NoWrap at hnw
    rw [KeccakGkr.toNat_sub_of_le hstk.1] at hap
    rw [scratchRet_iff hstk.1 hstk.2.1] at hs
    rw [inRange_num rfl hnw] at hp
    omega
  rintro p (hp | ⟨g, rfl, b, hb, hin⟩)
  · exact key _ _ htab.1.1 htoff p hp
  · exact key _ _ (htab.2.blk b hb).2.1 (htboff g rfl b hb) p hin

/-- `TabOut` from the entry `m0`, given from a later state `m` that the run's stack writes reached. -/
theorem _root_.ProverX64V3Clmul.Hints.TabOut.from [Kraken.Labels] {C : RunCfg} {V : TableView} {n n' : Nat} {σ σ' : RtState} {tb : Option GPowHdr} {h : GPowHdr}
    {m0 m m' m'' : MachineData} (O : TabOut C V n' σ σ' tb h m m') (hrt : RtPre C.rt n σ m0) (hk : Kept m0.dmem m.dmem)
    (hh : HoleKept m0 m) (hd : m''.dmem = m'.dmem) : TabOut C V n σ σ' tb h m0 m'' := by
  refine ⟨hd ▸ O.tab, O.step, O.swap, fun b hb ↦ ?_, fun hn q hq ↦ (O.fresh hn q hq).imp_right (isNone_of_kept hk), fun p hp hn ↦ by
    rw [hd]; exact (hh.trans O.hole) p hp hn⟩
  obtain ⟨hmap, hnw, hall⟩ := O.handed b hb
  refine ⟨by rw [hd]; exact hmap, hnw, fun i hi ↦ ?_⟩
  obtain ⟨h1, h2, -⟩ := hall i hi
  have h1' : σ.own (b.1 + BitVec.ofNat 64 i) ∨ (m0.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone := by
    rcases h1 with h | h | h
    · exact .inl h
    · exact .inr (isNone_of_kept hk h)
    · exact h.elim
  exact ⟨h1'.elim .inl fun h ↦ .inr (.inl h), h2, fun hs ↦ h1'.elim (hrt.2.2.2.1 _ hs)
    (not_isNone_of_isSome (stackOk_mapped hrt.1 hs))⟩

variable [Host] {C : RunCfg} {V : TableView} {k Sc : Nat}

/-- **From the entry to `b1`**, through `OnceLock::initialize` when the table is not seen. -/
theorem to_b1 (hC : C.Ok) (hp : Placed code k) (T : TableRun C V Sc) (hinit : Init.InitIn C V Sc) {σ : RtState}
    {tb : Option GPowHdr} {m0 : MachineData} {R : MachineState → Prop} (H : DlogIn C V Sc σ tb m0) (hstk : C.OnStk (dlogStack Sc) m0)
    (hstop : ∀ st, AllocAbort st → R st)
    (cont : ∀ st σ1 h, Mid C V k (dlogStack Sc) σ σ1 tb h m0 st → Eventually C.tr R st) :
    Eventually C.tr R ⟨m0, Kraken.label! boundedDlogLabel⟩ := by
  obtain ⟨hrt, hdf, h16, hcs, ⟨-, homap, hdis, hnown, -⟩, -, hofft, htab, htoff, htboff, hvt, hvoff, hct, hrd⟩ := id H
  set S := dlogStack Sc with hSdef
  have hS : S = Init.initStack Sc + 48 := rfl
  have hS0 : Init.initStack Sc = Sc + 1536 := rfl
  obtain ⟨⟨hT, htop, hmap⟩, -, -, hsown0, -, -⟩ := id hrt
  set E := rspOf m0 with hE
  set r0 := E.toNat with hr0
  have hE0 : (rspOf m0).toNat = r0 := rfl
  have hstkN : (E - BitVec.ofNat 64 S).toNat = r0 - S := KeccakGkr.toNat_sub_of_le hT
  have h48 : (stackBelow m0 48).toNat = r0 - 48 := KeccakGkr.toNat_sub_of_le (r := E) (S := 48) (by rw [← hr0]; omega)
  have h40 : (E - 40#64).toNat = r0 - 40 := KeccakGkr.toNat_sub_of_le (S := 40) (by omega)
  have hsr : ∀ p, scratchRet m0 S p ↔ r0 - S ≤ p.toNat ∧ p.toNat < r0 + 8 := fun p ↦ scratchRet_iff hT htop
  have hsc : ∀ p, scratch m0 S p ↔ r0 - S ≤ p.toNat ∧ p.toNat < r0 := fun p ↦ scratch_iff hT
  have hsmap : ∀ p, scratchRet m0 S p → (m0.dmem.get? p).isSome := fun p hp ↦ stackOk_mapped hrt.1 hp
  have hfr56 : ∀ i < 56, scratchRet m0 S (stackBelow m0 48 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [hsr, toNat_add_of_lt (by rw [h48]; omega), h48]; omega
  have hfrIn : ∀ {d : DataMem}, C.HasAll d [] [(stackBelow m0 48, 56)] :=
    .cons (.of_mine fun i hi ↦ hC.stk_mine (hstk _ (hfr56 i hi))) .nil
  have hfrnw : NoWrap (stackBelow m0 48) 56 := by unfold NoWrap; rw [h48]; omega
  have hwfE : ∀ (d : MachineData) (ret : BitVec 64), (∀ p, scratchRet m0 S p → (d.dmem.get? p).isSome) →
      (Env.ofMachine d [(stackBelow m0 48, 56)] (fun _ ↦ 0) ret).WF := fun d ret hk ↦
    Env.wf_of ⟨⟨fun i hi ↦ hk _ (hfr56 i hi), hfrnw⟩, trivial⟩ (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
  have hstkM : ∀ (d : MachineData) (ret : BitVec 64), rspOf d = E - 40#64 →
      Match (Env.ofMachine d [(stackBelow m0 48, 56)] (fun _ ↦ 0) ret) stkS d := fun d ret hr ↦ by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf d = stackBelow m0 48 + BitVec.ofInt 64 8
    rw [hr, show BitVec.ofInt 64 8 = 8#64 from rfl, stackBelow]
    bv_omega
  -- `out`, `TABLE`, the constants and the vtable's word: off the stack.
  have honw : NoWrap (reg m0 .rdi) 32 := hdis.1 (reg m0 .rdi, 32) (by simp)
  have hTo : ∀ p, TableMem tb p → ¬ scratchRet m0 S p := tab_off_stack hrt.1 htab htoff htboff
  have hTnw := htab.1.1
  have hcA : ∀ (a : BitVec 64) (n : Nat), ConstArea σ m0 S a n → ∀ p, InRange a n p → ¬ scratchRet m0 S p := by
    rintro a n ⟨hnw, hap, -⟩ p hin hs
    unfold Apart at hap; unfold NoWrap at hnw
    rw [hstkN] at hap
    rw [inRange_num rfl hnw] at hin; rw [hsr] at hs
    omega
  have hcS : ∀ p, ConstByte p → ¬ scratchRet m0 S p := by
    rintro p (⟨l, hl, hin⟩ | hin | hin)
    · exact hcA _ _ (hcs.1 l hl).2.2 p hin
    · exact hcA _ _ hcs.2.2 p hin
    · exact hcA _ _ hcs.2.1.2.1.2 p hin
  have hvS : ∀ p, InRange (addrOf vtableLabel + 32#64) 8 p → ¬ scratchRet m0 S p := hcA _ _ hvoff
  have hlkm : lookupL ∈ lookupLabels := by simp [lookupLabels, lookupL]
  obtain ⟨hlk0, -, hlkA⟩ := hcs.1 lookupL hlkm
  have hlkC : ∀ i < 16, ConstByte (addrOf lookupL + BitVec.ofNat 64 i) := fun i hi ↦ .inl ⟨lookupL, hlkm, inRange_off0 hi⟩
  -- What a published table gives at `b1`: its memory is off the stack, the lookup and `out`.
  have hblkS : ∀ {h : GPowHdr} {σ1 : RtState} {d : DataMem}, TabAt V σ1 d (some h) → (tb.isSome → some h = tb) →
      (tb = none → ∀ q, InRegions (h.blocks babyTable) q → σ.own q ∨ (m0.dmem.get? q).isNone) →
      (∀ p, scratchRet m0 S p → ¬ TableMem (some h) p) ∧
      (∀ i < 16, ¬ InRegions (h.blocks babyTable) (addrOf lookupL + BitVec.ofNat 64 i)) ∧
      ∀ p, InRange (reg m0 .rdi) 32 p → ¬ TableMem (some h) p := by
    intro h σ1 d htab' hstep hfr
    obtain ⟨hTap, hbap⟩ := hofft (reg m0 .rdi, 32) (List.mem_singleton_self _)
    cases tb with
    | some g =>
      cases hstep rfl
      refine ⟨fun p hs hp ↦ hTo p hp hs, fun i hi ⟨b, hb, hin⟩ ↦ ?_, fun p hp ht ↦ ?_⟩
      · exact FindProof.not_both ((htab.2.coff b hb).1 lookupL hlkm) hlkA.1 (htab.2.blk b hb).2.1 (inRange_off0 hi) hin
      · rcases ht with ht | ⟨g', hg, b, hb, hin⟩
        · exact FindProof.not_both hTap honw hTnw hp ht
        · cases hg
          exact FindProof.not_both (hbap h rfl b hb) honw (htab.2.blk b hb).2.1 hp hin
    | none =>
      have key : ∀ p, ¬ σ.own p → (m0.dmem.get? p).isSome → ¬ InRegions (h.blocks babyTable) p := fun p ho hm hb ↦
        (hfr rfl p hb).elim ho (not_isNone_of_isSome hm)
      refine ⟨fun p hs ht ↦ ?_, fun i hi ↦ key _ (hlkA.2.2 i hi) (by rw [hlk0 i (by simp [Field.Inv.spillBytes]; omega)]; rfl),
        fun p hp ht ↦ ?_⟩
      · rcases ht with ht | ⟨g', hg, hb⟩
        · exact hTo p (.inl ht) hs
        · cases hg; exact key p (hsown0 p hs) (hsmap p hs) hb
      · rcases ht with ht | ⟨g', hg, hb⟩
        · exact FindProof.not_both hTap honw hTnw hp ht
        · cases hg
          exact key p (hnown p ⟨_, List.mem_singleton_self _, hp⟩) (homap.isSome_of_inRange hp) hb
  -- `b0`: the pushes.
  rw [show Kraken.label! boundedDlogLabel = Host.addrOf (k + b0Offset) by
    rw [show boundedDlogLabel = entryLabel from rfl, hp.label entry_at, entry_eq]]
  have hk0 : b0.IsInfixAt Host.prog (k + b0Offset) := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  rw [b0_split] at hk0
  obtain ⟨hkP, hk0'⟩ := hk0.append
  obtain ⟨hkW, hkT⟩ := hk0'.append
  rw [b0_len.1] at hkW hkT
  rw [b0_len.2.1] at hkT
  have hwf0 := hwfE m0 0 hsmap
  have hm0 : Match (Env.ofMachine m0 [(stackBelow m0 48, 56)] (fun _ ↦ 0) 0) entryS m0 := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf m0 = stackBelow m0 48 + BitVec.ofInt 64 48
    rw [show BitVec.ofInt 64 48 = BitVec.ofNat 64 48 from rfl, stackBelow, BitVec.sub_add_cancel]
  refine run_blk hC hkP pE.run hwf0 hfrIn (fun _ h ↦ by rw [pE_exit] at h; cases h) rfl hm0 fun st1 hm1 hpc1 hdf1 ↦ ?_
  rw [pE_exit, b0_len.1] at hpc1
  obtain ⟨hrsp1, hkeep1⟩ := pE_regs
  have hk01 : Kept m0.dmem st1.data.dmem := hm1.kept hwf0
  have hs01 : SameOutside m0.dmem st1.data.dmem (InRange (E - 40#64) 40) := by
    intro q hq
    refine hm1.get?_mem0 hwf0 fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [pE_mem] at hw'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    have hwr : w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 48 := by
      rcases hw' with rfl | rfl | rfl | rfl | rfl <;> simp
    rw [hwr.1] at hbs
    cases hbs
    rw [inRange_num h40 (by omega)]
    rw [h48] at h1 h2
    omega
  have hW01 : ∀ p, InRange (E - 40#64) 40 p → scratchRet m0 S p := fun p hp ↦ by
    rw [inRange_num h40 (by omega)] at hp; rw [hsr]; omega
  have hag01 : ∀ p, ¬ scratchRet m0 S p → st1.data.dmem.get? p = m0.dmem.get? p := fun p hp ↦ hs01 p fun h ↦ hp (hW01 p h)
  have hpush : ∀ o (v : Reg64), o + 8 ≤ 56 → (∀ i < 8, findWrite 0 (o + i) pE.out.mem = some (.reg v, i)) →
      WordAt st1.data.dmem (stackBelow m0 48 + BitVec.ofNat 64 o) 8 (reg m0 v).toNat :=
    fun o v ho hw ↦ wordAt_of_byteOf (hm1.bytesAt_write (r := 0) rfl ho hw)
  have hpu1 : DPushed m0 st1.data.dmem :=
    ⟨hpush 8 .rbx (by decide) (by rw [pE_mem]; decide), hpush 16 .r12 (by decide) (by rw [pE_mem]; decide),
      hpush 24 .r14 (by decide) (by rw [pE_mem]; decide), hpush 32 .r15 (by decide) (by rw [pE_mem]; decide),
      hpush 40 .rbp (by decide) (by rw [pE_mem]; decide),
      fun j hj ↦ hs01 _ fun hin ↦ by rw [inRange_num h40 (by omega), toNat_add_of_lt (by omega)] at hin; omega⟩
  have hh01 : HoleKept m0 st1.data := holeKept_of_writes hrt hs01 hW01
  have r1 : ∀ r ∈ [Reg64.rbx, .rdx, .rsi, .rdi, .r13], reg st1.data r = reg m0 r := fun r hr ↦ hm1.regs r _ (hkeep1 r hr)
  have e40 : (Sym.ptr 0 8).eval (Env.ofMachine m0 [(stackBelow m0 48, 56)] (fun _ ↦ 0) 0) = E - 40#64 := by
    show stackBelow m0 48 + BitVec.ofInt 64 8 = E - 40#64
    rw [show BitVec.ofInt 64 8 = 8#64 from rfl, stackBelow]
    bv_omega
  have e_rsp1 : rspOf st1.data = E - 40#64 := (hm1.regs _ _ hrsp1).trans e40
  have hrt1 : RtPre C.rt (S - 40) σ st1.data := RtPre.of_push (j := 40) (by rwa [show S - 40 + 40 = S by omega]) e_rsp1 hk01 hs01
  -- The read of the `Once` word, and its test.
  refine T.word_read hC hkW hpc1 ⟨hrt1.2.1, hrt1.2.2.1, hrt1.2.2.2.2.1⟩
    (T.tab_keep htab hs01 fun q hq ht ↦ hTo q ht (hW01 q hq)) fun st2 σ2 v tb' W hv hv0 htab2 hread ↦ ?_
  have hsm1 : ∀ p, scratchRet m0 S p → (st1.data.dmem.get? p).isSome := fun p hp ↦ hk01 p (hsmap p hp)
  have hsm2 : ∀ p, scratchRet m0 S p → (st2.data.dmem.get? p).isSome := fun p hp ↦ hread.kept p (hsm1 p hp)
  refine run_blk hC hkT pT.run (hwfE _ 0 hsm2) hfrIn (fun _ h ↦ by rw [pT_exit] at h; cases h) W.pc
    (hstkM _ 0 ((W.regs .rsp (by decide)).trans e_rsp1)) fun st3 hm3 hpc3 hdf3 ↦ ?_
  have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq (hwfE _ 0 hsm2) pT_mem
  obtain ⟨hrsp3, hkeep3⟩ := pT_regs
  have r3 : ∀ r ∈ [Reg64.rbx, .rdx, .rsi, .rdi, .r13], reg st3.data r = reg m0 r := fun r hr ↦
    (hm3.regs r _ (hkeep3 r hr)).trans ((W.regs r (fun h ↦ by subst h; simp at hr)).trans (r1 r hr))
  have e_rsp3 : rspOf st3.data = E - 40#64 := (hm3.regs _ _ hrsp3).trans e40
  have hdf3' : st3.data.df = false := hdf3.trans (W.df.trans (hdf1.trans hdf))
  rw [pT_exit] at hpc3
  simp only [PcOk] at hpc3
  rw [Init.wordNe_eval (v := v) W.rax hv] at hpc3
  have hF01 : Frame C.rt σ σ (InRange (E - 40#64) 40) (fun _ ↦ False) m0 st1.data := Frame.of_writes hrt hk01 hs01 hW01
  have hW01' : ∀ p, InRange (E - 40#64) 40 p → scratch m0 S p := fun p hp ↦ by
    rw [inRange_num h40 (by omega)] at hp; rw [hsc]; omega
  by_cases hv1 : v = 0
  · -- The table is seen: on to `b1`.
    obtain ⟨h, rfl⟩ := Option.isSome_iff_exists.mp (hv0.mp hv1)
    simp only [hv1, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc3
    have O : TabOut C V S σ σ2 tb h m0 st3.data :=
      (hread.out T hrt1 htab2).from hrt hk01 hh01 hd3
    obtain ⟨hgS, hlkB, hoO⟩ := hblkS htab2 O.step O.fresh
    have hag2 : ∀ p, ¬ TableMem (some h) p → ¬ σ.own p → st3.data.dmem.get? p = st1.data.dmem.get? p := fun p hp ho ↦ by
      rw [hd3]
      rcases hread with ⟨-, -, hd⟩ | ⟨-, g, hg, H'⟩
      · rw [hd]
      · cases hg; exact H'.same p fun h ↦ h.elim hp ho
    refine cont st3 σ2 h ⟨by rw [hpc3]; congr 1, e_rsp3, r3 .rdi (by simp), r3 .rsi (by simp),
      r3 .rdx (by simp), r3 .r13 (by simp), hdf3', ((hF01.trans (hread.frame hrt1)).congr hd3).mono (fun p hp ↦ hp.elim (hW01' p) False.elim)
        fun p hp ↦ hp.elim False.elim id, fun p _ _ hm ↦ by rw [hd3]; exact hread.kept p (hk01 p hm), O, ?_, fun i hi ↦ ?_, hoO⟩
    · refine hpu1.of_agree (by omega) htop fun p h1 h2 ↦ ?_
      have hs : scratchRet m0 S p := by rw [hsr]; omega
      exact hag2 p (hgS p hs) (hrt.2.2.2.1 p hs)
    · have hi' : i < 16 := by simpa [Field.Inv.spillBytes] using hi
      rw [hag2 _ (fun ht ↦ ?_) (hlkA.2.2 i hi'), hag01 _ (hcS _ (hlkC i hi'))]
      · exact hlk0 i hi
      · rcases ht with ht | ⟨g, hg, ht⟩
        · exact FindProof.not_both (hct.lookups lookupL hlkm) hlkA.1 hTnw (inRange_off0 hi') ht
        · cases hg; exact hlkB i hi' ht
  -- The table is not seen: `OnceLock::initialize`.
  obtain ⟨rfl, rfl, rfl, hd2⟩ : tb' = none ∧ tb = none ∧ σ = σ2 ∧ st2.data.dmem = st1.data.dmem := by
    have hn : tb' = none := by
      cases tb' with
      | none => rfl
      | some g => exact absurd (hv0.mpr rfl) hv1
    rcases hread with ⟨hs, h, hd⟩ | ⟨-, g, hg, -⟩
    · exact ⟨hn, h ▸ hn, hs.symm, hd⟩
    · rw [hn] at hg; cases hg
  rw [hd2] at hd3
  simp only [ne_eq, hv1, not_false_eq_true, decide_true, ↓reduceIte] at hpc3
  rw [hp.label label_1_at, label_1_eq] at hpc3
  have hsm3 : ∀ p, scratchRet m0 S p → (st3.data.dmem.get? p).isSome := fun p hp ↦ by rw [hd3]; exact hsm1 p hp
  -- `b18`: the arguments saved, the call.
  set ret18 := (Host.addrOf (k + b18Offset + b18.length)).toBitVec with hret18
  refine run_blk hC (b18_in_code.trans hp.1 (List.cons_ne_nil _ _)) p18.run (hwfE _ ret18 hsm3) hfrIn (fun _ _ ↦ rfl) hpc3
    (hstkM _ ret18 e_rsp3) fun st4 hm4 hpc4 hdf4 ↦ ?_
  rw [p18_exit] at hpc4
  obtain ⟨hrsp4, hrbx4, hr144, hr154, hr134⟩ := p18_regs
  have e_rsp4 : rspOf st4.data = E - BitVec.ofNat 64 48 := by
    refine (hm4.regs _ _ hrsp4).trans ?_
    show stackBelow m0 48 + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  have hrsp4N : (rspOf st4.data).toNat = r0 - 48 := by rw [e_rsp4]; exact h48
  have hk14 : Kept st1.data.dmem st4.data.dmem := fun p hp ↦ hm4.kept (hwfE _ ret18 hsm3) p (by
    rw [Env.ofMachine_mem0, hd3]; exact hp)
  have hs14 : SameOutside st1.data.dmem st4.data.dmem (InRange (stackBelow m0 48) 8) := by
    intro q hq
    rw [← hd3]
    refine hm4.get?_mem0 (hwfE _ ret18 hsm3) fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [p18_mem, List.mem_singleton] at hw'
    subst hw'
    cases hbs
    rw [inRange_num h48 (by omega)]
    rw [h48] at h1 h2
    simp only at h1 h2
    omega
  have hk04 : Kept m0.dmem st4.data.dmem := fun p hp ↦ hk14 p (hk01 p hp)
  have hN48 : (E - BitVec.ofNat 64 48).toNat = r0 - 48 := h48
  have hs04 : SameOutside m0.dmem st4.data.dmem (InRange (E - BitVec.ofNat 64 48) 48) := by
    intro q hq
    rw [inRange_num hN48 (by omega)] at hq
    refine (hs14 q fun h ↦ hq ?_).trans (hs01 q fun h ↦ hq ?_)
    · rw [inRange_num h48 (by omega)] at h; omega
    · rw [inRange_num h40 (by omega)] at h; omega
  have hW04 : ∀ p, InRange (E - BitVec.ofNat 64 48) 48 p → scratchRet m0 S p := fun p hp ↦ by
    rw [inRange_num hN48 (by omega)] at hp; rw [hsr]; omega
  have hag04 : ∀ p, ¬ scratchRet m0 S p → st4.data.dmem.get? p = m0.dmem.get? p := fun p hp ↦ hs04 p fun h ↦ hp (hW04 p h)
  have hstk4N : (rspOf st4.data - BitVec.ofNat 64 (Init.initStack Sc)).toNat = r0 - S := by
    rw [KeccakGkr.toNat_sub_of_le (by rw [hrsp4N]; omega), hrsp4N]; omega
  have hpre4 : Init.InitPre C V Sc σ none st4.data := by
    refine ⟨RtPre.of_push (j := 48) hrt e_rsp4 hk04 hs04, hdf4.trans hdf3', by rw [hrsp4N]; omega,
      HintsConsts.of_agree hcs (fun p hp ↦ hag04 p (hcS p hp)) hT (by rw [hrsp4N]; omega) (by rw [hrsp4N]; omega)
        (by rw [hrsp4N]; omega), T.tab_keep htab hs04 fun q hq ht ↦ hTo q ht (hW04 q hq), ?_,
      ⟨hvt.1.of_agree fun i hi ↦ hag04 _ (hvS _ (inRange_off0 hi)), hvt.2⟩,
      ConstArea.of_stack hvoff hT (by rw [hrsp4N]; omega) (by rw [hrsp4N]; omega) (by rw [hrsp4N]; omega), hct, hrd⟩
    have hap : Apart (addrOf tableLabel) tableBytes (E - BitVec.ofNat 64 S) (S + 8) := htoff
    show Apart _ _ _ _
    unfold Apart at hap ⊢; rw [hstkN] at hap; rw [hstk4N]; omega
  refine fnS_then hpc4 (show C.FnS AllocAbort _ (Kraken.label! initL) _ _ from hinit σ none) hpre4
    (hstk.below (j := 48) e_rsp4 (Nat.le_refl _) hT htop) (fun st5 hpc5 hrsp5 hpost ↦ ?_) fun st5 hs ↦ .done _ (hstop _ hs)
  obtain ⟨hdf5, σ1, h, hrp, O'⟩ := hpost
  have hh04 : HoleKept m0 st4.data := holeKept_of_writes hrt hs04 hW04
  have O : TabOut C V S σ σ1 none h m0 st5.data := O'.from hrt hk04 hh04 rfl
  obtain ⟨hgS, hlkB, hoO⟩ := hblkS O.tab O.step O.fresh
  -- `b19`: the arguments back, on to `b1`.
  have hrsp5' : rspOf st5.data = E - 40#64 := by rw [hrsp5, e_rsp4]; bv_omega
  have hF05 : Frame C.rt σ σ1 (scratch m0 S) (TableMem (some h)) m0 st5.data := by
    refine ((Frame.of_writes hrt hk04 hs04 hW04).trans (Frame.of_post hrp)).mono (fun p hp ↦ ?_) fun p hp ↦ hp.elim False.elim id
    rcases hp with hp | hp
    · rw [inRange_num hN48 (by omega)] at hp; rw [hsc]; omega
    · rw [scratch_iff (by rw [hrsp4N]; omega), hrsp4N] at hp; rw [hsc]; omega
  have hsm5 : ∀ p, scratchRet m0 S p → (st5.data.dmem.get? p).isSome := fun p hp ↦
    hF05.kept_at (hsmap p hp) (hsown0 p hp) (hgS p hp)
  refine run_blk hC (b19_in_code.trans hp.1 (List.cons_ne_nil _ _)) p19.run (hwfE _ 0 hsm5) hfrIn
    (fun _ h ↦ by rw [p19_exit] at h; cases h) (by rw [hpc5, Nat.add_assoc, b18_next]) (hstkM _ 0 hrsp5') fun st6 hm6 hpc6 hdf6 ↦ ?_
  rw [p19_exit] at hpc6
  simp only [PcOk] at hpc6
  obtain ⟨hrsp6, hrdi6, hrdx6, hrsi6, hr136⟩ := p19_regs
  have hd6 : st6.data.dmem = st5.data.dmem := hm6.dmem_eq (hwfE _ 0 hsm5) p19_mem
  have hsv : ∀ r, calleeSaved r = true → reg st5.data r = reg st4.data r := fun r hr ↦ hrp.1.1 r hr
  have hpu6 : DPushed m0 st6.data.dmem := by
    refine hpu1.of_agree (by omega) htop fun p h1 h2 ↦ ?_
    have hs : scratchRet m0 S p := by rw [hsr]; omega
    rw [hd6]
    refine Eq.trans (hrp.2.2.2.1 p fun h' ↦ ?_) (hs14 p fun h ↦ by rw [inRange_num h48 (by omega)] at h; omega)
    rcases h' with h' | h' | h' | h'
    · exact hsown0 p hs h'
    · rw [scratch_iff (by rw [hrsp4N]; omega), hrsp4N] at h'; omega
    · exact hgS p hs h'
    · exact not_isNone_of_isSome (hk04 p (hsmap p hs)) h'
  refine cont st6 σ1 h ⟨by rw [hpc6, hp.label label_2_at, label_2_eq], (hm6.regs _ _ hrsp6).trans e40,
    (hm6.regs _ _ hrdi6).trans ((hsv .rbx rfl).trans ((hm4.regs _ _ hrbx4).trans (r3 .rdi (by simp)))),
    (hm6.regs _ _ hrsi6).trans ((hsv .r15 rfl).trans ((hm4.regs _ _ hr154).trans (r3 .rsi (by simp)))),
    (hm6.regs _ _ hrdx6).trans ((hsv .r14 rfl).trans ((hm4.regs _ _ hr144).trans (r3 .rdx (by simp)))),
    (hm6.regs _ _ hr136).trans ((hsv .r13 rfl).trans ((hm4.regs _ _ hr134).trans (r3 .r13 (by simp)))),
    hdf6.trans hdf5, hF05.congr hd6, fun p _ ho hm ↦ ?_, O.from hrt (fun _ h ↦ h) (fun _ _ h ↦ h) hd6, hpu6, fun i hi ↦ ?_, hoO⟩
  · rw [hd6]; exact hrp.1.2 p (fun h' ↦ h'.elim ho id) (hk04 p hm)
  · have hi' : i < 16 := by simpa [Field.Inv.spillBytes] using hi
    rw [hd6, hF05.get_eq (hlkA.2.2 i hi') (fun hs ↦ hcS _ (hlkC i hi') (by rw [hsc] at hs; rw [hsr]; omega)) (fun ht ↦ ?_)
      (by rw [hlk0 i hi]; rfl)]
    · exact hlk0 i hi
    · rcases ht with ht | ⟨g, hg, ht⟩
      · exact FindProof.not_both (hct.lookups lookupL hlkm) hlkA.1 hTnw (inRange_off0 hi') ht
      · cases hg; exact hlkB i hi' ht

end

end ProverX64V3Clmul.Hints.DlogProof
