module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverAsm.Heavy
public import ProverAsm.Runtime.OnceSlot
public import ProverX64V3Clmul.Hints.TableRun
public meta import ProverX64V3Clmul.Hints.TableRun
public import ProverX64V3Clmul.Hints.IndexNew
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.Hints.Hole
public import ProverX64V3Clmul.KeccakGkr.DropSkipBlock
public meta import ProverX64V3Clmul.KeccakGkr.DropSkipBlock
public import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowClosure0
public meta import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowClosure0

/-!
# `OnceLock<(GPow, F64)>::initialize` for `bounded_dlog`'s table (x86-64)

The outer `initialize` of `bounded_dlog::TABLE`, ingested as `ProverX64V3Clmul.Execute.HintsGPowClosure0`:

- `b0`: the read of `TABLE`'s `Once` word (at `656`) and its test; `b1`: `ret` when it is `0` (complete);
- `b2`: otherwise, 40 bytes of locals: `slot` (at `B + 32`, `B` the frame's base 48 below the entry's
  RSP) holds `TABLE`'s address, the closure's data (at `B + 24`) points to `slot`, then
  `Once::call(&word, &data, &vtable)`;
- `b3`: the locals released, `ret`.

`table_init_run` proves it under any run `C` from the two moves at the word (`TableRun`): `TABLE` is then published, in blocks
that this run or another one built. `Init/Seq.lean` has the program's own run.
-/

namespace ProverX64V3Clmul.Hints.Init

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.HintsGPowClosure0 ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr
open ProverAsm.Statement.TranscriptTier ProverAsm.Model.Hints
open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

/-- The state at entry: RSP 48 above the frame's base. -/
def eS : SState := init [56] [(.rsp, .ptr 0 48)]

/-- The state after `Once::call`: RSP 8 above the frame's base. -/
def rS : SState := init [56] [(.rsp, .ptr 0 8)]

/-- The entry's label, before the read of the word. -/
def bL : List Directive := b0.take 1

/-- The word's test, after its read. -/
def bT : List Directive := b0.drop 2

/-- The test of the `Once` word. -/
def wordNe : SBool := .not (.cmp .eq .W32 (.bin .and .W32 (.reg .rax) (.reg .rax)) (.lit 0))

end

set_option Elab.async false

sym_part qL := exec bL (init [])
sym_part qT := exec bT eS
sym_part q1 := exec b1 eS
sym_part q2 := exec b2 eS
sym_part q3 := exec b3 rS

public section

theorem b0_split : b0 = bL ++ (wordLoad ++ bT) := by decide +kernel
theorem b0_len : bL.length = 1 ∧ wordLoad.length = 1 ∧ 2 + bT.length = b0.length := by decide +kernel

theorem qL_exit : qL.exit = .fall := by decide +kernel
theorem qL_mem : qL.out.mem = [] := by decide +kernel
theorem qL_regs : ∀ r ∈ allRegs, qL.out.reg r = some (.reg r) := by decide +kernel

theorem qT_exit : qT.exit = .cond wordNe label_1 := by decide +kernel
theorem qT_mem : qT.out.mem = [] := by decide +kernel
theorem qT_regs : ∀ r ∈ allRegs, r ≠ .rsp → qT.out.reg r = some (.reg r) := by decide +kernel
theorem qT_rsp : qT.out.reg .rsp = some (.ptr 0 48) := by decide +kernel

theorem q1_exit : q1.exit = .ret (.load 0 48 8) := by decide +kernel
theorem q1_mem : q1.out.mem = [] := by decide +kernel
theorem q1_keeps : keeps eS q1.out = true := by decide +kernel
theorem q1_rsp : q1.out.reg .rsp = some (.ptr 0 56) := by decide +kernel

theorem q2_exit : q2.exit = .call ProverAsm.Runtime.onceCallLabel := by decide +kernel
theorem q2_mem : q2.out.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 24, 8, .ptr 0 32⟩, ⟨0, 40, 8, .ptr 0 23⟩,
    ⟨0, 32, 8, .label tableLabel⟩] := by decide +kernel
theorem q2_keeps : keeps eS q2.out = true := by decide +kernel
theorem q2_regs : q2.out.reg .rsp = some (.ptr 0 0) ∧
    q2.out.reg .rdi = some (.bin .add .W64 (.label tableLabel) (.lit 656)) ∧
    q2.out.reg .rsi = some (.ptr 0 24) ∧ q2.out.reg .rdx = some (.label vtableLabel) := by
  decide +kernel

theorem q3_exit : q3.exit = .ret (.load 0 48 8) := by decide +kernel
theorem q3_mem : q3.out.mem = [] := by decide +kernel
theorem q3_keeps : keeps rS q3.out = true := by decide +kernel
theorem q3_rsp : q3.out.reg .rsp = some (.ptr 0 56) := by decide +kernel

theorem entry_eq : entryOffset = b0Offset := by decide +kernel
theorem label_1_eq : label_1Offset = b2Offset := by decide +kernel

/-- The test of the word `v` in EAX. -/
theorem wordNe_eval [Kraken.Labels] {env : Env} {v : Nat} (h : env.regs .rax = BitVec.ofNat 64 v) (hv : v < 2 ^ 32) :
    wordNe.eval env = decide (v ≠ 0) := by
  simp only [wordNe, SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low, ext, Width.bits, h]
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth,
    BitVec.toNat_and, BitVec.toNat_ofNat, Nat.and_self]
  omega

end

@[expose] public section

variable [Kraken.Labels]

/-- The stack of `OnceLock::initialize` with its frame, for the closure with `S` bytes below its frame. -/
abbrev initStack (S : Nat) : Nat := onceStack S + initFrame

/-- **At `OnceLock::initialize`'s entry** under the run `C`. -/
structure InitPre (C : RunCfg) (V : TableView) (S : Nat) (σ : RtState) (tb : Option GPowHdr) (m : MachineData) : Prop where
  rt : RtPre C.rt (initStack S) σ m
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8
  consts : HintsConsts σ m (initStack S)
  tab : TabAt V σ m.dmem tb
  tabOff : TableOffStack m (initStack S)
  vt : VtableAt m.dmem
  vtOff : VtableOffStack σ m (initStack S)
  off : ConstsOffTable
  rd : ∀ q, ConstByte q ∨ InRange (addrOf vtableLabel + 32#64) 8 q → ∀ d, C.Rd d q

/-- **`OnceLock::initialize` for `TABLE` under the run `C`.** -/
def InitIn [Host] (C : RunCfg) (V : TableView) (S : Nat) : Prop :=
  ∀ σ tb, C.FnS AllocAbort (initStack S) (Kraken.label! tableInitLabel) (InitPre C V S σ tb)
    (fun m m' ↦ m'.df = false ∧ ∃ σ' h, RtPost C.rt (initStack S) σ σ' (TableMem (some h)) m m' ∧
      TabOut C V (initStack S) σ σ' tb h m m')

end

public section

/-- A run from `st`, given from its data at the address `st` is at. -/
theorem eventually_at {tr : MachineState → (MachineState → Prop) → Prop} {P : MachineState → Prop} {st : MachineState} {pc : Int64}
    (hpc : st.pc = pc) (h : Eventually tr P ⟨st.data, pc⟩) : Eventually tr P st := by
  obtain ⟨d, q⟩ := st
  subst hpc
  exact h

variable [Host] {C : RunCfg} {V : TableView} {k S : Nat}

/-- **`OnceLock::initialize` for `TABLE` under the run `C`**, given the moves at the word (`TableRun`) and the closure's run. -/
theorem table_init_run (hC : C.Ok) (hp : Placed code k) (T : TableRun C V S)
    (hcl : ∀ C' : RunCfg, C'.OkW → C'.rt.budget = C.rt.budget → ClosureIn C' S) : InitIn C V S := by
  intro σ tb m0 H hstk
  obtain ⟨hrt, hdf, h16, hcs, htab, hoff, hvt, hvoff, hct, hrd⟩ := id H
  set N := initStack S with hNdef
  have hN : N = S + 1536 := rfl
  have hN0 : onceStack S = S + 1488 := rfl
  obtain ⟨hT, htop, -⟩ := id hrt.1
  set r0 := (rspOf m0).toNat with hr0
  set B := stackBelow m0 48 with hBdef
  have hB : B.toNat = r0 - 48 := stackBelow_toNat (by omega)
  have hsk48 : StackOk m0 48 := StackOk.mono hrt.1 (by omega)
  have hsr : ∀ p, scratchRet m0 N p ↔ r0 - N ≤ p.toNat ∧ p.toNat < r0 + 8 := fun p ↦ scratchRet_iff hT htop
  have hsc : ∀ p, scratch m0 N p ↔ r0 - N ≤ p.toNat ∧ p.toNat < r0 := fun p ↦ scratch_iff hT
  have hstkN : (rspOf m0 - BitVec.ofNat 64 N).toNat = r0 - N := KeccakGkr.toNat_sub_of_le hT
  have hsmap : ∀ p, scratchRet m0 N p → (m0.dmem.get? p).isSome := fun p hp ↦ stackOk_mapped hrt.1 hp
  have hsown : ∀ p, scratchRet m0 N p → ¬ σ.own p := hrt.2.2.2.1
  have hTnw := htab.1.1
  have hTS : ∀ p, InRange (addrOf tableLabel) tableBytes p → ¬ scratchRet m0 N p := fun p hin hs ↦ by
    have hap : Apart _ _ _ _ := hoff
    unfold Apart at hap; unfold NoWrap at hTnw
    rw [hstkN] at hap
    rw [inRange_num rfl hTnw] at hin; rw [hsr] at hs
    omega
  have hB56 : ∀ p, InRange B 56 p ↔ r0 - 48 ≤ p.toNat ∧ p.toNat < r0 + 8 := fun p ↦ by
    rw [inRange_num hB (by omega)]; omega
  have hBs : ∀ p, InRange B 56 p → scratchRet m0 N p := fun p hp ↦ by rw [hB56] at hp; rw [hsr]; omega
  have hfrIn : ∀ {d : DataMem}, C.HasAll d [] [(B, 48 + 8)] := .cons (.of_mine fun i hi ↦
    hC.stk_mine (hstk _ (hBs _ (inRange_off0 hi)))) .nil
  have hwf : ∀ (d : MachineData) (ret : BitVec 64), Kept m0.dmem d.dmem →
      (Env.ofMachine d [(B, 48 + 8)] (fun _ ↦ 0) ret).WF := fun d ret hk ↦
    Env.wf_of ⟨⟨fun i hi ↦ hk _ (hsmap _ (hBs _ (inRange_off0 hi))), frame_noWrap hsk48⟩, trivial⟩
      (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
  have e48 : rspOf m0 = B + BitVec.ofInt 64 48 := by
    show _ = stackBelow m0 48 + BitVec.ofInt 64 48
    unfold stackBelow
    rw [show BitVec.ofInt 64 48 = 48#64 by decide]
    bv_omega
  have hme : ∀ (d : MachineData) (ret : BitVec 64), rspOf d = rspOf m0 → Match (Env.ofMachine d [(B, 48 + 8)] (fun _ ↦ 0) ret) eS d :=
    fun d ret hr ↦ match_ofMachine ⟨rfl, trivial⟩ ⟨hr.trans e48, trivial⟩ trivial trivial trivial
  -- `b0`: the label, the read of the word, its test.
  rw [show tableInitLabel = entryLabel from rfl, hp.label entry_at, entry_eq]
  have hk0 : b0.IsInfixAt Host.prog (k + b0Offset) := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  rw [b0_split] at hk0
  obtain ⟨hkL, hk0'⟩ := hk0.append
  obtain ⟨hkW, hkT⟩ := hk0'.append
  rw [b0_len.1] at hkW hkT
  rw [b0_len.2.1] at hkT
  refine run_blk hC hkL qL.run (env := Env.ofMachine m0 [] (fun _ ↦ 0) 0) (Env.wf_of trivial .nil) .nil
    (fun _ h ↦ by rw [qL_exit] at h; cases h) rfl (match_ofMachine trivial trivial trivial trivial trivial) fun st1 hm1 hpc1 hdf1 ↦ ?_
  rw [qL_exit, b0_len.1] at hpc1
  have hd1 : st1.data.dmem = m0.dmem := hm1.dmem_eq (Env.wf_of trivial .nil) qL_mem
  have e1 : ∀ r, reg st1.data r = reg m0 r := fun r ↦ hm1.regs _ _ (qL_regs r (mem_allRegs r))
  refine T.word_read hC hkW hpc1 (by rw [hd1]; exact ⟨hrt.2.1, hrt.2.2.1, hrt.2.2.2.2.1⟩) (by rw [hd1]; exact htab)
    fun st2 σ2 v tb' W hv hv0 htab2 hread ↦ ?_
  rw [hd1] at hread
  have e2 : ∀ r, r ≠ .rax → reg st2.data r = reg m0 r := fun r hr ↦ (W.regs r hr).trans (e1 r)
  have hF := hread.frame hrt
  have hag2 : ∀ p, scratchRet m0 N p → st2.data.dmem.get? p = m0.dmem.get? p := fun p hp ↦
    hread.get_eq (fun h ↦ hTS p h hp) (hsown p hp) (hsmap p hp)
  refine run_blk hC hkT qT.run (hwf _ 0 hread.kept) hfrIn (fun _ h ↦ by rw [qT_exit] at h; cases h) W.pc
    (hme _ 0 (e2 .rsp (by decide))) fun st3 hm3 hpc3 hdf3 ↦ ?_
  have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq (hwf _ 0 hread.kept) qT_mem
  have e3 : ∀ r, r ≠ .rax → reg st3.data r = reg m0 r := fun r hr ↦ by
    refine Eq.trans ?_ (e2 r hr)
    by_cases hs : r = .rsp
    · subst hs; exact (hm3.regs _ _ qT_rsp).trans (e48.symm.trans (e2 .rsp (by decide)).symm)
    · exact hm3.regs _ _ (qT_regs r (mem_allRegs r) hs)
  have hdf3' : st3.data.df = false := hdf3.trans (W.df.trans (hdf1.trans hdf))
  rw [qT_exit] at hpc3
  simp only [PcOk] at hpc3
  rw [wordNe_eval (v := v) W.rax hv] at hpc3
  have hwf3 : ∀ ret, (Env.ofMachine st3.data [(B, 48 + 8)] (fun _ ↦ 0) ret).WF := fun ret ↦ hwf _ ret (by rw [hd3]; exact hread.kept)
  by_cases hv1 : v = 0
  · -- The table is published: `ret`.
    obtain ⟨h, rfl⟩ := Option.isSome_iff_exists.mp (hv0.mp hv1)
    simp only [hv1, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc3
    rw [show k + b0Offset + 1 + 1 + bT.length = k + b1Offset by have := b0_len.2.2; have := b0_next; omega] at hpc3
    refine run_blk hC (b1_in_code.trans hp.1 (List.cons_ne_nil _ _)) q1.run (hwf3 0) hfrIn
      (fun _ h ↦ by rw [q1_exit] at h; cases h) hpc3 (hme _ 0 (e3 .rsp (by decide))) fun st4 hm4 hpc4 hdf4 ↦ .done _ (.inl ?_)
    rw [q1_exit] at hpc4
    have hd4 : st4.data.dmem = st2.data.dmem := (hm4.dmem_eq (hwf3 0) q1_mem).trans hd3
    have hsv4 := (hme st3.data 0 (e3 .rsp (by decide))).saved hm4 (hwf3 0) rfl q1_keeps
    refine ⟨?_, ?_, hdf4.trans hdf3', σ2, h, IndexNewProof.rtPost_of_frame (fun r hr ↦ (hsv4.1 r hr).trans
        (e3 r (by rintro rfl; cases hr))) (hF.congr hd4) (fun _ h ↦ h.elim) (fun p _ _ hm ↦ by rw [hd4]; exact hread.kept p hm),
      (hread.congr hd4).out T hrt (by rw [hd4]; exact htab2)⟩
    · rw [hpc4]
      exact load_ret (F := 48) (rest := []) hsk48 fun i hi ↦ by
        rw [hd3]; exact hag2 _ (by rw [hsr, toNat_add_of_lt (by omega)]; omega)
    · show st4.data.regs.get64 .rsp = _
      rw [hm4.regs .rsp _ q1_rsp]
      exact frame_rsp (m := st3.data) (rest := []) 48 8
  -- The table is not seen: `Once::call`.
  obtain ⟨rfl, rfl, rfl, hd2⟩ : tb' = none ∧ tb = none ∧ σ = σ2 ∧ st2.data.dmem = m0.dmem := by
    have hn : tb' = none := by
      cases tb' with
      | none => rfl
      | some g => exact absurd (hv0.mpr rfl) hv1
    rcases hread with ⟨hs, h, hd⟩ | ⟨-, g, hg, -⟩
    · exact ⟨hn, h ▸ hn, hs.symm, hd⟩
    · rw [hn] at hg; cases hg
  simp only [ne_eq, hv1, not_false_eq_true, decide_true, ↓reduceIte] at hpc3
  rw [hp.label label_1_at, label_1_eq] at hpc3
  rw [hd2] at hd3
  set retv := (Host.addrOf (k + b2Offset + b2.length)).toBitVec
  refine run_blk hC (b2_in_code.trans hp.1 (List.cons_ne_nil _ _)) q2.run (hwf3 retv) hfrIn (fun _ _ ↦ rfl) hpc3
    (hme _ retv (e3 .rsp (by decide))) fun st4 hm4 hpc4 hdf4 ↦ ?_
  rw [q2_exit] at hpc4
  simp only [PcOk] at hpc4
  obtain ⟨hrsp4, hrdi4, hrsi4, hrdx4⟩ := q2_regs
  have hsv4 := (hme st3.data retv (e3 .rsp (by decide))).saved hm4 (hwf3 retv) rfl q2_keeps
  have e_rsp : rspOf st4.data = B := (hm4.regs _ _ hrsp4).trans (by
    show B + BitVec.ofInt 64 0 = B; rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero])
  have hk04 : Kept m0.dmem st4.data.dmem := fun p hp ↦ hm4.kept (hwf3 retv) p (by
    rw [Env.ofMachine_mem0, hd3]; exact hp)
  have hs04 : SameOutside m0.dmem st4.data.dmem (InRange B 48) := by
    intro q hq
    rw [← hd3]
    refine hm4.get?_mem0 (hwf3 retv) fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [q2_mem] at hw'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    have hwr : w.r = 0 ∧ w.off + w.n ≤ 48 := by rcases hw' with rfl | rfl | rfl | rfl <;> simp
    rw [hwr.1] at hbs
    cases hbs
    rw [inRange_num hB (by omega)]
    rw [hB] at h1 h2
    omega
  have hB48 : ∀ p, InRange B 48 p → scratchRet m0 N p := fun p hp ↦ by
    rw [inRange_num hB (by omega)] at hp; rw [hsr]; omega
  have hag4 : ∀ p, ¬ scratchRet m0 N p → st4.data.dmem.get? p = m0.dmem.get? p := fun p hp ↦ hs04 p fun h ↦ hp (hB48 p h)
  have hrsp4N : (rspOf st4.data).toNat = r0 - 48 := by rw [e_rsp, hB]
  have hcS : ∀ p, ConstByte p → ¬ scratchRet m0 N p := by
    have key : ∀ (a : BitVec 64) (n : Nat), ConstArea σ m0 N a n → ∀ p, InRange a n p → ¬ scratchRet m0 N p := by
      rintro a n ⟨hnw, hap, -⟩ p hin hs
      unfold Apart at hap; unfold NoWrap at hnw
      rw [hstkN] at hap
      rw [inRange_num rfl hnw] at hin; rw [hsr] at hs
      omega
    rintro p (⟨l, hl, hin⟩ | hin | hin)
    · exact key _ _ (hcs.1 l hl).2.2 p hin
    · exact key _ _ hcs.2.2 p hin
    · exact key _ _ hcs.2.1.2.1.2 p hin
  have hvS : ∀ p, InRange (addrOf vtableLabel + 32#64) 8 p → ¬ scratchRet m0 N p := fun p hin hs ↦ by
    obtain ⟨hnw, hap, -⟩ := hvoff
    unfold Apart at hap; unfold NoWrap at hnw
    rw [hstkN] at hap
    rw [inRange_num rfl hnw] at hin; rw [hsr] at hs
    omega
  have hrt4 : RtPre C.rt (onceStack S) σ st4.data := RtPre.of_push (j := 48) hrt e_rsp hk04 hs04
  have hstk4 : (rspOf st4.data - BitVec.ofNat 64 (onceStack S)).toNat = r0 - N := by
    rw [KeccakGkr.toNat_sub_of_le (by rw [hrsp4N]; omega), hrsp4N]; omega
  have hsite : OnceSite C V S σ st4.data := by
    refine ⟨hrt4, hdf4.trans hdf3', by rw [hrsp4N]; omega,
      T.tab_keep htab hs04 fun q hq h ↦ h.elim (fun h ↦ hTS q h (hB48 q hq))
        fun ⟨_, h, _⟩ ↦ (by cases h), (hm4.regs _ _ hrdi4).trans rfl, ?_, (hm4.regs _ _ hrdx4).trans rfl, ?_, ?_,
      by rw [hrsp4N]; omega, fun q hq ↦ ?_, fun l hl i hi hin ↦ ?_,
      HintsConsts.of_agree hcs (fun p hp ↦ hag4 p (hcS p hp)) hT (by rw [hrsp4N]; omega) (by rw [hrsp4N]; omega)
        (by rw [hrsp4N]; omega), fun q hq hin ↦ hcS q hq (hBs q (e_rsp ▸ hin)), ?_,
      ⟨hvt.1.of_agree fun i hi ↦ hag4 _ (hvS _ (inRange_off0 hi)), hvt.2⟩,
      ConstArea.of_stack hvoff hT (by rw [hrsp4N]; omega) (by rw [hrsp4N]; omega) (by rw [hrsp4N]; omega), hct, hrd⟩
    · rw [e_rsp]
      refine (hm4.regs _ _ hrsi4).trans ?_
      show B + BitVec.ofInt 64 24 = _
      rw [show BitVec.ofInt 64 24 = 24#64 by decide]
    · rw [e_rsp]
      have := hm4.bytesAt_write (r := 0) rfl (o := 24) (n := 8) (by decide) (v := .ptr 0 32) (by rw [q2_mem]; decide)
      refine wordAt_of_kword ?_
      rw [show (Sym.ptr 0 32).eval (Env.ofMachine st3.data [(B, 48 + 8)] (fun _ ↦ 0) retv) = B + 32#64 by
        show B + BitVec.ofInt 64 32 = _; rw [show BitVec.ofInt 64 32 = 32#64 by decide]] at this
      exact this
    · rw [e_rsp]
      exact wordAt_of_kword (hm4.bytesAt_write (r := 0) rfl (o := 32) (n := 8) (by decide) (v := .label tableLabel)
        (by rw [q2_mem]; decide))
    · rw [e_rsp] at hq
      have hs := hBs q hq
      exact ⟨hsown q hs, hk04 q (hsmap q hs), hC.stk_mine (hstk q hs)⟩
    · rw [e_rsp] at hin
      exact hrt.2.2.2.2.2 l hl i hi (hBs _ hin)
    · have hap : Apart _ _ _ _ := hoff
      unfold Apart at hap ⊢
      rw [hstkN] at hap; rw [hstk4]; omega
  refine eventually_at hpc4.1 (Eventually.bindR (T.call hcl hsite (hstk.below (j := 48) e_rsp (by omega) hT htop)) fun st5 h5 ↦ ?_)
  rcases h5 with ⟨hpc5, hrsp5, σ', h, O⟩ | hstop
  swap
  · exact .done _ (.inr hstop)
  -- The run's effect from the entry.
  have hslN : (B + 32#64).toNat = r0 - 16 := by
    rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, toNat_add_of_lt (by rw [hB]; omega), hB]; omega
  have hsl : ∀ p, InRange (B + 32#64) 8 p → scratch m0 N p := fun p hp ↦ by
    rw [inRange_num hslN (by omega)] at hp; rw [hsc]; omega
  have hret : ∀ p, scratch m0 N p → scratchRet m0 N p := fun p hp ↦ by rw [hsc] at hp; rw [hsr]; omega
  have O' := O.rt; have Os := O.slot
  rw [e_rsp] at O' Os
  have hF05 : Frame C.rt σ σ' (scratch m0 N) (TableMem (some h)) m0 st5.data := by
    refine frame_shift ((Frame.of_writes hrt hk04 hs04 hB48).trans (Frame.of_post O')) (fun p hp ↦ ?_) fun p hp ↦ ?_
    · rcases hp with hp | hp
      · rw [inRange_num hB (by omega)] at hp; rw [hsc]; omega
      · rw [scratch_iff (by rw [hrsp4N]; omega), hrsp4N] at hp; rw [hsc]; omega
    · rcases hp with hp | hp | hp
      · exact hp.elim
      · exact .inl ⟨Os p ⟨_, List.mem_singleton_self _, hp⟩, hsl p hp, fun hm ↦ O'.1.2 p (fun h' ↦ h'.elim (hsown p (hret p (hsl p hp))) id)
          (hk04 p hm)⟩
      · exact .inr hp
  have hfr0 : ∀ q, InRegions (h.blocks babyTable) q → σ.own q ∨ (m0.dmem.get? q).isNone := fun q hq ↦
    (O.fresh q hq).imp_right (isNone_of_kept hk04)
  have hgS : ∀ p, scratchRet m0 N p → ¬ TableMem (some h) p := by
    rintro p hs (ht | ⟨g, hg, ht⟩)
    · exact hTS p ht hs
    · cases hg
      exact (hfr0 p ht).elim (hsown p hs) (not_isNone_of_isSome (hsmap p hs))
  -- `b3`: the locals released, `ret`.
  have hrsp5' : rspOf st5.data = B + BitVec.ofInt 64 8 := by
    rw [hrsp5, e_rsp, show BitVec.ofInt 64 8 = 8#64 by decide]
  have hwf5 : (Env.ofMachine st5.data [(B, 48 + 8)] (fun _ ↦ 0) 0).WF := Env.wf_of ⟨⟨fun i hi ↦
    have hs := hBs _ (inRange_off0 hi)
    hF05.kept_at (hsmap _ hs) (hsown _ hs) (hgS _ hs), frame_noWrap hsk48⟩, trivial⟩ (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
  have hm5 : Match (Env.ofMachine st5.data [(B, 48 + 8)] (fun _ ↦ 0) 0) rS st5.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp5', trivial⟩ trivial trivial trivial
  refine run_blk hC (b3_in_code.trans hp.1 (List.cons_ne_nil _ _)) q3.run hwf5 hfrIn (fun _ h ↦ by rw [q3_exit] at h; cases h)
    (by rw [hpc5]; exact hpc4.2.trans (by rw [Nat.add_assoc, b2_next])) hm5 fun st6 hm6 hpc6 hdf6 ↦ .done _ (.inl ?_)
  rw [q3_exit] at hpc6
  have hd6 : st6.data.dmem = st5.data.dmem := hm6.dmem_eq hwf5 q3_mem
  have hsv6 := hm5.saved hm6 hwf5 rfl q3_keeps
  refine ⟨?_, ?_, hdf6.trans O.df, σ', h,
    IndexNewProof.rtPost_of_frame (fun r hr ↦ (hsv6.1 r hr).trans ((O'.1.1 r hr).trans ((hsv4.1 r hr).trans
      (e3 r (by rintro rfl; cases hr))))) (hF05.congr hd6) (fun _ h ↦ .inl h) (fun p hp ho hm ↦ ?_),
    ⟨(by rw [hd6]; exact O.tab), (fun h ↦ by cases h), O.swap, ?_, fun _ ↦ hfr0, fun p hp hn ↦ by
      rw [hd6]; exact ((holeKept_of_writes hrt hs04 hB48).trans O.hole) p hp hn⟩⟩
  · rw [hpc6]
    exact load_ret (F := 48) (rest := []) hsk48 fun i hi ↦ by
      have hs : scratchRet m0 N (rspOf m0 + BitVec.ofNat 64 i) := by rw [hsr, toNat_add_of_lt (by omega)]; omega
      exact hF05.get_eq (hsown _ hs) (fun h ↦ by rw [hsc, toNat_add_of_lt (by omega)] at h; omega) (hgS _ hs) (hsmap _ hs)
  · show st6.data.regs.get64 .rsp = _
    rw [hm6.regs .rsp _ q3_rsp]
    exact frame_rsp (m := st5.data) (rest := []) 48 8
  · rw [hd6]
    exact O'.1.2 p (fun h' ↦ h'.elim ho id) (hk04 p hm)
  · intro b hb
    obtain ⟨hmap, hnw, hall⟩ := O.handed b hb
    refine ⟨by rw [hd6]; exact hmap, hnw, fun i hi ↦ ?_⟩
    obtain ⟨h1, h2, -⟩ := hall i hi
    have h1' : σ.own (b.1 + BitVec.ofNat 64 i) ∨ (m0.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone := by
      rcases h1 with h | h | h
      · exact .inl h
      · exact .inr (isNone_of_kept hk04 h)
      · exact h.elim
    exact ⟨h1'.elim .inl fun h ↦ .inr (.inl h), h2, fun hs ↦ h1'.elim (hsown _ hs) (not_isNone_of_isSome (hsmap _ hs))⟩

end

#guard_axioms ProverX64V3Clmul.Hints.Init.table_init_run

end ProverX64V3Clmul.Hints.Init
