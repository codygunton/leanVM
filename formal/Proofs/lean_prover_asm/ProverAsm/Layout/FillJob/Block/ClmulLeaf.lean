module

public import ProverAsm.Layout.FillJob.Block.Site
public import ProverAsm.Bus.X64.LayoutTables.Kit
public import ProverAsm.Bus.X64.LayoutTables.Clmul.Exit

/-!
# The fills' block closures: a leaf at `clmul`'s call

A block closure's `FillCtx::g_at` past `TABLES[0]` multiplies `TABLES[0][x mod 2^16]` by `TABLES[1][x / 2^16]` with
`verifier::field::clmul`, entered at the frame's base (the callees' return slot, `fsz = 8`), under its contract for
the
block's steps (`Blk.Clmul`, `ClmulSpecR`).

- `stackOk_below`, `stack_in`: a callee's stack at the frame's base is among the block's;
- `stack_call`: a call within its stack from a cut of a trampoline's shape;
- `clmul_call`: a leaf at `clmul`'s call from a cut of a trampoline's shape: the facts after it get every cut's
  (`Com`),
  the buffer and the bytes the claims read as at the cut;
- `keep_after`, `buf_after`: what a call that leaves the frame alone keeps.
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)
open ProverAsm.Bus.X64.LayoutTables (ClmulPre ClmulPost clmulLabel tablesAt_below)
open ProverAsm.Bus.X64.LayoutTables.Clmul (ClmulSpecR)

@[expose] public section

/-! ## `clmul`'s constants and precondition -/

/-- `clmul`'s constants, as the bus's and the fills' statements list them. -/
theorem clmulRodata_eq : ProverAsm.Statement.Bus.clmulRodata = ProverAsm.Statement.Build.X64.clmulTables := by
  decide +kernel

/-- `clmul`'s tables are among the fills' tables. -/
theorem clmulRodata_sub : ∀ t ∈ ProverAsm.Statement.Bus.clmulRodata,
    t ∈ ProverAsm.Statement.Build.X64.tableFillTables ++ ProverAsm.Statement.Build.X64.unwrittenCellTables ++
      ProverAsm.Statement.Keccak.keccakFTables := fun t ht => by
  rw [clmulRodata_eq] at ht
  exact List.mem_append_left _ (List.mem_append_left _ (by
    unfold ProverAsm.Statement.Build.X64.tableFillTables
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ht)))))

section
variable [Kraken.Labels] {kind : ProverAsm.Model.Witness.Tables.TableKind} {y : FillEnv}

/-- A byte of `clmul`'s tables is one of the fills' read-only data. -/
theorem clmul_rodata {p : BitVec 64} (h : InRegions
    (ProverAsm.Statement.tableRegions ProverAsm.Statement.Bus.clmulRodata) p) :
    InRegions (fillEnvRegions kind y ++ fillRodata) p := by
  obtain ⟨r, hr, hin⟩ := h
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  exact ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, clmulRodata_sub t ht, rfl⟩)),
    hin⟩

end

section
variable [Host] {S Sc : Nat} {m0 : MachineData}

omit [Host] in
/-- **A callee's stack** at `d1`, entered at the frame's base with `Sc + 8 ≤ S` bytes of stack: among the block's
(kept mapped). -/
theorem stackOk_below {d1 : MachineData} (hstk : StackOk m0 S) (hSc : Sc + 8 ≤ S)
    (hrsp : rspOf d1 = Fragment.fragBase m0) (hk : Kept m0.dmem d1.dmem) : StackOk d1 Sc := by
  have hstk0 := hstk
  obtain ⟨hS0, hS1, hmapS⟩ := hstk
  have hfb := Fragment.fragBase_toNat (m := m0) (by omega)
  have hsub := Fragment.sub_toNat (x := rspOf m0) hS0
  have hsub1 : (rspOf d1 - BitVec.ofNat 64 Sc).toNat = (rspOf m0).toNat - 8 - Sc := by
    rw [Fragment.sub_toNat (by rw [hrsp, hfb]; omega), hrsp, hfb]
  refine ⟨by rw [hrsp, hfb]; omega, by rw [hrsp, hfb]; omega, fun i hi ↦ ?_⟩
  have hin : scratchRet d1 Sc (rspOf d1 - BitVec.ofNat 64 Sc + BitVec.ofNat 64 i) := by
    unfold scratchRet
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsub1]; omega), hsub1,
      toNat_add_ofNat _ _ (by rw [hsub1]; omega), hsub1]
    omega
  obtain ⟨j, hj, he⟩ := Fragment.off_of_inRange (by unfold NoWrap; rw [hsub]; omega)
    (scratchRet_below hrsp hSc hstk0 hin)
  rw [he]
  exact hk _ (hmapS j hj)

end

/-- **`clmul`'s contract for the block's steps**, with `Sc` bytes of stack. -/
abbrev Blk.Clmul [Host] (sh : Shape) (B : Blk) (Sc : Nat) : Prop := ClmulSpecR (B.tr sh) (B.Rd sh) (B.Wr sh) Sc

/-! ## The call -/

section
variable [Host] {sh : Shape} {k : Nat} {B : Blk} {A Bc : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState} {Sc : Nat}

omit [Host] in
/-- **A frame byte** (`o` from RSP at the start, below the frame's size). -/
theorem inFrame_off {o : Nat} (ho : o < sh.frameSize) :
    Block.InFrameB B.m0 sh.frameSize (rspOf B.m0 + BitVec.ofNat 64 o) := by
  rw [show o = o + 8 - 8 by omega, ← Fragment.fragBase_add B.m0 (by omega)]
  exact inRange_off _ (by omega)

omit [Host] in
/-- **The frame's live slots after a call** that leaves the frame region alone. -/
theorem keep_after {d1 d2 : MachineData}
    (hfr : ∀ q, Block.InFrameB B.m0 sh.frameSize q → d2.dmem.get? q = d1.dmem.get? q)
    (hkeep : ∀ o ∈ sh.keep, ∀ i < o.2, d1.dmem.get? (rspOf B.m0 + BitVec.ofNat 64 (o.1 + i)) =
      B.m0.dmem.get? (rspOf B.m0 + BitVec.ofNat 64 (o.1 + i))) :
    ∀ o ∈ sh.keep, ∀ i < o.2, d2.dmem.get? (rspOf B.m0 + BitVec.ofNat 64 (o.1 + i)) =
      B.m0.dmem.get? (rspOf B.m0 + BitVec.ofNat 64 (o.1 + i)) := fun o ho i hi => by
  have ho' := sh.keep_le o ho
  exact (hfr _ (inFrame_off (by omega))).trans (hkeep o ho i hi)

omit [Host] in
/-- **The buffer after a call** that leaves the frame region alone. -/
theorem buf_after {d1 d2 : MachineData}
    (hfr : ∀ q, Block.InFrameB B.m0 sh.frameSize q → d2.dmem.get? q = d1.dmem.get? q)
    {buf : ProverAsm.Model.Witness.Tables.Buf sh.kind.nCommittedColumns}
    (hbuf : BufAt d1.dmem (B.bufA sh) buf) : BufAt d2.dmem (B.bufA sh) buf := fun c hc => by
  refine ksAt_agree (hbuf c hc) fun j hj => ?_
  rw [Vector.length_toList] at hj
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  have hbl := sh.buf_le
  have hc1 : c + 1 ≤ sh.kind.nCommittedColumns := hc
  exact hfr _ (inFrame_off (by simp only [ProverAsm.Model.Witness.Tables.runRows] at hj hbl ⊢; omega))

/-- **A call within its stack**, entered at the frame's base with `Sc + 8 ≤ S` bytes of stack, from a cut `A` of the
shape to the cut `Bc` after it (adding no region): memory changes only on the callee's stack. -/
theorem stack_call {l : Label} {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (hcl : SpecR (B.tr sh) (Kraken.Labels.label! l) Pc Qc)
    (hQ : ∀ d d', Qc d d' → Saved d d' ∧ SameOutside d.dmem d'.dmem (scratch d Sc) ∧ d'.df = d.df)
    (hSc : Sc + 8 ≤ B.S) (hpre : B.Pre sh)
    (hc : sh.IsCut A = true) (hc' : sh.IsCut Bc = true)
    (hA : At2 k B.m0 8 (B.Out sh) (fun _ _ => False) A P g st)
    (hcom : Com sh B st.data)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {buf : Bool} (hf : sh.frameOk buf Sy = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hi : Bc.i = i) {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {p : Nat} (hok : callOk2 σ res [] A Bc p Sy (dirtyAll sh.fs) [] [] = true) (hp : Bc.rs.length ≤ p)
    (hPc : rspOf st1.data = Fragment.fragBase B.m0 → Com sh B st1.data → Pc st1.data)
    (h17 : ∀ d, Cfg.gC σ res [] (A.envAt k g st.data) d 17 = g 17)
    (hal : ∀ st2 : MachineState, ∀ q ∈ Bc.aliases,
      q.1.eval (Bc.envAt k (Cfg.gC σ res [] (A.envAt k g st.data) st2.data) st2.data) =
        (Bc.envAt k (Cfg.gC σ res [] (A.envAt k g st.data) st2.data) st2.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ st2 : MachineState, ∀ q ∈ Bc.bounds,
      (q.1.eval (Bc.envAt k (Cfg.gC σ res [] (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2)
    (hP : ∀ st2 : MachineState, Qc st1.data st2.data → Com sh B st2.data →
      (∀ {bf : ProverAsm.Model.Witness.Tables.Buf sh.kind.nCommittedColumns},
        BufAt st1.data.dmem (B.bufA sh) bf → BufAt st2.data.dmem (B.bufA sh) bf) →
      P' (Cfg.gC σ res [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (B.tr sh) (fun st2 =>
      At2 k B.m0 8 (B.Out sh) (fun _ _ => False) Bc P'
        (Cfg.gC σ res [] (A.envAt k g st.data) st2.data) st2) st1 := by
  have hcom1 : Com sh B st1.data := com_leaf hpre hc hA hcom hm hf
  have hstk : StackOk B.m0 B.S := hpre.2.2.2.2.1
  have hnw : NoWrap (rspOf B.m0) sh.frameSize := hpre.2.2.2.2.2.2.2.2.1
  have hrsp1 : rspOf st1.data = Fragment.fragBase B.m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (frame_region hc hA st.data)]
    exact BitVec.add_zero _
  have hPc := hPc hrsp1 hcom1
  obtain ⟨hdf1, hmem1, hkeep1⟩ := hcom1
  have hsc : ∀ q, scratch st1.data Sc q → scratch B.m0 B.S q ∧ ¬ InFrameB B.m0 sh.frameSize q :=
    fun q h => scratch_below hrsp1 hSc hstk.1 hnw h
  refine At2.callR hA hm hpc hcl hPc hi hok (Rc := scratch st1.data Sc) fun st2 hq => ?_
  obtain ⟨⟨hk0, hk12⟩, hso, hdf2⟩ := hQ _ _ hq
  have hfr : ∀ q, InFrameB B.m0 sh.frameSize q → st2.data.dmem.get? q = st1.data.dmem.get? q :=
    fun q hq => hso q fun h => (hsc q h).2 hq
  have hcom2 : Com sh B st2.data := ⟨hdf2.trans hdf1,
    fun q hq => (hso q fun h => hq (.inl (hsc q h).1)).trans (hmem1 q hq), keep_after hfr hkeep1⟩
  refine ⟨⟨hso.mono fun a h ↦ .inr (.inl h), fun a h ↦ .inl (scratch_outB hpre hrsp1 hSc h),
      fun r b n hr j hj h ↦ ?_, hk12, hk0⟩,
    fun c hc ↦ absurd hc List.not_mem_nil, fresh2_none hp, hal st2, hbd st2, fun q h => ?_,
    hP st2 hq hcom2 (buf_after hfr)⟩
  · -- `A`'s regions are off the callee's stack
    exact hA.outer r b n hr (by rw [isCut_born hc]; exact List.not_mem_nil) j hj (scratch_outB hpre hrsp1 hSc h)
  · -- the dirty range
    refine (dirty_cov (H := fun _ _ => False) (g := g) (d := st.data) (l := dirtyAll sh.fs) hc hc'
      (h17 st2.data) (fun q hq => hq) q ?_ fun _ h => h).imp_right False.elim
    rcases h with h | h
    · exact .inl (by simpa only [List.append_nil] using h)
    · exact .inr h

/-- **A callee's stack is what a step of the block reads and writes.** -/
theorem stack_in (hpre : B.Pre sh) {d1 : MachineData} (hrsp1 : rspOf d1 = Fragment.fragBase B.m0) (hSc : Sc + 8 ≤ B.S)
    (q : BitVec 64) (hq : scratchRet d1 Sc q) : B.Rd sh q ∧ B.Wr sh q :=
  have h := scratchRet_below hrsp1 hSc hpre.2.2.2.2.1 hq
  ⟨.inr (.inl h), .inl h⟩

/-- **`clmul`'s call** from a cut `A` of the shape to the cut `Bc` after it (adding no region). -/
theorem clmul_call (hcl : B.Clmul sh Sc) (hSc : Sc + 8 ≤ B.S) (hpre : B.Pre sh) (hS8 : 8 ≤ B.S)
    (hc : sh.IsCut A = true) (hc' : sh.IsCut Bc = true)
    (hA : At2 k B.m0 8 (B.Out sh) (fun _ _ => False) A P g st)
    (hcom : Com sh B st.data)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call clmulLabel i)) (hf : sh.frameOk true Sy = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hi : Bc.i = i) {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {p : Nat} (hok : callOk2 σ res [] A Bc p Sy (dirtyAll sh.fs) [] [] = true) (hp : Bc.rs.length ≤ p)
    (h17 : ∀ d, Cfg.gC σ res [] (A.envAt k g st.data) d 17 = g 17)
    (hal : ∀ st2 : MachineState, ∀ q ∈ Bc.aliases,
      q.1.eval (Bc.envAt k (Cfg.gC σ res [] (A.envAt k g st.data) st2.data) st2.data) =
        (Bc.envAt k (Cfg.gC σ res [] (A.envAt k g st.data) st2.data) st2.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ st2 : MachineState, ∀ q ∈ Bc.bounds,
      (q.1.eval (Bc.envAt k (Cfg.gC σ res [] (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2)
    (hP : ∀ st2 : MachineState, ClmulPost Sc st1.data st2.data → Com sh B st2.data →
      (∀ {bf : ProverAsm.Model.Witness.Tables.Buf sh.kind.nCommittedColumns},
        BufAt st.data.dmem (B.bufA sh) bf → BufAt st2.data.dmem (B.bufA sh) bf) →
      (∀ q, B.a.reads q → st2.data.dmem.get? q = st.data.dmem.get? q) →
      P' (Cfg.gC σ res [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (B.tr sh) (fun st2 =>
      At2 k B.m0 8 (B.Out sh) (fun _ _ => False) Bc P'
        (Cfg.gC σ res [] (A.envAt k g st.data) st2.data) st2) st1 := by
  -- `clmul`'s constants are bytes the claims read
  have hcR : ∀ t ∈ ProverAsm.Statement.Bus.clmulRodata, ∀ j < t.2.length,
      FillReads sh.kind B.y B.a ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 j) :=
    fun t ht j hj => .inl (clmul_rodata ⟨_, List.mem_map.mpr ⟨t, ht, rfl⟩, inRange_off _ hj⟩)
  have hstk : StackOk B.m0 B.S := hpre.2.2.2.2.1
  refine stack_call hcl (fun _ _ hq => ⟨hq.1, hq.2.2.2.1, hq.2.2.2.2⟩) hSc hpre hc hc' hA hcom hm hpc hf hrsp hi hok
    hp (fun hrsp1 hcom1 => ⟨⟨stackOk_below hstk hSc hrsp1 (hA.kept.trans (hm.kept_ro hA.wf)),
      tablesAt_below (tablesAt_of_pre hpre clmulRodata_sub (by decide)) hstk.1 hSc hrsp1
        fun t ht j hj => hcom1.2.1.reads hpre hS8 (.inl (hcR t ht j hj))⟩,
      stack_in hpre hrsp1 hSc, fun t ht j hj => .inl (.inl (hcR t ht j hj))⟩)
    h17 hal hbd fun st2 hq hcom2 hbuf => hP st2 hq hcom2 (fun h => hbuf (buf_leaf hpre hc hA h hm hf)) fun q hq => ?_
  exact (hcom2.2.1.reads hpre hS8 (.inl (fillReads_of_reads hq))).trans
    (hcom.2.1.reads hpre hS8 (.inl (fillReads_of_reads hq))).symm

end

end

end ProverAsm.Layout.FillJob.Block
