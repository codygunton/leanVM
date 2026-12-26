module

public import ProverX64V3Clmul.Shim.ProveExec.Ret
public import ProverAsm.Contract.Prove.FormImage
public import ProverAsm.Contract.Prove.StaticsLayout
public import ProverAsm.Contract.Layout.X64

/-!
# `cpu::prove_execution` at the `layout_of` fragment's start (B2.7)

`frag69_pre`: at directive 69, where the entry's walk arrives with no unconstrained read (`g0_form`), the `layout_of`
fragment's precondition holds (`LayoutOfFragPre`). The fragment does not dispatch and its contract holds for every
pool, so it is taken with no worker (`T = 0`): of `FragmentFrame`'s clauses on the pool only the statics' bytes
are left.

What the function's contract (`ProveExecutionPre`) does not give is `Need69`:

- `prog`: the program's length is at a place off the GOT slots. The caller's `Program` is on its stack
  (`GotOffStack`); the contract says it of the written objects only. Producer: `cpu::prove`'s walk;
- `topo`, `pool`: `TOPOLOGY`'s and `POOL`'s bytes do not wrap around. Producer: the entry's `ImageSafe`;
- `progLe`, `memLe`, `rowsLe`: the program's and the memory's length at most `2 ^ 32`, by their `log2`, and each
  table's rows at most `2 ^ 30`. Producer: the model, from `ExecRel` and `Program::new`.
-/

namespace ProverX64V3Clmul.Shim.ProveExec

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout ProverAsm.Contract.Bus.Callees
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.Form
open ProverAsm.Model.End ProverAsm.Model.Orch
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt TableMem)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverX64V3Clmul.Shim.ProveExec.G0
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub)

@[expose] public section

/-- **What the `layout_of` fragment needs beyond the function's contract**, at the entry `m0` (the module's text). -/
structure Need69 [Kraken.Labels] (m0 : MachineData) : Prop where
  prog : GotApart (off (reg m0 .rsi) 16) 8
  topo : NoWrap (addrOf topologyLabel) topoBytes
  pool : NoWrap (addrOf poolLabel) poolStaticBytes
  progLe : (wordOf m0.dmem (off (reg m0 .rsi) 16) 8).log2 ≤ 32
  memLe : (wordOf m0.dmem (off (reg m0 .rdx) 24) 8).log2 ≤ 32
  rowsLe : ∀ t < 6, wordOf m0.dmem (off (reg m0 .rdx) (80 + 32 * t)) 8 ≤ 2 ^ 30

/-- **The registers and the saved word at directive 69**: RSP the frame's, the arguments as at the entry, R14 the
result, `192(%rsp)` the run's address. -/
structure At69 (m0 d : MachineData) : Prop where
  rsp : rspOf d = base m0 + BitVec.ofNat 64 8
  rsi : reg d .rsi = reg m0 .rsi
  rcx : reg d .rcx = reg m0 .rcx
  r8 : reg d .r8 = reg m0 .r8
  r9 : reg d .r9 = reg m0 .r9
  r14 : reg d .r14 = reg m0 .rdi
  exec : frameWord d 192 = (reg m0 .rdx).toNat

section
variable [Host] {rt : Runtime} {S Sc : Nat} {σ : RtState} {m0 : MachineData} {fr : List HeapBlock}

omit [Host] in
private theorem c69_regs : c69.S.reg .rsp = some (.ptr 0 8) ∧ c69.S.reg .rsi = some (.var Reg64.rsi.idx) ∧
    c69.S.reg .rcx = some (.ptr 3 0) ∧ c69.S.reg .r8 = some (.var Reg64.r8.idx) ∧
    c69.S.reg .r9 = some (.var Reg64.r9.idx) ∧ c69.S.reg .r14 = some (.ptr 1 0) ∧
    (⟨0, 200, 8, .ptr 2 0⟩ : Write) ∈ c69.S.known := by
  decide +kernel

/-- The cut at 69 gives `At69`. -/
theorem at69_of {k : Nat} {O : BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 frameSize O NoH c69 P g st) : At69 m0 st.data := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := c69_regs
  have he : (c69.envAt k g st.data).regions = frameRs m0 := envAt_regions hA
  have b0 : (c69.envAt k g st.data).base 0 = base m0 := Env.base_eq (n := frameSize + 8) (by rw [he]; rfl)
  have b1 : (c69.envAt k g st.data).base 1 = reg m0 .rdi := Env.base_eq (n := 296) (by rw [he]; rfl)
  have b2 : (c69.envAt k g st.data).base 2 = reg m0 .rdx := Env.base_eq (n := 296) (by rw [he]; rfl)
  have b3 : (c69.envAt k g st.data).base 3 = reg m0 .rcx := Env.base_eq (n := 24) (by rw [he]; rfl)
  have hrsp : rspOf st.data = base m0 + BitVec.ofNat 64 8 := by
    refine (hA.m.regs .rsp _ h1).trans ?_
    show (c69.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [b0]
    rfl
  refine ⟨hrsp, (hA.m.regs .rsi _ h2).trans (hA.fixed.regs .rsi), ?_, (hA.m.regs .r8 _ h4).trans (hA.fixed.regs .r8),
    (hA.m.regs .r9 _ h5).trans (hA.fixed.regs .r9), ?_, ?_⟩
  · refine (hA.m.regs .rcx _ h3).trans ?_
    show (c69.envAt k g st.data).base 3 + BitVec.ofInt 64 0 = _
    rw [b3]
    exact BitVec.add_zero _
  · refine (hA.m.regs .r14 _ h6).trans ?_
    show (c69.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [b1]
    exact BitVec.add_zero _
  · have hv : (Sym.ptr 2 0).eval (c69.envAt k g st.data) = reg m0 .rdx := by
      show (c69.envAt k g st.data).base 2 + BitVec.ofInt 64 0 = _
      rw [b2]
      exact BitVec.add_zero _
    have hw : ∀ i < 8, st.data.dmem.get? (base m0 + BitVec.ofNat 64 200 + BitVec.ofNat 64 i) =
        some (Sym.byteOf (reg m0 .rdx) i) := fun i hi ↦ by
      have hx := hA.m.known _ h7 i hi
      dsimp only at hx
      rw [b0, hv] at hx
      rw [addr_add]
      exact hx
    have hu := wordOf_usizeAt (ProverAsm.Bus.X64.usizeAt_of_bytes hw)
    unfold frameWord off
    rw [hrsp, addr_add]
    exact hu

end

/-! ## Bytes and regions -/

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- A range of bytes none of which is in `n` bytes from `b` is apart from them. -/
private theorem apart_bytes {a b : BitVec 64} {k n : Nat} (hk : 0 < k) (hn : 0 < n)
    (h : ∀ i < k, ¬ InRange b n (a + BitVec.ofNat 64 i)) : Apart a k b n :=
  ProverX64V3Clmul.Trace.apart_symm (ProverX64V3Clmul.Trace.apart_of_not_inRange hn hk h)

/-- A range is off the GOT slots, byte by byte. -/
private theorem got_bytes {a : BitVec 64} {n : Nat} (h : ∀ i < n, GotApart (a + BitVec.ofNat 64 i) 1) :
    GotApart a n := by
  intro l hl i hi hin
  obtain ⟨j, hj, e⟩ := eq_add_of_inRange hin
  refine h j hj l hl i hi ?_
  rw [e]
  unfold InRange
  rw [BitVec.sub_self]
  decide

end

section
variable [Host] {Trace Block : Type} {PR : ProgramRepr} {XR : ExecRepr Trace Block} {rt : Runtime} {S Sc : Nat}
  {σ : RtState} {E : PoolEnv} {dt : Option GPowHdr} {x : Input} {program : ProverAsm.Model.Shim.Program}
  {bl : List HeapBlock} {e : Execution (EntryTypes Trace Block)} {ks : Blocks} {ebl kbl : List HeapBlock} {ρ : Nat}
  {m0 d : MachineData}

/-- The contract for this line's words. -/
abbrev PrePool (PR : ProgramRepr) (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat) (σ : RtState) (E : PoolEnv)
    (dt : Option GPowHdr) (x : Input) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock)
    (e : Execution (EntryTypes Trace Block)) (ks : Blocks) (ebl kbl : List HeapBlock) (ρ : Nat) (m0 : MachineData) :
    Prop :=
  Form.ProveExecutionPre lineVocab PR XR rt S σ E dt x program bl e ks ebl kbl ρ m0

/-- **A byte of the statics a dispatch reads** (`TOPOLOGY`, `POOL`, the panic counter): off the runtime's memory, the
stack, the function's objects and the GOT slots. -/
theorem static_off (H : PrePool PR XR rt S σ E dt x program bl e ks ebl kbl ρ m0) {q : BitVec 64}
    (hq : InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨
      InRange (addrOf globalPanicCountLabel) 8 q) :
    ¬ σ.own q ∧ ¬ scratchRet m0 S q ∧ ¬ InRegions (objs m0) q ∧ GotApart q 1 := by
  obtain ⟨-, -, -, hI, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hoff⟩ := H
  have key : ∀ hb : lineVocab.Bytes E m0.dmem q, ¬ σ.own q ∧ ¬ scratchRet m0 S q ∧ ¬ InRegions (objs m0) q :=
    fun hb ↦ by
      obtain ⟨h1, h2, h3⟩ := hoff.1 q hb
      exact ⟨h1, h2, fun ⟨r, hr, hin⟩ ↦ h3 ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), hin⟩⟩
  rcases hq with hq | hq | hq
  · have hw : lineVocab.Writes E m0.dmem q := .inl (Nat.lt_of_lt_of_le hq (show topoBytes ≤ 24 by decide))
    obtain ⟨h1, h2, h3⟩ := key (.inr hw)
    exact ⟨h1, h2, h3, hoff.2 q hw⟩
  · have hw : lineVocab.Writes E m0.dmem q :=
      .inr (.inl (Nat.lt_of_lt_of_le hq (show poolStaticBytes ≤ 16 by decide)))
    obtain ⟨h1, h2, h3⟩ := key (.inr hw)
    exact ⟨h1, h2, h3, hoff.2 q hw⟩
  · have hr : ((TranscriptTier.panicCountAddr, 8) : BitVec 64 × Nat) ∈ proveRo := by
      unfold proveRo
      simp
    obtain ⟨h1, h2, h3⟩ := key (.inl (lineLaws.ro_reads ⟨_, hr, hq⟩))
    refine ⟨h1, h2, h3, fun l hl i hi hin ↦ (hI.place _ hr).2.2 l hl i hi ?_⟩
    obtain ⟨j, hj, e⟩ := eq_add_of_inRange hin
    obtain rfl : j = 0 := by omega
    rw [e, show q + BitVec.ofNat 64 0 = q from BitVec.add_zero _]
    exact hq

/-- **The `layout_of` fragment's precondition at directive 69**, with `Sc` bytes for its callee. -/
theorem frag69_pre (H : PrePool PR XR rt S σ E dt x program bl e ks ebl kbl ρ m0) (hS : Sc + frameSize ≤ S)
    (hN : Need69 m0) (hd : At69 m0 d) (hdf : d.df = false) (hk : Kept m0.dmem d.dmem)
    (hrt1 : RtAt rt σ m0 (ebl ++ kbl) σ d) (hso : SameOutside m0.dmem d.dmem (InRange (base m0) frameSize)) :
    LayoutOfFragPre rt (Sc + 8) σ 0 0 (addrOf topologyLabel) 0 ⟨fun _ ↦ 0, 0, fun _ ↦ (0, 0)⟩ proveLayoutOfLoc d := by
  have h := hyp_of_pre H hS
  have hsc := fun p hp ↦ stack_clean H hS (p := p) hp
  have hob := fun p hp ↦ obj_clean H hS (p := p) hp
  have hst := fun q hq ↦ static_off H (q := q) hq
  obtain ⟨hrt, -, hfrm, hI, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hobj, hdj, -, hstk, -, -, -, -, hvoff⟩ := H
  obtain ⟨⟨hS0, hS1, hmap⟩, -, -, -, -, hgoff⟩ := id hrt
  have hfs : frameSize = 2944 := rfl
  have hfs' := h.hS0
  have hb := base_toNat (m0 := m0) (by omega)
  have hF : (rspOf d).toNat = (rspOf m0).toNat - 2936 := by
    rw [hd.rsp, toNat_add_ofNat _ _ (by omega), hb]
    omega
  have hlo := rsp_sub (x := rspOf m0) hS0
  -- the callee's stack and the frame are on the function's
  have hscr : ∀ p, scratchRet d (Sc + 8) p → scratchRet m0 S p := fun p hp ↦ by
    unfold scratchRet at hp ⊢
    rw [inRange_iff (by rw [rsp_sub (by omega), hF]; omega), rsp_sub (by omega), hF] at hp
    rw [inRange_iff (by rw [hlo]; omega), hlo]
    omega
  have hfr : ∀ i < 2952, scratchRet m0 S (base m0 + BitVec.ofNat 64 i) := fun i hi ↦ scratchRet_frame h.rt hfs' hi
  have hoffb : ∀ o, off (rspOf d) o = base m0 + BitVec.ofNat 64 (8 + o) := fun o ↦ by
    unfold off
    rw [hd.rsp, addr_add]
  -- bytes off the function's stack are as at the entry
  have hsame : ∀ p, ¬ scratchRet m0 S p → d.dmem.get? p = m0.dmem.get? p := fun p hp ↦ hso p fun hin ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hin
    exact hp (hfr i (by omega))
  -- the read-only data: not the runtime's, off the stack, as at the entry
  have hro : ∀ p, InRegions proveRo p → ¬ σ.own p ∧ ¬ scratchRet m0 S p := fun p hp ↦
    ⟨(hvoff.1 p (.inl (lineLaws.ro_reads hp))).1, (hvoff.1 p (.inl (lineLaws.ro_reads hp))).2.1⟩
  have hId : ProveStatics E (Sc + 8) d := ProveStatics.keep hI (fun _ _ _ hx ↦ hx) hscr fun p hp ↦
    hsame p (hro p hp).2
  have hex : execAt d = reg m0 .rdx := by
    unfold ProverAsm.Contract.Layout.execAt
    rw [hd.exec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- the caller's objects
  have hrdi : ((reg m0 .rdi, 296) : BitVec 64 × Nat) ∈ objs m0 := by simp [objs]
  have hrdx : ((reg m0 .rdx, 296) : BitVec 64 × Nat) ∈ objs m0 := by simp [objs]
  have hall : ∀ q ∈ objs m0 ++ [(reg m0 .rsi, 216)], Mapped m0.dmem q.1 q.2 ∧ NoWrap q.1 q.2 ∧
      ∀ i < q.2, ¬ σ.own (q.1 + BitVec.ofNat 64 i) ∧ ¬ scratchRet m0 S (q.1 + BitVec.ofNat 64 i) := fun q hq ↦
    hobj q (by
      rcases List.mem_append.mp hq with hq | hq
      · exact List.mem_append_left _ hq
      · rw [List.mem_singleton.mp hq]
        exact List.mem_append_right _ List.mem_cons_self)
  have hpw : (objs m0 ++ [(reg m0 .rsi, 216), (reg m0 .r8, 48)]).Pairwise
      fun (q q' : BitVec 64 × Nat) ↦ Apart q.1 q.2 q'.1 q'.2 := hdj.2
  simp only [objs, List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true] at hpw
  obtain ⟨⟨a01, -, a03, -⟩, ⟨-, a13, -⟩, -⟩ := hpw
  -- a part of an object: in place at `d`
  have hpart : ∀ q ∈ objs m0 ++ [(reg m0 .rsi, 216)], ∀ o n, 0 < n → o + n ≤ q.2 →
      Mapped d.dmem (off q.1 o) n ∧ OffStack d (Sc + 8) (off q.1 o) n ∧ (∀ i < n, ¬ σ.own (off (off q.1 o) i)) ∧
        (∀ i < n, ¬ scratchRet m0 S (off q.1 o + BitVec.ofNat 64 i)) ∧
        (off q.1 o).toNat = q.1.toNat + o := fun q hq o n hn hon ↦ by
    obtain ⟨h1, h2, h3⟩ := hall q hq
    unfold NoWrap at h2
    have ht : (off q.1 o).toNat = q.1.toNat + o := toNat_add_ofNat _ _ (by omega)
    have hadd : ∀ i, off q.1 o + BitVec.ofNat 64 i = q.1 + BitVec.ofNat 64 (o + i) := fun i ↦ addr_add _ _ _
    have hns : ∀ i < n, ¬ scratchRet m0 S (off q.1 o + BitVec.ofNat 64 i) := fun i hi ↦ by
      rw [hadd]
      exact (h3 _ (by omega)).2
    refine ⟨fun i hi ↦ by rw [hadd]; exact hk _ (h1 _ (by omega)), ⟨by unfold NoWrap; omega, ?_⟩,
      fun i hi ↦ ?_, hns, ht⟩
    · exact apart_bytes hn (Nat.succ_pos _) fun i hi hin ↦ hns i hi (hscr _ hin)
    · show ¬ σ.own (off q.1 o + BitVec.ofNat 64 i)
      rw [hadd]
      exact (h3 _ (by omega)).1
  -- a slot of the frame: in place at `d`
  have hslot : ∀ o n, 0 < n → o + n ≤ 2888 → 8 ≤ o →
      OffStack d (Sc + 8) (frameAt d o) n ∧ (∀ i < n, ¬ σ.own (off (frameAt d o) i)) ∧ GotApart (frameAt d o) n ∧
        (frameAt d o).toNat = (rspOf m0).toNat - 2936 + o ∧
        ∀ i < n, scratchRet m0 S (frameAt d o + BitVec.ofNat 64 i) := fun o n hn hon ho ↦ by
    have hfa : ∀ i, frameAt d o + BitVec.ofNat 64 i = base m0 + BitVec.ofNat 64 (8 + o + i) := fun i ↦ by
      show off (rspOf d) o + _ = _
      rw [hoffb, addr_add]
    have ht : (frameAt d o).toNat = (rspOf m0).toNat - 2936 + o := by
      show (off (rspOf d) o).toNat = _
      rw [hoffb, toNat_add_ofNat _ _ (by omega), hb]
      omega
    have hs : ∀ i < n, scratchRet m0 S (frameAt d o + BitVec.ofNat 64 i) := fun i hi ↦ by
      rw [hfa]
      exact hfr _ (by omega)
    refine ⟨⟨by unfold NoWrap; omega, ?_⟩, fun i hi ↦ (hsc _ (hs i hi)).2.1,
      got_bytes fun i hi ↦ (hsc _ (hs i hi)).2.2.2.2.2, ht, hs⟩
    unfold Apart
    rw [rsp_sub (by omega), hF, ht]
    omega
  have hgObj : ∀ q ∈ objs m0, ∀ o n, o + n ≤ q.2 → GotApart (off q.1 o) n := fun q hq o n hon ↦
    got_bytes fun i hi ↦ by
      rw [show off q.1 o + BitVec.ofNat 64 i = q.1 + BitVec.ofNat 64 (o + i) from addr_add _ _ _]
      exact (hob _ ⟨q, hq, inRange_add (by omega)⟩).2.2.2.2.2
  -- the words the fragment reads are the entry's
  have hword : ∀ q ∈ objs m0 ++ [(reg m0 .rsi, 216)], ∀ o, o + 8 ≤ q.2 →
      wordOf d.dmem (off q.1 o) 8 = wordOf m0.dmem (off q.1 o) 8 := fun q hq o ho ↦
    wordOf_congr fun i hi ↦ hsame _ ((hpart q hq o 8 (by decide) ho).2.2.2.1 i hi)
  have hrsiM : ((reg m0 .rsi, 216) : BitVec 64 × Nat) ∈ objs m0 ++ [(reg m0 .rsi, 216)] :=
    List.mem_append_right _ List.mem_cons_self
  have hrdxM : ((reg m0 .rdx, 296) : BitVec 64 × Nat) ∈ objs m0 ++ [(reg m0 .rsi, 216)] :=
    List.mem_append_left _ hrdx
  have hrdiM : ((reg m0 .rdi, 296) : BitVec 64 × Nat) ∈ objs m0 ++ [(reg m0 .rsi, 216)] :=
    List.mem_append_left _ hrdi
  obtain ⟨p1, p2, p3, p4, p5⟩ := hpart _ hrsiM 16 8 (by decide) (show 16 + 8 ≤ 216 by decide)
  obtain ⟨x1, x2, x3, x4, x5⟩ := hpart _ hrdxM 24 224 (by decide) (show 24 + 224 ≤ 296 by decide)
  obtain ⟨r1, r2, r3, r4, r5⟩ := hpart _ hrdiM 0 16 (by decide) (show 0 + 16 ≤ 296 by decide)
  have hr0 : off (reg m0 .rdi) 0 = reg m0 .rdi := off_zero _
  dsimp only at p1 p2 p3 p4 p5 x1 x2 x3 x4 x5 r1 r2 r3 r4 r5
  rw [hr0] at r1 r2 r3 r4 r5
  obtain ⟨l1, l2, l3, l4, l5⟩ := hslot 2432 208 (by decide) (by decide) (by decide)
  obtain ⟨w1, w2, w3, w4, w5⟩ := hslot 480 48 (by decide) (by decide) (by decide)
  have hframeAp : ∀ {a : BitVec 64} {n : Nat}, 0 < n → (∀ i < n, ¬ scratchRet m0 S (a + BitVec.ofNat 64 i)) →
      Apart a n (base m0) 2952 := fun hn hx ↦ apart_bytes hn (by decide) fun i hi hin ↦ by
    obtain ⟨j, hj, e⟩ := eq_add_of_inRange hin
    exact hx i hi (e ▸ hfr j hj)
  have q1 := hframeAp (by decide) p4
  have q2 := hframeAp (by decide) x4
  have q3 := hframeAp (by decide) r4
  have hreads : proveLayoutOfLoc.reads d = [(off (reg m0 .rsi) 16, 8), (off (reg m0 .rdx) 24, 224)] := by
    show [(off (reg d .rsi) 16, 8), (off (execAt d) 24, 224)] = _
    rw [hd.rsi, hex]
  have hres : proveLayoutOfLoc.result d = reg m0 .rdi := hd.r14
  have harea : ∀ a ∈ [(frameAt d 2432, 208), (frameAt d 480, 48)], ∀ r ∈ proveRo, Apart r.1 r.2 a.1 a.2 := by
    intro a ha r hr
    have hs : 0 < a.2 ∧ ∀ i < a.2, scratchRet m0 S (a.1 + BitVec.ofNat 64 i) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact ⟨by show 0 < 208; decide, l5⟩
      · exact ⟨by show 0 < 48; decide, w5⟩
    refine apart_bytes (proveRo_image r hr).1 hs.1 fun i hi hin ↦ ?_
    obtain ⟨j, hj, e⟩ := eq_add_of_inRange hin
    exact (hro _ ⟨r, hr, inRange_add hi⟩).2 (e ▸ hs.2 j hj)
  refine ⟨hdf, ?_, ?_, ⟨⟨by omega, by omega, fun i hi ↦ ?_⟩, hrt1.1, hrt1.2.1, fun p hp ↦ (hsc p (hscr p hp)).2.1,
      hrt1.2.2.1, fun l hl i hi hp ↦ hgoff l hl i hi (hscr _ hp)⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hfrm.1
    omega
  · -- the enclosing frame
    have hf8 : rspOf d - BitVec.ofNat 64 8 = base m0 := by
      rw [hd.rsp]
      bv_omega
    have hfo : ∀ i < 2896, scratchRet m0 S (off (rspOf d - BitVec.ofNat 64 8) i) := fun i hi ↦ by
      rw [hf8]
      exact hfr i (by omega)
    refine ⟨by omega, by unfold NoWrap; show _ + 2888 ≤ _; omega, fun i hi ↦ ?_, fun i hi ↦
      ⟨(hsc _ (hfo i hi)).2.1, fun ⟨r, hr, _⟩ ↦ by simp [Scratches.regions] at hr⟩,
      ⟨fun q hq ↦ absurd hq.1 (by decide), hN.topo, hN.pool, fun q hq ↦ ?_⟩, ?_, fun p _ ⟨r, hr, _⟩ ↦ by
        simp [Scratches.regions] at hr, fun b hbl ↦ ?_⟩
    · have hi' : i < 2888 := hi
      refine hk _ (hsc _ ?_).1
      rw [show rspOf d + BitVec.ofNat 64 i = off (rspOf d) i from rfl, hoffb]
      exact hfr _ (by omega)
    · have hq' : InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨
          InRange (addrOf globalPanicCountLabel) 8 q := by
        rcases hq with hq | hq | hq | hq | hq
        · exact absurd hq.1 (by decide)
        · exact .inl hq
        · exact .inr (.inl hq)
        · exact .inl (Nat.lt_of_lt_of_le hq (show 8 ≤ topoBytes by decide))
        · exact .inr (.inr hq)
      obtain ⟨s1, s2, s3, s4⟩ := hst q hq'
      refine ⟨fun hx ↦ s2 (hscr q hx), s1, s4, fun ⟨r, hr, hin⟩ ↦ ?_⟩
      rcases List.mem_append.mp hr with hr | hr
      · simp [Scratches.regions] at hr
      rcases List.mem_cons.mp hr with rfl | hr
      · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hin
        exact s2 (hfo i hi)
      rcases List.mem_cons.mp hr with rfl | hr
      · rw [hres] at hin
        exact s3 ⟨_, hrdi, Nat.lt_of_lt_of_le hin (show 16 ≤ 296 by decide)⟩
      · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
        obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hin
        have hrb : r'.1 + r'.2 ≤ 2888 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
          rcases hr' with rfl | rfl | rfl <;> decide
        refine s2 ?_
        show scratchRet m0 S (off (rspOf d) r'.1 + BitVec.ofNat 64 i)
        rw [hoffb, addr_add]
        dsimp only at hi
        exact hfr _ (by omega)
    · exact got_bytes fun i hi ↦ (hsc _ (hfo i hi)).2.2.2.2.2
    · have hx := hstk b hbl
      rw [hf8]
      show Apart b.1 b.2 (base m0) 2896
      unfold Apart at hx ⊢
      rw [hlo] at hx
      rw [hb]
      omega
  · refine hk _ (hsc _ (hscr _ ?_)).1
    unfold scratchRet
    exact inRange_add hi
  · rw [hreads]
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact p1
    · exact x1
  · rw [hres]
    exact r1
  · rw [hreads, hres]
    show Regions σ d (Sc + 8) [(frameAt d 2432, 208), (frameAt d 480, 48), (reg m0 .rdi, 16),
      (off (reg m0 .rsi) 16, 8), (off (reg m0 .rdx) 24, 224)]
    refine ⟨fun r hr ↦ ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact ⟨l1, l2, l3⟩
      · exact ⟨w1, w2, w3⟩
      · exact ⟨r2, r3, hr0 ▸ hgObj _ hrdi 0 16 (by show 0 + 16 ≤ 296; decide)⟩
      · exact ⟨p2, p3, hN.prog⟩
      · exact ⟨x2, x3, hgObj _ hrdx 24 224 (by show 24 + 224 ≤ 296; decide)⟩
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        List.Pairwise.nil, and_true, false_implies, implies_true]
      unfold Apart at q1 q2 q3 a01 a03 a13 ⊢
      rw [hb] at q1 q2 q3
      rw [l4, w4]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega
  · rw [hreads, hres]
    rintro p ⟨r, hr, hin⟩ ⟨r', hr', hin'⟩
    rw [List.mem_singleton] at hr'
    subst hr'
    have hs : scratchRet m0 S p := by
      obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hin'
      have hi' : i < 2888 := hi
      rw [show rspOf d + BitVec.ofNat 64 i = off (rspOf d) i from rfl, hoffb]
      exact hfr _ (by omega)
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hin
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact r4 i hi hs
    · exact p4 i hi hs
    · exact x4 i hi hs
  · show (wordOf d.dmem (off (reg d .rsi) 16) 8).log2 ≤ 32
    rw [hd.rsi, hword _ hrsiM 16 (by show 16 + 8 ≤ 216; decide)]
    exact hN.progLe
  · show (wordOf d.dmem (off (execAt d) 24) 8).log2 ≤ 32
    rw [hex, hword _ hrdxM 24 (by show 24 + 8 ≤ 296; decide)]
    exact hN.memLe
  · intro t ht
    show (Vector.ofFn fun t : Fin 6 ↦ wordOf d.dmem (rowCountAt d t.val) 8)[t] ≤ 2 ^ 30
    rw [Vector.getElem_ofFn]
    show wordOf d.dmem (off (execAt d) (80 + 32 * t)) 8 ≤ 2 ^ 30
    rw [hex, hword _ hrdxM _ (by show 80 + 32 * t + 8 ≤ 296; omega)]
    exact hN.rowsLe t ht
  · exact hId.layoutOfImage (fun r hr i hi ↦ (hro _ ⟨r, hr, inRange_add hi⟩).1)
      fun r hr a ha ↦ harea a ha r hr
  · rintro p ⟨r, hr, hin⟩ ⟨r', hr', hin'⟩
    rw [List.mem_singleton] at hr'
    subst hr'
    refine (hro p ⟨r, layoutOfImageRegions_ro r hr, hin⟩).2 ?_
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hin'
    have hi' : i < 2896 := hi
    rw [show rspOf d - BitVec.ofNat 64 8 = base m0 by rw [hd.rsp]; bv_omega]
    exact hfr i (by omega)

#guard_axioms at69_of
#guard_axioms frag69_pre

end

end

end ProverX64V3Clmul.Shim.ProveExec
