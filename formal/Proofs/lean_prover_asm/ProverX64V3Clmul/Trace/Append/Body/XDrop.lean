module

public import ProverX64V3Clmul.Trace.Append.Body.XWay
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverAsm.Runtime.Bytes
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.CallRule
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.XWay
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# The frees after the `XOR` table's dispatch (x86-64)

After the `XOR` table's dispatch (`AtXCleared`, directive 2 of `xDropSeg`: `cmpq $0, 104(%rsp)`), `RowSet::append` drops two
`Vec`s of its frame (blocks 125 to 128, `xDropSeg`):

- `dst` (its capacity at `F + 104`, its pointer at `F + 112`): `free` of its block (block 126) unless the capacity is `0`;
- at `.LBB507_103`, the tasks (capacity at `F + 56`, pointer at `F + 64`): `free` of their block (block 128) unless the capacity
  is `0`;

then `.LBB507_105` (directive 13), where the next table's tasks' `Vec` is set up.

Each test is a walk (`wXd44`, `wXd103`): its two leaves are the jump over the call and the call of `free` through its GOT slot.
`xd_free` applies `free`'s contract `FreeSpec` (through `KeccakGkr.free_call_off`) at a call: the block live and off the call's
stack, the runtime's state before the call (`RsRt`, with no kept bytes) giving `RtPre`. What the call may change is `XFree`: the
runtime's bytes, the call's stack (`F - S - 8` to `F`), the freed block's bytes and unmapped bytes; the block is no longer live,
and only the runtime's bytes and the block's may be unmapped.

The `MUL` table's frees (blocks 256 to 260, `mulDropSeg`, from `.LBB507_209` to `.LBB507_213`) are this code instruction for
instruction but for the labels and the table's length word `.LBB507_209` stores before the tests. `xd_44G` and `xd_103G` take the
code as `XDropCode` (its walks from the two tests are the `XOR` walks); `mulDropCode` runs the `MUL` walks (`wMd44`, `wMd103`)
from the `MUL` table's own code and proves them the `XOR` walks; `setDropCode` (`wSd44`, `wSd103`) the same for the `SET`
table's frees (blocks 387 to 391, `setDropSeg`). `xd_44` and `xd_103` are the `XOR` instances.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- The frees, blocks 125 (`.LBB507_101`) to 129 (`.LBB507_105`). -/
def xDropSeg : List Directive := b125 ++ (b126 ++ (b127 ++ (b128 ++ b129)))

theorem xDropSeg_in_code : xDropSeg.IsInfixAt code b125Offset := by
  have h128 := isInfixAt_append_of' b128_in_code b128_next b129_in_code
  have h127 := isInfixAt_append_of' b127_in_code b127_next h128
  have h126 := isInfixAt_append_of' b126_in_code b126_next h127
  exact isInfixAt_append_of' b125_in_code b125_next h126

theorem xDropSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed xDropSeg (K + b125Offset) :=
  Placed.infix hp xDropSeg_in_code (append_ne_nil (ne_nil_of_length b125_length (by decide)))

/-- At a test: region 0 the frame from the return slot, region 1 `free`'s GOT slot, which holds `free`. -/
def xdS : SState :=
  (init [176, 8] [(.rsp, .ptr 0 8)] [] [] [(.label "free@GOTPCREL", 1, 0)]).withKnownBytes 1 0 8 (.label "free")

end

set_option Elab.async false

sym_walk wXd44 := run xDropSeg (jumpTable xDropSeg) [7, 13] 2 xdS
sym_walk wXd103 := run xDropSeg (jumpTable xDropSeg) [13] 7 xdS

@[expose] public section

/-- The `MUL` table's frees, blocks 256 (`.LBB507_209`) to 260 (`.LBB507_213`): the `XOR` table's (`xDropSeg`) but for the
labels and the table's length word that `.LBB507_209` stores (`56(%rbx)`), before the tests. -/
def mulDropSeg : List Directive := b256 ++ (b257 ++ (b258 ++ (b259 ++ b260)))

theorem mulDropSeg_in_code : mulDropSeg.IsInfixAt code b256Offset := by
  have h259 := isInfixAt_append_of' b259_in_code b259_next b260_in_code
  have h258 := isInfixAt_append_of' b258_in_code b258_next h259
  have h257 := isInfixAt_append_of' b257_in_code b257_next h258
  exact isInfixAt_append_of' b256_in_code b256_next h257

theorem mulDropSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed mulDropSeg (K + b256Offset) :=
  Placed.infix hp mulDropSeg_in_code (append_ne_nil (ne_nil_of_length b256_length (by decide)))

/-- **The frees' code at `seg`**: from the two tests (directives 2 and 7), its walks are the `XOR` table's. -/
structure XDropCode (seg : List Directive) : Prop where
  w44 : run seg (jumpTable seg) [7, 13] 2 xdS = run xDropSeg (jumpTable xDropSeg) [7, 13] 2 xdS
  w103 : run seg (jumpTable seg) [13] 7 xdS = run xDropSeg (jumpTable xDropSeg) [13] 7 xdS

/-- The `SET` table's frees, blocks 387 (`.LRowSetAppend_317`) to 391 (`.LRowSetAppend_321`): the `XOR` table's (`xDropSeg`) but
for the labels and the table's length word that `.LRowSetAppend_317` stores (`88(%rbx)`), before the tests. -/
def setDropSeg : List Directive := b387 ++ (b388 ++ (b389 ++ (b390 ++ b391)))

theorem setDropSeg_in_code : setDropSeg.IsInfixAt code b387Offset := by
  have h390 := isInfixAt_append_of' b390_in_code b390_next b391_in_code
  have h389 := isInfixAt_append_of' b389_in_code b389_next h390
  have h388 := isInfixAt_append_of' b388_in_code b388_next h389
  exact isInfixAt_append_of' b387_in_code b387_next h388

theorem setDropSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed setDropSeg (K + b387Offset) :=
  Placed.infix hp setDropSeg_in_code (append_ne_nil (ne_nil_of_length b387_length (by decide)))

end

sym_walk wMd44 := run mulDropSeg (jumpTable mulDropSeg) [7, 13] 2 xdS
sym_walk wMd103 := run mulDropSeg (jumpTable mulDropSeg) [13] 7 xdS
sym_walk wSd44 := run setDropSeg (jumpTable setDropSeg) [7, 13] 2 xdS
sym_walk wSd103 := run setDropSeg (jumpTable setDropSeg) [13] 7 xdS

public section

/-- **The `MUL` table's frees are the `XOR` table's code** from the two tests: their walks, run from the `MUL` table's own code,
are the `XOR` walks. -/
theorem mulDropCode : XDropCode mulDropSeg :=
  ⟨by rw [wMd44, wXd44]; simp only [Option.some.injEq, List.cons.injEq, and_true]; exact ⟨rfl, rfl⟩,
    by rw [wMd103, wXd103]; simp only [Option.some.injEq, List.cons.injEq, and_true]; exact ⟨rfl, rfl⟩⟩

/-- **The `SET` table's frees are the `XOR` table's code** from the two tests: their walks, run from the `SET` table's own code,
are the `XOR` walks. -/
theorem setDropCode : XDropCode setDropSeg :=
  ⟨by rw [wSd44, wXd44]; simp only [Option.some.injEq, List.cons.injEq, and_true]; exact ⟨rfl, rfl⟩,
    by rw [wSd103, wXd103]; simp only [Option.some.injEq, List.cons.injEq, and_true]; exact ⟨rfl, rfl⟩⟩

end

@[expose] public section

section
variable [Kraken.Labels]

/-- **What a call of `free` of the block `b` may change**, from the runtime at `σ` and memory `d` (the frame at `F`, before the
call's push) to `σ'` and `d'` (after the return): data memory stays mapped but the runtime's bytes and the block's; memory changes
only in the runtime's bytes, the call's stack (the `S` bytes below the return slot and the slot), the block's bytes and unmapped
bytes; the runtime owns only bytes that it owned, that were unmapped or that were the block's; the block is no longer live; the
threads are the same. -/
structure XFree (rt : Runtime) (S : Nat) (F : BitVec 64) (σ : RtState) (d : DataMem) (σ' : RtState) (d' : DataMem)
    (b : BitVec 64 × Nat) : Prop where
  kept : KeptOff (fun q ↦ σ.own q ∨ InRange b.1 b.2 q) d d'
  rt : RtAt rt σ' d'
  same : SameOutside d d' (fun q ↦ σ.own q ∨ InRange (F - BitVec.ofNat 64 (S + 8)) (S + 8) q ∨ InRange b.1 b.2 q ∨
    (d.get? q).isNone)
  own : ∀ q, σ'.own q → σ.own q ∨ (d.get? q).isNone ∨ InRange b.1 b.2 q
  live : σ'.live = σ.live.erase b
  threads : SameThreads σ σ'

/-- **What a call that gives back the live blocks `bl` may change** (a drop of a value that owns several): as `XFree`, for each
of them. -/
structure XFrees (rt : Runtime) (S : Nat) (F : BitVec 64) (σ : RtState) (d : DataMem) (σ' : RtState) (d' : DataMem)
    (bl : List (BitVec 64 × Nat)) : Prop where
  kept : KeptOff (fun q ↦ σ.own q ∨ InRegions bl q) d d'
  rt : RtAt rt σ' d'
  same : SameOutside d d' (fun q ↦ σ.own q ∨ InRange (F - BitVec.ofNat 64 (S + 8)) (S + 8) q ∨ InRegions bl q ∨
    (d.get? q).isNone)
  own : ∀ q, σ'.own q → σ.own q ∨ (d.get? q).isNone ∨ InRegions bl q
  live : ∀ b, b ∈ σ'.live ↔ b ∈ σ.live ∧ b ∉ bl
  threads : SameThreads σ σ'

end

end

public section

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem ofNat_eq_zero_iff' {c : Nat} (hc : c < 2 ^ 64) : BitVec.ofNat 64 c = 0#64 ↔ c = 0 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc] at this
    exact this
  · rintro rfl
    rfl

/-- `free`'s GOT slot holds `free`, byte by byte. -/
theorem got_free_byte {σ : RtState} {d : DataMem} (hg : GotSlots σ d) {i : Nat} (hi : i < 8) :
    d.get? (gotAddr "free" + BitVec.ofNat 64 i) = some (Sym.byteOf (Kraken.label! "free").toBitVec i) := by
  have hw := (hg.1 "free" (by decide)).1
  have hb := bytesAt_of_word hw i (by simpa only [Int.toBytes_length] using hi)
  have hv := Sym.toBytes_setWidth (Kraken.label! "free").toBitVec 8 i hi
  simp only [BitVec.setWidth_eq] at hv
  rw [List.getElem?_eq_getElem (by simpa only [Int.toBytes_length] using hi)] at hv
  exact hb.trans hv

omit [Kraken.Labels] in
/-- The live blocks are distinct. -/
theorem live_nodup {σ : RtState} {d : DataMem} (la : LiveApart σ d) : σ.live.Nodup := by
  refine List.Pairwise.imp_of_mem (fun {a b} ha _ hab e ↦ ?_) la.2.1
  subst e
  have := (la.2.2 a ha).2.2.2.2.1
  unfold Apart at hab
  omega

theorem XFree.frees {rt : Runtime} {S : Nat} {F : BitVec 64} {σ σ' : RtState} {d d' : DataMem} {b : BitVec 64 × Nat}
    (x : XFree rt S F σ d σ' d' b) (la : LiveApart σ d) : XFrees rt S F σ d σ' d' [b] := by
  have e : ∀ {q}, InRegions [b] q ↔ InRange b.1 b.2 q := fun {q} ↦
    ⟨fun ⟨r, hr, hq⟩ ↦ List.mem_singleton.mp hr ▸ hq, fun hq ↦ ⟨b, List.mem_singleton_self _, hq⟩⟩
  exact
    { kept := fun q hn ↦ x.kept q fun h ↦ hn (h.imp_right e.mpr)
      rt := x.rt
      same := fun q hn ↦ x.same q fun h ↦ hn (h.imp_right (Or.imp_right (Or.imp_left e.mpr)))
      own := fun q hq ↦ (x.own q hq).imp_right (Or.imp_right e.mpr)
      live := fun b' ↦ by rw [x.live, (live_nodup la).mem_erase_iff, List.mem_singleton]; exact And.comm
      threads := x.threads }

section
variable {rt : Runtime} {S : Nat} {F : BitVec 64} {σ σ' : RtState} {d d' : DataMem} {bl : List (BitVec 64 × Nat)}

/-- `XFree.off` for a call that gives back several blocks. -/
theorem XFrees.off (x : XFrees rt S F σ d σ' d' bl) (hl : ∀ b ∈ bl, b ∈ σ.live) {q : BitVec 64}
    (h : (d.get? q).isSome ∧ ¬ σ.own q ∧ ¬ InLive σ q) : (d'.get? q).isSome ∧ ¬ σ'.own q ∧ ¬ InLive σ' q := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨x.kept q (fun h ↦ h.elim h2 fun ⟨b, hb, hin⟩ ↦ h3 ⟨b, hl b hb, hin⟩) h1, fun ho ↦ ?_, fun ⟨b', hb', hin⟩ ↦
    h3 ⟨b', ((x.live b').mp hb').1, hin⟩⟩
  rcases x.own q ho with ho | hn | ⟨b, hb, hin⟩
  · exact h2 ho
  · exact isSome_not_isNone h1 hn
  · exact h3 ⟨b, hl b hb, hin⟩

/-- **A byte that such a call keeps**: mapped, not the runtime's, off the call's stack and in none of the blocks. -/
theorem XFrees.keepAt (x : XFrees rt S F σ d σ' d' bl) {q : BitVec 64} (hm : (d.get? q).isSome) (ho : ¬ σ.own q)
    (hs : ¬ InRange (F - BitVec.ofNat 64 (S + 8)) (S + 8) q) (hb : ¬ InRegions bl q) : d'.get? q = d.get? q :=
  x.same q fun h' ↦ by
    rcases h' with h' | h' | h' | h'
    · exact ho h'
    · exact hs h'
    · exact hb h'
    · exact isSome_not_isNone hm h'

end

/-- **A mapped byte that is not the runtime's and in no live block stays so over a free.** -/
theorem XFree.off {rt : Runtime} {S : Nat} {F : BitVec 64} {σ σ' : RtState} {d d' : DataMem} {b : BitVec 64 × Nat}
    (x : XFree rt S F σ d σ' d' b) (hl : b ∈ σ.live) {q : BitVec 64}
    (h : (d.get? q).isSome ∧ ¬ σ.own q ∧ ¬ InLive σ q) : (d'.get? q).isSome ∧ ¬ σ'.own q ∧ ¬ InLive σ' q := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨x.kept q (fun h ↦ h.elim h2 fun hin ↦ h3 ⟨b, hl, hin⟩) h1, fun ho ↦ ?_, fun ⟨b', hb', hin⟩ ↦ ?_⟩
  · rcases x.own q ho with ho | hn | hin
    · exact h2 ho
    · exact isSome_not_isNone h1 hn
    · exact h3 ⟨b, hl, hin⟩
  · rw [x.live] at hb'
    exact h3 ⟨b', List.mem_of_mem_erase hb', hin⟩

/-- **After a free, what the runtime's state keeps** (`RsRt` with no kept bytes): the frame, the stack below it and the header
are none of the block's, so they stay mapped, not the runtime's and in no live block. -/
theorem XFree.rsRt {rt : Runtime} {S : Nat} {m0 : MachineData} {F hb : BitVec 64} {σ σ' : RtState} {d d' : DataMem}
    {b : BitVec 64 × Nat} (x : XFree rt S F σ d σ' d' b) (hr : RsRt rt S m0 F (fun _ ↦ False) hb σ d)
    (hl : b ∈ σ.live) : RsRt rt S m0 F (fun _ ↦ False) hb σ' d' :=
  ⟨x.rt, fun q hq ↦ x.off hl (hr.lowOk q hq), fun q hq ↦ x.off hl (hr.hdrOk q hq), fun _ h ↦ h.elim⟩

end

section
variable [Host] {rt : Runtime} {S : Nat} {m0 : MachineData} {F hb : BitVec 64}

/-- The environment at a test, the return address `ret`. -/
abbrev xdEnv (m : MachineData) (F ret : BitVec 64) : Env :=
  Env.ofMachine m [(F - 8#64, 176), (gotAddr "free", 8)] (fun _ ↦ 0) ret

theorem xd_wf (hy : RHyp S F (fun _ ↦ False) hb) {σ : RtState} {m : MachineData}
    (hr : RsRt rt S m0 F (fun _ ↦ False) hb σ m.dmem) (ret : BitVec 64) : (xdEnv m F ret).WF := by
  have hF := hy.frame
  have hg := hr.rt.2.2.1 "free" (by decide)
  have hap : Apart (F - 8#64) 176 (gotAddr "free") 8 :=
    apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ hy.got "free" (by decide) i hi (low_of_frame hF hin)
  exact Env.wf_of ⟨⟨fun i hi ↦ (hr.lowOk _ (frame_low hF hi)).1, hF.noWrap⟩, ⟨fun i hi ↦ hg.1.1 i hi, hg.2.1⟩, trivial⟩
    (List.pairwise_pair.mpr hap)

theorem xd_match {σ : RtState} {m : MachineData} (hr : RsRt rt S m0 F (fun _ ↦ False) hb σ m.dmem)
    (hrsp : reg m .rsp = F) (ret : BitVec 64) : Match (xdEnv m F ret) xdS m := by
  have hm := match_ofMachine (m := m) (regions := [(F - 8#64, 176), (gotAddr "free", 8)]) (vars := fun _ ↦ 0) (ret := ret)
    (sregions := [176, 8]) (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
    (aliases := [(.label "free@GOTPCREL", 1, 0)]) ⟨rfl, rfl, trivial⟩
    ⟨by show reg m .rsp = F - 8#64 + BitVec.ofInt 64 8; rw [hrsp, fb_add8], trivial⟩ trivial trivial
    ⟨(BitVec.add_zero _).symm, trivial⟩
  apply hm.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "free")
  intro i hi
  simpa only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval] using got_free_byte hr.rt.2.2 hi

/-- The test's condition: the capacity word at `F + o` is `0`. -/
theorem xd_cond {m : MachineData} {ret : BitVec 64} {o c : Nat} (hc : c < 2 ^ 64) (hw : WordAt m.dmem (slot F o) 8 c) :
    (SBool.cmp .eq .W64 (.load 0 (o + 8) 8) (.lit 0)).eval (xdEnv m F ret) = decide (c = 0) := by
  show CmpOp.apply .eq .W64 ((xdEnv m F ret).load 0 (o + 8) 8) (BitVec.ofNat 64 0) = _
  rw [frame_load rfl rfl hw, eq_zero_apply]
  simp only [decide_eq_decide]
  exact ofNat_eq_zero_iff' hc

/-- The push of a call writes only the return slot at `F - 8`, the frame's region of any length `N`. -/
theorem xd_push {N : Nat} {env : Env} {S' : SState} {d : MachineData} (hm : Match env S' d) (hwf : env.WF)
    (hb0 : env.regions[0]? = some (F - 8#64, N)) (hmem : S'.mem = [⟨0, 0, 8, .retAddr⟩]) :
    SameOutside env.mem0 d.dmem (InRange (F - 8#64) 8) := fun q hq ↦ by
  refine hm.get?_mem0 hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq ?_
  rw [hmem, List.mem_singleton] at hw
  subst hw
  rw [hb0] at hb
  cases hb
  dsimp only at h1 h2
  have := q.isLt
  unfold InRange
  rw [BitVec.toNat_sub]
  omega

/-- **A call of `free`** of the live block `(p, n)`, the machine at `free` after the push of a call from the frame at `F`, the
return slot `F - 8` the only byte the push changed since memory `d`: by `free`'s contract, back at the return address with RSP `F`,
the callee-saved registers, the runtime at `σ'` with `XFree`, and what the runtime's state keeps. -/
theorem xd_free (hfree : FreeSpec rt S) (hy : RHyp S F (fun _ ↦ False) hb) {σ : RtState} {d : DataMem}
    (hr : RsRt rt S m0 F (fun _ ↦ False) hb σ d) {st1 : MachineState} (hpc1 : st1.pc = Kraken.label! "free")
    (hrsp1 : rspOf st1.data = F - 8#64) (hdf1 : st1.data.df = false) (hk1 : Kept d st1.data.dmem)
    (hs1 : SameOutside d st1.data.dmem (InRange (F - 8#64) 8)) {p : BitVec 64} {n : Nat} (hrdi : reg st1.data .rdi = p)
    (hl : (p, n) ∈ σ.live) {R : MachineState → Prop}
    (cont : ∀ st2 σ', st2.pc = retOf st1.data → reg st2.data .rsp = F →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) → st2.data.df = false →
      XFree rt S F σ d σ' st2.data.dmem (p, n) → RsRt rt S m0 F (fun _ ↦ False) hb σ' st2.data.dmem →
      Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st1 := by
  have hF := hy.frame
  have hlo := hF.lo
  have hfb := hF.fb
  have pushStk : ∀ {q}, InRange (F - 8#64) 8 q → InRange (F - BitVec.ofNat 64 (S + 8)) (S + 8) q := fun {q} hq ↦ by
    have hlb := hF.lowBase
    unfold InRange at hq ⊢
    rw [BitVec.toNat_sub] at hq ⊢
    have := q.isLt
    omega
  have stkLow : ∀ {q}, InRange (F - BitVec.ofNat 64 (S + 8)) (S + 8) q → low F S q := fun hq ↦ inRange_le hq (by omega)
  -- Before the call: what the runtime's state keeps, but for the return slot.
  have hr1 : RsRt rt S m0 F (fun _ ↦ False) hb σ st1.data.dmem :=
    ⟨RtAt.of_same hr.rt hk1 hs1 (fun q hq ↦ (hr.lowOk q (stkLow (pushStk hq))).2.1)
      (fun l hl i hi hq ↦ hy.got l hl i hi (stkLow (pushStk hq))),
      fun q hq ↦ ⟨hk1 q (hr.lowOk q hq).1, (hr.lowOk q hq).2⟩, fun q hq ↦ ⟨hk1 q (hr.hdrOk q hq).1, (hr.hdrOk q hq).2⟩,
      fun _ h ↦ h.elim⟩
  have hpre := hr1.rtPre hy hrsp1
  have hn63 : n < 2 ^ 63 := Nat.lt_trans (hr.rt.2.1.2.2 _ hl).2.2.2.1 (by decide)
  have hoff : ∀ i < n, ¬ scratchRet st1.data S (reg st1.data .rdi + BitVec.ofNat 64 i) := fun i hi hs ↦ by
    rw [hrdi] at hs
    unfold scratchRet at hs
    rw [hrsp1] at hs
    exact (hr.lowOk _ (stack_low hF hs)).2.2 ⟨_, hl, inRange_off0 hi (by omega)⟩
  have hnone : ∀ {q}, (st1.data.dmem.get? q).isNone → (d.get? q).isNone := fun {q} hn ↦ by
    rcases hd : d.get? q with _ | v
    · rfl
    · exact absurd hn (isSome_not_isNone (hk1 q (by rw [hd]; rfl)))
  refine KeccakGkr.free_call_off hfree hpc1 hpre (.of_push hy.frame.al hrsp1 hdf1) (by rw [hrdi]; exact hl) hoff fun st2 σ' h1 h2 h3 h4 hf hl2 _ ↦ ?_
  rw [hrdi] at hf hl2
  have hscr : ∀ {q}, scratch st1.data S q → InRange (F - BitVec.ofNat 64 (S + 8)) (S + 8) q := fun {q} hq ↦ by
    have hst := hF.stack_toNat
    have hlb := hF.lowBase
    unfold scratch at hq
    rw [hrsp1] at hq
    unfold InRange at hq ⊢
    rw [BitVec.toNat_sub] at hq ⊢
    have := q.isLt
    omega
  have x : XFree rt S F σ d σ' st2.data.dmem (p, n) :=
    { kept := fun q hn hm ↦ hf.1 q hn (hk1 q hm)
      rt := ⟨hf.2.1, hf.2.2.1, hf.2.2.2.2.2.1⟩
      same := fun q hq ↦ by
        have hp : ¬ InRange (F - 8#64) 8 q := fun h ↦ hq (.inr (.inl (pushStk h)))
        refine (hf.2.2.2.1 q fun h ↦ hq ?_).trans (hs1 q hp)
        rcases h with h | h | h | h
        · exact .inl h
        · exact .inr (.inl (hscr h))
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr (hnone h)))
      own := fun q hq ↦ by
        rcases hf.2.2.2.2.1 q hq with h | h | h
        · exact .inl h
        · exact .inr (.inl (hnone h))
        · exact .inr (.inr h)
      live := hl2
      threads := hf.2.2.2.2.2.2 }
  refine cont st2 σ' h1 ?_ h3 h4 x (x.rsRt hr hl)
  show rspOf st2.data = F
  rw [h2, hrsp1, BitVec.sub_add_cancel]

/-- **After a test** (`xd_44`, `xd_103`): at directive `j`, RSP `F`, RBX `rbx`, R14 `r14`; the capacity `c` `0` and memory `d` as it was, or the
block `b` freed (`XFree`, from the runtime at `σ`), with what the runtime's state keeps. -/
@[expose] def XdOut (k j : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (F hb : BitVec 64) (σ : RtState) (d : DataMem) (c : Nat)
    (b : BitVec 64 × Nat) (rbx r14 : BitVec 64) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + j) ∧ reg st.data .rsp = F ∧ st.data.df = false ∧ reg st.data .rbx = rbx ∧ reg st.data .r14 = r14 ∧
    ((c = 0 ∧ st.data.dmem = d) ∨
      (c ≠ 0 ∧ ∃ σ', XFree rt S F σ d σ' st.data.dmem b ∧ RsRt rt S m0 F (fun _ ↦ False) hb σ' st.data.dmem))

/-- **`dst`'s free** (directive 2 of `xDropSeg`, `cmpq $0, 104(%rsp)`): its capacity `c` at `F + 104`, its pointer `p` at
`F + 112`; to `.LBB507_103` (directive 7), with `free` of the live block `(p, n)` unless `c` is `0`. -/
theorem xd_44G {seg : List Directive} (hX : XDropCode seg) {k : Nat} (hp : Placed seg k) (hfree : FreeSpec rt S) (hy : RHyp S F (fun _ ↦ False) hb) {σ : RtState}
    {st : MachineState} (hr : RsRt rt S m0 F (fun _ ↦ False) hb σ st.data.dmem) (hpc : st.pc = Host.addrOf (k + 2))
    (hrsp : reg st.data .rsp = F) (hdf : st.data.df = false) {c : Nat} {p : BitVec 64} {n : Nat} (hc : c < 2 ^ 64)
    (hcw : WordAt st.data.dmem (slot F 104) 8 c) (hpw : WordAt st.data.dmem (slot F 112) 8 p.toNat)
    (hl : c ≠ 0 → (p, n) ∈ σ.live) :
    Eventually (step1 Host.exe) (XdOut k 7 rt S m0 F hb σ st.data.dmem c (p, n) (reg st.data .rbx) (reg st.data .r14)) st := by
  have hwf := xd_wf hy hr (Host.addrOf (k + 7)).toBitVec
  have hm0 := xd_match hr hrsp (Host.addrOf (k + 7)).toBitVec
  have hcv := xd_cond (ret := (Host.addrOf (k + 7)).toBitVec) (o := 104) hc hcw
  refine walk_then hp (hX.w44.trans wXd44) hwf.toWFRo ⟨trivial, rfl, trivial⟩ hpc hm0 ⟨?_, ?_, trivial⟩
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [hcv] at hc1
    exact .done _ ⟨hpc', (hm'.regs .rsp _ rfl).trans (fb_add8 F), hm'.df.trans hdf, hm'.regs .rbx _ rfl, hm'.regs .r14 _ rfl,
      .inl ⟨of_decide_eq_true hc1, hm'.dmem_eq hwf rfl⟩⟩
  · rintro ⟨d1, pc1⟩ ⟨hm1, ⟨hc1, -⟩, hpc1, hret1⟩
    rw [hcv] at hc1
    have hc0 : c ≠ 0 := of_decide_eq_false hc1
    have hrsp1 : rspOf d1 = F - 8#64 := (hm1.regs .rsp (.ptr 0 0) rfl).trans (add_ofInt_zero _)
    have hrdi : reg d1 .rdi = p := by
      refine (hm1.regs .rdi (.load 0 120 8) rfl).trans ?_
      show (xdEnv st.data F (Host.addrOf (k + 7)).toBitVec).load 0 (112 + 8) 8 = p
      rw [frame_load rfl rfl hpw, ofNat_toNat']
    refine xd_free hfree hy hr hpc1 hrsp1 (hm1.df.trans hdf) (hm1.kept hwf) (xd_push hm1 hwf rfl rfl) hrdi
      (hl hc0) fun st2 σ' h1 h2 h3 h4 x hr2 ↦ .done _ ⟨h1.trans hret1, h2, h4,
        (h3 .rbx rfl).trans (hm1.regs .rbx _ rfl), (h3 .r14 rfl).trans (hm1.regs .r14 _ rfl), .inr ⟨hc0, σ', x, hr2⟩⟩

/-- **The tasks' free** (`.LBB507_103`, directive 7 of `xDropSeg`, `cmpq $0, 56(%rsp)`): their capacity `c` at `F + 56`, their
pointer `p` at `F + 64`; to `.LBB507_105` (directive 13), with `free` of the live block `(p, n)` unless `c` is `0`. -/
theorem xd_103G {seg : List Directive} (hX : XDropCode seg) {k : Nat} (hp : Placed seg k) (hfree : FreeSpec rt S) (hy : RHyp S F (fun _ ↦ False) hb) {σ : RtState}
    {st : MachineState} (hr : RsRt rt S m0 F (fun _ ↦ False) hb σ st.data.dmem) (hpc : st.pc = Host.addrOf (k + 7))
    (hrsp : reg st.data .rsp = F) (hdf : st.data.df = false) {c : Nat} {p : BitVec 64} {n : Nat} (hc : c < 2 ^ 64)
    (hcw : WordAt st.data.dmem (slot F 56) 8 c) (hpw : WordAt st.data.dmem (slot F 64) 8 p.toNat)
    (hl : c ≠ 0 → (p, n) ∈ σ.live) :
    Eventually (step1 Host.exe) (XdOut k 13 rt S m0 F hb σ st.data.dmem c (p, n) (reg st.data .rbx) (reg st.data .r14)) st := by
  have hwf := xd_wf hy hr (Host.addrOf (k + 13)).toBitVec
  have hm0 := xd_match hr hrsp (Host.addrOf (k + 13)).toBitVec
  have hcv := xd_cond (ret := (Host.addrOf (k + 13)).toBitVec) (o := 56) hc hcw
  refine walk_then hp (hX.w103.trans wXd103) hwf.toWFRo ⟨trivial, rfl, trivial⟩ hpc hm0 ⟨?_, ?_, trivial⟩
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [hcv] at hc1
    exact .done _ ⟨hpc', (hm'.regs .rsp _ rfl).trans (fb_add8 F), hm'.df.trans hdf, hm'.regs .rbx _ rfl, hm'.regs .r14 _ rfl,
      .inl ⟨of_decide_eq_true hc1, hm'.dmem_eq hwf rfl⟩⟩
  · rintro ⟨d1, pc1⟩ ⟨hm1, ⟨hc1, -⟩, hpc1, hret1⟩
    rw [hcv] at hc1
    have hc0 : c ≠ 0 := of_decide_eq_false hc1
    have hrsp1 : rspOf d1 = F - 8#64 := (hm1.regs .rsp (.ptr 0 0) rfl).trans (add_ofInt_zero _)
    have hrdi : reg d1 .rdi = p := by
      refine (hm1.regs .rdi (.load 0 72 8) rfl).trans ?_
      show (xdEnv st.data F (Host.addrOf (k + 13)).toBitVec).load 0 (64 + 8) 8 = p
      rw [frame_load rfl rfl hpw, ofNat_toNat']
    refine xd_free hfree hy hr hpc1 hrsp1 (hm1.df.trans hdf) (hm1.kept hwf) (xd_push hm1 hwf rfl rfl) hrdi
      (hl hc0) fun st2 σ' h1 h2 h3 h4 x hr2 ↦ .done _ ⟨h1.trans hret1, h2, h4,
        (h3 .rbx rfl).trans (hm1.regs .rbx _ rfl), (h3 .r14 rfl).trans (hm1.regs .r14 _ rfl), .inr ⟨hc0, σ', x, hr2⟩⟩

/-- **`dst`'s free** (`xd_44G` at the `XOR` table's code). -/
theorem xd_44 {k : Nat} (hp : Placed xDropSeg k) (hfree : FreeSpec rt S) (hy : RHyp S F (fun _ ↦ False) hb) {σ : RtState}
    {st : MachineState} (hr : RsRt rt S m0 F (fun _ ↦ False) hb σ st.data.dmem) (hpc : st.pc = Host.addrOf (k + 2))
    (hrsp : reg st.data .rsp = F) (hdf : st.data.df = false) {c : Nat} {p : BitVec 64} {n : Nat} (hc : c < 2 ^ 64)
    (hcw : WordAt st.data.dmem (slot F 104) 8 c) (hpw : WordAt st.data.dmem (slot F 112) 8 p.toNat)
    (hl : c ≠ 0 → (p, n) ∈ σ.live) :
    Eventually (step1 Host.exe) (XdOut k 7 rt S m0 F hb σ st.data.dmem c (p, n) (reg st.data .rbx) (reg st.data .r14)) st :=
  xd_44G ⟨rfl, rfl⟩ hp hfree hy hr hpc hrsp hdf hc hcw hpw hl

/-- **The tasks' free** (`xd_103G` at the `XOR` table's code). -/
theorem xd_103 {k : Nat} (hp : Placed xDropSeg k) (hfree : FreeSpec rt S) (hy : RHyp S F (fun _ ↦ False) hb) {σ : RtState}
    {st : MachineState} (hr : RsRt rt S m0 F (fun _ ↦ False) hb σ st.data.dmem) (hpc : st.pc = Host.addrOf (k + 7))
    (hrsp : reg st.data .rsp = F) (hdf : st.data.df = false) {c : Nat} {p : BitVec 64} {n : Nat} (hc : c < 2 ^ 64)
    (hcw : WordAt st.data.dmem (slot F 56) 8 c) (hpw : WordAt st.data.dmem (slot F 64) 8 p.toNat)
    (hl : c ≠ 0 → (p, n) ∈ σ.live) :
    Eventually (step1 Host.exe) (XdOut k 13 rt S m0 F hb σ st.data.dmem c (p, n) (reg st.data .rbx) (reg st.data .r14)) st :=
  xd_103G ⟨rfl, rfl⟩ hp hfree hy hr hpc hrsp hdf hc hcw hpw hl

end

end

#guard_axioms got_free_byte
#guard_axioms XFree.frees
#guard_axioms XFrees.off
#guard_axioms XFree.off
#guard_axioms XFree.rsRt
#guard_axioms xd_free
#guard_axioms mulDropCode
#guard_axioms setDropCode
#guard_axioms xd_44G
#guard_axioms xd_103G
#guard_axioms xd_44
#guard_axioms xd_103

end ProverX64V3Clmul.Trace.Append.Body
