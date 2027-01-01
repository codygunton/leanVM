module

public import ProverAsm.Runtime.ClaimAlloc
public import ProverAsm.Runtime.ClaimTls
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.WalkIn
public import Elf.X64.Sym.Cfg.Frame
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SlotSlicesClosure0Closure1
public import ProverAsm.Runtime.LibcWitness.Steps
public import ProverAsm.Runtime.X64.CallRule
public import ProverAsm.Runtime.X64.ClaimEnds
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `slot_slices`' claims: the claim's bytes and its walks

The trampoline of `open::slot_slices`' `fold_reduce` (`SlotSlicesClosure0Closure1`). A claim on the tasks `start` to `stop` finds its worker's
slot by `WORKER_ID`, allocates the slot's vector of `64 slots` unreduced sums at the worker's first claim, and adds each task to it.

- `Ctx`: one claim, with the addresses that the job's environment holds. `Ctx.Ok`: what its entry gives.
- `Ctx.env`, `Regs`: a walk's environment: region 0 is the frame with the slot of a call's return address, `5384` bytes from `Ctx.B`; the
  others are bytes that the claim only reads (`Ctx.Fix`), its slot, or its vector.
- `Mem`: the memory of the body that every step keeps: the fixed bytes, the saved registers, the return address, the claim's end.
- `sliceCalls`: the call whose failure is the claim's only stop. `Ctx.memset`: a call of `memset` inside a segment.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotSlices

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.SlotSlicesClosure0Closure1

@[expose] public section

/-- One claim of the job, entered at `m0`: worker `w`'s, on the tasks `start` to `stop`; its bytes `R` and `W`; the addresses of the
environment: the closure's data word, the slots' array `arr` of `T` slots, and the words to the count `slots` and to the task's
environment `cenv`. -/
structure Ctx where
  rt : Runtime
  S : Nat
  S' : Nat
  m0 : MachineData
  tb : BitVec 64
  w : Nat
  start : Nat
  stop : Nat
  T : Nat
  slots : Nat
  R : BitVec 64 → Prop
  W : BitVec 64 → Prop
  data : BitVec 64
  sv : BitVec 64
  cl : BitVec 64
  arr : BitVec 64
  p1 : BitVec 64
  p2 : BitVec 64
  p3 : BitVec 64
  c2 : BitVec 64
  cenv : BitVec 64
  stp : MachineState → Prop

namespace Ctx
variable (x : Ctx)

/-- The frame's base: where a call from the body puts its return address. -/
def B : BitVec 64 := rspOf x.m0 - BitVec.ofNat 64 5376

/-- The worker's slot, `128` bytes apart from the next. -/
def sl : BitVec 64 := x.arr + BitVec.ofNat 64 (128 * x.w)

/-- The bytes of the slot's vector. -/
abbrev len : Nat := 3072 * x.slots

/-- The environment's words: an object, an offset, the word's value. -/
def ws : List (BitVec 64 × Nat × Nat) :=
  [(x.data, 0, x.sv.toNat), (x.data, 8, x.cl.toNat), (x.sv, 0, x.arr.toNat), (x.sv, 8, 1), (x.sv, 16, x.T), (x.cl, 8, x.p1.toNat),
    (x.cl, 16, x.c2.toNat), (x.p1, 0, x.p2.toNat), (x.p2, 0, x.p3.toNat), (x.p3, 0, x.slots), (x.c2, 0, x.cenv.toNat)]

/-- The environment's objects. -/
def objs : List (BitVec 64 × Nat) :=
  [(x.data, 16), (x.sv, 24), (x.cl, 24), (x.p1, 8), (x.p2, 8), (x.p3, 8), (x.c2, 8)]

section
variable [Kraken.Labels]

abbrev rd (bs : List (BitVec 64 × Nat)) : BitVec 64 → Prop := AllocRd x.S x.R x.W x.m0 bs
abbrev wr (bs : List (BitVec 64 × Nat)) : BitVec 64 → Prop := AllocWr x.S x.W x.m0 bs

/-- What the claim only reads. -/
def Fix (q : BitVec 64) : Prop := x.R q ∨ HeapGot q

/-- The bytes of the claim that the segments may leave changed. -/
abbrev Ran (bs : List (BitVec 64 × Nat)) (d d' : DataMem) : Prop := ProverAsm.Runtime.Ran x.S x.W x.m0 bs d d'

end

/-- A step inside a segment of the claim while it holds the blocks `bs`. -/
abbrev tr [Host] (bs : List (BitVec 64 × Nat)) : MachineState → (MachineState → Prop) → Prop := RunStepIn Host.exe x.rt.loose (x.rd bs) (x.wr bs)

end Ctx

/-- The constants of the transposes' masks: `1/8` of the bits each. -/
def lits : List (Label × BitVec 64) :=
  [(".LCPI256_8", 47851476196393130#64), (".LCPI256_9", 225176545447116#64), (".LCPI256_10", 4042322160#64)]

/-- **What the claim's entry gives.** -/
structure Ctx.Ok [Kraken.Labels] (x : Ctx) : Prop where
  stack : StackOk x.m0 x.S
  room : 5376 + 8 + x.S' ≤ x.S
  budget : x.rt.budget ≤ x.S'
  df : CallRule x.m0
  rdi : reg x.m0 .rdi = x.data
  rsi : (reg x.m0 .rsi).toNat = x.start
  rdx : (reg x.m0 .rdx).toNat = x.stop
  lt : x.start < x.stop
  words : ∀ p ∈ x.ws, WordAt x.m0.dmem (p.1 + BitVec.ofNat 64 p.2.1) 8 p.2.2
  obj : ∀ r ∈ x.objs, Mapped x.m0.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ ∀ i < r.2, x.R (r.1 + BitVec.ofNat 64 i)
  idx : NoWrap (addrOf workerIdTlsIndexLabel) 16 ∧ (∀ q, InRange (addrOf workerIdTlsIndexLabel) 16 q → x.R q) ∧
    WordAt x.m0.dmem (addrOf workerIdTlsIndexLabel + 8#64) 8 0
  num : WordAt x.m0.dmem (x.tb + addrOf workerIdDtpoffLabel) 8 x.w ∧ NoWrap (x.tb + addrOf workerIdDtpoffLabel) 8 ∧
    ∀ i < 8, x.R (x.tb + addrOf workerIdDtpoffLabel + BitVec.ofNat 64 i)
  lit : ∀ l ∈ lits, WordAt x.m0.dmem (addrOf l.1) 8 l.2.toNat ∧ NoWrap (addrOf l.1) 8 ∧ ∀ i < 8, x.R (addrOf l.1 + BitVec.ofNat 64 i)
  got : GotSeen x.m0 x.S
  fix : ∀ q, x.Fix q → ¬ scratchRet x.m0 x.S q ∧ ¬ x.W q
  wstk : ∀ q, x.W q → ¬ scratchRet x.m0 x.S q
  slot : Mapped x.m0.dmem x.sl 24 ∧ NoWrap x.sl 24 ∧ ∀ i < 24, x.W (x.sl + BitVec.ofNat 64 i)
  pos : 0 < x.slots
  small : x.slots < 3002399751580331
  worker : x.w < x.T

/-- **The call whose failure is the claim's only stop**: `malloc` of the slot's vector. -/
def sliceCalls [Host] (k : Nat) : List LibSite := [.c "malloc" (Host.addrOf (k + 526)) VecExit]

/-- The saved registers' places in the frame. -/
def savedW : List (Nat × Reg64) := [(5328, .rbx), (5336, .r12), (5344, .r13), (5352, .r14), (5360, .r15), (5368, .rbp)]

/-- **The memory of the body that every step keeps.** -/
structure Mem [Kraken.Labels] (x : Ctx) (d : DataMem) : Prop where
  fr : Mapped d x.B 5384
  stk : ∀ q, scratchRet x.m0 x.S q → (d.get? q).isSome
  fix : ∀ q, x.Fix q → d.get? q = x.m0.dmem.get? q
  top : ∀ p ∈ savedW, WordAt d (x.B + BitVec.ofNat 64 p.1) 8 (reg x.m0 p.2).toNat
  ret : ∀ i < 8, d.get? (x.B + BitVec.ofNat 64 (5376 + i)) = x.m0.dmem.get? (x.B + BitVec.ofNat 64 (5376 + i))
  stop : WordAt d (x.B + BitVec.ofNat 64 24) 8 x.stop

/-- A walk's environment at `m`: the frame, then the regions `rs`. -/
def Ctx.env (x : Ctx) (m : MachineData) (rs : List (BitVec 64 × Nat)) (ro : List Nat) (ret : BitVec 64) : Env :=
  { Env.ofMachine m ((x.B, 5384) :: rs) (fun _ ↦ 0) ret with roRegions := ro }

/-- A region of a walk: data memory of the claim, off its stack. -/
structure RegOk [Kraken.Labels] (x : Ctx) (bs : List (BitVec 64 × Nat)) (d : DataMem) (r : BitVec 64 × Nat) : Prop where
  pos : 0 < r.2
  mapped : Mapped d r.1 r.2
  noWrap : NoWrap r.1 r.2
  rd : ∀ i < r.2, x.rd bs (r.1 + BitVec.ofNat 64 i)
  off : ∀ i < r.2, ¬ scratchRet x.m0 x.S (r.1 + BitVec.ofNat 64 i)

/-- **The regions of a walk**: the frame's bytes are data memory; each other region is only read (`ro`), or the claim's to write and apart from the others. -/
structure Regs [Kraken.Labels] (x : Ctx) (bs : List (BitVec 64 × Nat)) (d : DataMem) (rs : List (BitVec 64 × Nat)) (ro : List Nat) : Prop where
  fr : Mapped d x.B 5384
  each : ∀ r ∈ rs, RegOk x bs d r
  ro0 : 0 ∉ ro
  ro : ∀ i r, rs[i]? = some r → i + 1 ∈ ro ∨ ((∀ j < r.2, x.wr bs (r.1 + BitVec.ofNat 64 j) ∧ ¬ x.Fix (r.1 + BitVec.ofNat 64 j)) ∧
    ∀ j r', j ≠ i → rs[j]? = some r' → Apart r.1 r.2 r'.1 r'.2)

/-- The body's state: RSP the frame's base. -/
def frS : SState := init [5384] [(.rsp, .ptr 0 8)]

/-- The jumps of the code. -/
def jt : List (Nat × Nat) := jumpTable code

end

public section

section
variable [Kraken.Labels] {x : Ctx}

namespace Ctx.Ok
variable (hx : x.Ok)
include hx

theorem B_toNat : x.B.toNat = (rspOf x.m0).toNat - 5376 ∧ x.S ≤ (rspOf x.m0).toNat ∧ (rspOf x.m0).toNat + 8 ≤ 2 ^ 64 ∧ 5384 + x.S' ≤ x.S := by
  obtain ⟨h1, h2, -⟩ := hx.stack
  have := hx.room
  have hr := (rspOf x.m0).isLt
  refine ⟨?_, h1, h2, by omega⟩
  unfold Ctx.B
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The count of the slots is a word. -/
theorem slots_lt : x.slots < 2 ^ 64 := Nat.lt_trans hx.small (by decide)

theorem lo_toNat : (rspOf x.m0 - BitVec.ofNat 64 x.S).toNat = (rspOf x.m0).toNat - x.S := by
  obtain ⟨-, h1, h2, -⟩ := hx.B_toNat
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem fr_nw : NoWrap x.B 5384 := by
  obtain ⟨e, h1, h2, h3⟩ := hx.B_toNat
  unfold NoWrap
  omega

theorem stk_iff {q : BitVec 64} : scratchRet x.m0 x.S q ↔ (rspOf x.m0).toNat - x.S ≤ q.toNat ∧ q.toNat < (rspOf x.m0).toNat + 8 := by
  obtain ⟨e, h1, h2, h3⟩ := hx.B_toNat
  unfold scratchRet
  rw [Sym.inRange_iff (by rw [hx.lo_toNat]; omega), hx.lo_toNat]
  omega

theorem fr_iff {q : BitVec 64} : InRange x.B 5384 q ↔ x.B.toNat ≤ q.toNat ∧ q.toNat < x.B.toNat + 5384 := Sym.inRange_iff hx.fr_nw

theorem fr_stk {q : BitVec 64} (h : InRange x.B 5384 q) : scratchRet x.m0 x.S q := by
  obtain ⟨e, h1, h2, h3⟩ := hx.B_toNat
  rw [hx.fr_iff] at h
  rw [hx.stk_iff]
  omega

theorem fr_at {i : Nat} (hi : i < 5384) : (x.B + BitVec.ofNat 64 i).toNat = x.B.toNat + i ∧ InRange x.B 5384 (x.B + BitVec.ofNat 64 i) := by
  have := hx.fr_nw
  unfold NoWrap at this
  exact ⟨Sym.toNat_add_ofNat _ _ (by omega), inRange_ofNat hi (by decide)⟩

theorem fix_fr {q : BitVec 64} (h : x.Fix q) : ¬ InRange x.B 5384 q := fun h' ↦ (hx.fix q h).1 (hx.fr_stk h')

/-- A callee's stack below the frame. -/
theorem low {m : MachineData} (h : rspOf m = x.B) {q : BitVec 64} (hq : scratch m x.S' q) : scratchRet x.m0 x.S q ∧ ¬ InRange x.B 5384 q := by
  obtain ⟨e, h1, h2, h3⟩ := hx.B_toNat
  have e' : (rspOf m - BitVec.ofNat 64 x.S').toNat = x.B.toNat - x.S' := by
    rw [h, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  unfold scratch at hq
  rw [Sym.inRange_iff (by omega), e'] at hq
  rw [hx.stk_iff, hx.fr_iff]
  omega

/-- The calling rule at a call from the frame's base. -/
theorem rule {m : MachineData} (h : rspOf m = x.B) (hd : m.df = false) : CallRule m := by
  obtain ⟨e, h1, h2, h3⟩ := hx.B_toNat
  have h4 := hx.df.align
  exact .of (by rw [h]; omega) hd

theorem heapCall {st : MachineState} (h : rspOf st.data = x.B) (hdf : CallRule st.data)
    (hm : ∀ q, scratchRet x.m0 x.S q → (st.data.dmem.get? q).isSome) : HeapCall x.rt x.S x.S' x.m0 st := by
  obtain ⟨e, h1, h2, h3⟩ := hx.B_toNat
  have e' : (rspOf st.data - BitVec.ofNat 64 x.S').toNat = x.B.toNat - x.S' := by
    rw [h, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have sub : ∀ q, scratchRet st.data x.S' q → scratchRet x.m0 x.S q := fun q hq ↦ by
    unfold scratchRet at hq
    rw [Sym.inRange_iff (by omega), e'] at hq
    rw [hx.stk_iff]
    omega
  exact ⟨hx.budget, ⟨by rw [h]; omega, by rw [h]; omega, fun i hi ↦ hm _ (sub _ (inRange_ofNat hi (by omega)))⟩, sub, hdf⟩

end Ctx.Ok

/-! ## The memory that stays -/

/-- **`Mem` across a change**: of the frame below the saved registers but for the claim's end, and of bytes neither fixed nor the frame's. -/
theorem Mem.step (hx : x.Ok) {d d' : DataMem} (h : Mem x d) (hk : Kept d d') {Z : BitVec 64 → Prop} (hs : SameOutside d d' Z)
    (hZ : ∀ q, Z q → (∃ i, i < 5328 ∧ (i < 24 ∨ 32 ≤ i) ∧ q = x.B + BitVec.ofNat 64 i) ∨ (¬ InRange x.B 5384 q ∧ ¬ x.Fix q)) : Mem x d' := by
  have key : ∀ i, i < 5384 → (5328 ≤ i ∨ 24 ≤ i ∧ i < 32) → d'.get? (x.B + BitVec.ofNat 64 i) = d.get? (x.B + BitVec.ofNat 64 i) := fun i hi hi' ↦
    hs _ fun hq ↦ by
      obtain ⟨e, hr⟩ := hx.fr_at hi
      rcases hZ _ hq with ⟨j, hj, hj', e'⟩ | ⟨h1, -⟩
      · have := (hx.fr_at (i := j) (by omega)).1
        rw [← e', e] at this
        omega
      · exact h1 hr
  have word : ∀ {o v : Nat}, o + 8 ≤ 5384 → (5328 ≤ o ∨ 24 ≤ o ∧ o + 8 ≤ 32) → WordAt d (x.B + BitVec.ofNat 64 o) 8 v →
      WordAt d' (x.B + BitVec.ofNat 64 o) 8 v := fun h1 h2 hw ↦ hw.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact key _ (by omega) (by omega)
  refine ⟨fun i hi ↦ hk _ (h.fr i hi), fun q hq ↦ hk _ (h.stk q hq), fun q hq ↦ (hs q fun hz ↦ ?_).trans (h.fix q hq), fun p hp ↦ ?_, fun i hi ↦ ?_, word (by decide) (by decide) h.stop⟩
  · rcases hZ q hz with ⟨j, hj, -, rfl⟩ | ⟨-, h2⟩
    · exact hx.fix_fr hq (hx.fr_at (by omega)).2
    · exact h2 hq
  · have : 5328 ≤ p.1 ∧ p.1 + 8 ≤ 5384 := by revert p; decide
    exact word this.2 (.inl this.1) (h.top p hp)
  · exact (key _ (by omega) (by omega)).trans (h.ret i hi)

/-- `Mem` where the claim's own bytes agree. -/
theorem Mem.agree {d d' : DataMem} (h : Mem x d) (hk : ∀ q, scratchRet x.m0 x.S q → (d'.get? q).isSome)
    (ha : ∀ q, x.Fix q ∨ InRange x.B 5384 q → d'.get? q = d.get? q) : Mem x d' := by
  have at' : ∀ i < 5384, d'.get? (x.B + BitVec.ofNat 64 i) = d.get? (x.B + BitVec.ofNat 64 i) := fun i hi ↦ ha _ (.inr (inRange_ofNat hi (by decide)))
  refine ⟨fun i hi ↦ by rw [at' i hi]; exact h.fr i hi, hk, fun q hq ↦ (ha q (.inl hq)).trans (h.fix q hq), fun p hp ↦ (h.top p hp).of_agree fun i hi ↦ ?_,
    fun i hi ↦ (at' _ (by omega)).trans (h.ret i hi), h.stop.of_agree fun i hi ↦ ?_⟩
  · have : p.1 + 8 ≤ 5384 := by revert p; decide
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact at' _ (by omega)
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact at' _ (by omega)

section
variable (hx : x.Ok) {d : DataMem} (hf : ∀ q, x.Fix q → d.get? q = x.m0.dmem.get? q) {bs : List (BitVec 64 × Nat)}
include hx hf

/-- A region that the claim only reads. -/
theorem Ctx.Ok.roR {a : BitVec 64} {n : Nat} (hn : 0 < n) (hm : Mapped x.m0.dmem a n) (hw : NoWrap a n)
    (hr : ∀ i < n, x.Fix (a + BitVec.ofNat 64 i)) : RegOk x bs d (a, n) where
  pos := hn
  mapped i hi := by rw [hf _ (hr i hi)]; exact hm i hi
  noWrap := hw
  rd i hi := (hr i hi).elim .inl fun h ↦ .inr (.inr (.inr (.inl h)))
  off i hi := (hx.fix _ (hr i hi)).1

theorem Ctx.Ok.objR {r : BitVec 64 × Nat} (hr : r ∈ x.objs) : RegOk x bs d r := by
  obtain ⟨h1, h2, h3⟩ := hx.obj r hr
  exact hx.roR hf (by simp only [Ctx.objs, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.succ_pos _)
    h1 h2 fun i hi ↦ .inl (h3 i hi)

theorem Ctx.Ok.numR : RegOk x bs d (x.tb + addrOf workerIdDtpoffLabel, 8) :=
  hx.roR hf (by decide) hx.num.1.1 hx.num.2.1 fun i hi ↦ .inl (hx.num.2.2 i hi)

theorem Ctx.Ok.litR {l : Label × BitVec 64} (hl : l ∈ lits) : RegOk x bs d (addrOf l.1, 8) ∧ WordAt d (addrOf l.1) 8 l.2.toNat := by
  obtain ⟨h1, h2, h3⟩ := hx.lit l hl
  exact ⟨hx.roR hf (by decide) h1.1 h2 fun i hi ↦ .inl (h3 i hi), h1.of_agree fun i hi ↦ hf _ (.inl (h3 i hi))⟩

theorem Ctx.Ok.gotR {l : Label} (hl : l ∈ runtimeSyms) (hne : l ≠ "__tls_get_addr") :
    RegOk x bs d (gotAddr l, 8) ∧ WordAt d (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat := by
  obtain ⟨h1, h2⟩ := hx.got.1 l hl
  have h3 : ∀ i < 8, x.Fix (gotAddr l + BitVec.ofNat 64 i) := fun i hi ↦ .inr ⟨l, hl, hne, inRange_ofNat hi (by decide)⟩
  exact ⟨hx.roR hf (by decide) h1.1 h2 h3, h1.of_agree fun i hi ↦ hf _ (h3 i hi)⟩

/-- A word of the environment. -/
theorem Ctx.Ok.envW {p : BitVec 64 × Nat × Nat} (hp : p ∈ x.ws) (r : BitVec 64 × Nat) (hr : r ∈ x.objs) (hb : p.1 = r.1) (ho : p.2.1 + 8 ≤ r.2) :
    WordAt d (p.1 + BitVec.ofNat 64 p.2.1) 8 p.2.2 := (hx.words p hp).of_agree fun i hi ↦ hf _ (.inl (by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hb]; exact (hx.obj r hr).2.2 _ (by omega)))

end

/-- The stack is data memory at the entry. -/
theorem Ctx.Ok.stk0 (hx : x.Ok) {q : BitVec 64} (hq : scratchRet x.m0 x.S q) : (x.m0.dmem.get? q).isSome := by
  have h := hx.stk_iff.1 hq
  have hlo := hx.lo_toNat
  obtain ⟨j, hj, rfl⟩ := addr_of_range (b := rspOf x.m0 - BitVec.ofNat 64 x.S) (a := q) (n := x.S + 8) (by omega)
    (by obtain ⟨-, h1, -, -⟩ := hx.B_toNat; omega)
  exact hx.stack.2.2 j hj

/-! ## Values -/

omit [Kraken.Labels] in
theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- `testq a, a` found zero. -/
theorem test_zero {env : Env} {a : Sym} (h : (SBool.cmp .eq .W64 (.bin .and .W64 a a) (.lit 0)).eval env = true) : a.eval env = 0 := by
  simpa [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply] using h

omit [Kraken.Labels] in
theorem ptr0 (a : BitVec 64) : a + BitVec.ofInt 64 0 = a := by simp

/-- A symbolic load of a word that memory holds. -/
theorem ld {env : Env} {r o v : Nat} {b : BitVec 64} (hb : env.base r = b) (h : WordAt env.mem0 (b + BitVec.ofNat 64 o) 8 v) :
    env.load r o 8 = BitVec.ofNat 64 v := LibcWitness.load_of_wordAt (by rw [hb]; exact h)

theorem ldW {env : Env} {r o : Nat} {b v : BitVec 64} (hb : env.base r = b) (h : WordAt env.mem0 (b + BitVec.ofNat 64 o) 8 v.toNat) :
    env.load r o 8 = v := by rw [ld hb h]; simp

omit [Kraken.Labels] in
theorem at0 {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : WordAt d (a + BitVec.ofNat 64 0) 8 v := by
  rwa [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a]

end

section
variable [Host] {k : Nat} {x : Ctx} {bs : List (BitVec 64 × Nat)}

/-! ## Walks -/

theorem Regs.wf (hx : x.Ok) {m : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} (h : Regs x bs m.dmem rs ro) :
    (x.env m rs ro ret).WFRo := by
  have hf : ∀ r ∈ rs, Apart x.B 5384 r.1 r.2 := fun r hr ↦ Classical.byContradiction fun hn ↦ by
    obtain ⟨a, h1, h2, h3⟩ := common_of_not_apart (by decide) (h.each r hr).pos hn
    obtain ⟨j, hj, rfl⟩ := addr_of_range h2 h3
    exact (h.each r hr).off j hj (hx.fr_stk (hx.fr_iff.2 h1))
  refine ⟨fun r b n hb ↦ ?_, fun r b n hb ↦ ?_, fun r r' b b' n n' hnr hne hb hb' ↦ ?_⟩
  · rcases List.mem_cons.mp (List.mem_of_getElem? hb) with e | e
    · cases e; exact hx.fr_nw
    · exact (h.each _ e).noWrap
  · rcases List.mem_cons.mp (List.mem_of_getElem? hb) with e | e
    · cases e; exact h.fr
    · exact (h.each _ e).mapped
  · cases r with
    | zero =>
      cases hb
      cases r' with
      | zero => exact absurd rfl hne
      | succ j => exact hf _ (List.mem_of_getElem? (i := j) hb')
    | succ i =>
      cases r' with
      | zero => cases hb'; exact (hf _ (List.mem_of_getElem? (i := i) hb)).symm
      | succ j => exact ((h.ro i _ hb).resolve_left hnr).2 j _ (fun e ↦ hne (by omega)) hb'

/-- **A walk of the claim's code**, by the steps of any relation `tr` that has the code's own steps on the segment's bytes. -/
theorem Regs.walkR {tr : MachineState → (MachineState → Prop) → Prop} (hl : ∀ s P, step1Acc (x.rd bs) (x.wr bs) Host.exe s P → tr s P) (hx : x.Ok) (hp : Placed code k) {cuts : List Nat} {i : Nat} {S : SState} {lv : List Leaf}
    {jt' : List (Nat × Nat)} (hw : run code jt' cuts i S = some lv) {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} {st : MachineState}
    (h : Regs x bs st.data.dmem rs ro) (hpc : st.pc = Host.addrOf (k + i)) (hm : Match (x.env st.data rs ro ret) S st.data)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (x.env st.data rs ro ret) k) lv) {P : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (x.env st.data rs ro ret) k st' → Eventually tr P st') lv) : Eventually tr P st := by
  obtain ⟨m, pc⟩ := st
  simp only at hpc
  subst hpc
  refine eventually_trans _ _ _ _ (Eventually.of_imp (fun s P h ↦ hl s P (step1Acc_iff.mpr h)) (run_reachesIn (Rd := x.rd bs) (Wr := x.wr bs) hp hw (h.wf hx)
    (fun _ h ↦ mem_of_allOf hret h) hm (fun r b n hb i hi ↦ ?_) fun r b n hb hr i hi ↦ ?_)) fun st ⟨lf, hlf, h⟩ ↦ mem_of_allOf cont hlf st h
  · rcases List.mem_cons.mp (List.mem_of_getElem? hb) with e | e
    · cases e; exact .inr (.inr (.inl (hx.fr_stk (inRange_ofNat hi (by decide)))))
    · exact (h.each _ e).rd i hi
  · cases r with
    | zero => cases hb; exact .inr (.inl (hx.fr_stk (inRange_ofNat hi (by decide))))
    | succ j => exact ((h.ro j _ hb).resolve_left hr).1 i hi |>.1

/-- **A walk inside a segment.** -/
theorem Regs.walk (hx : x.Ok) (hp : Placed code k) {cuts : List Nat} {i : Nat} {S : SState} {lv : List Leaf}
    {jt' : List (Nat × Nat)} (hw : run code jt' cuts i S = some lv) {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} {st : MachineState}
    (h : Regs x bs st.data.dmem rs ro) (hpc : st.pc = Host.addrOf (k + i)) (hm : Match (x.env st.data rs ro ret) S st.data)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (x.env st.data rs ro ret) k) lv) {P : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (x.env st.data rs ro ret) k st' → Eventually (x.tr bs) P st') lv) : Eventually (x.tr bs) P st :=
  h.walkR (fun _ _ h ↦ .inl (step1Acc_iff.mp h)) hx hp hw hpc hm hret cont

omit [Host] in
/-- A region's written range, as addresses. -/
theorem lim_at [Kraken.Labels] {env : Env} {lim : List (Nat × Nat × Nat)} {a : BitVec 64} (h : InLim env lim a) :
    ∃ q ∈ lim, ∃ b sz, env.regions[q.1]? = some (b, sz) ∧ ∃ i, q.2.1 ≤ i ∧ i < q.2.2 ∧ a = b + BitVec.ofNat 64 i := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  refine ⟨q, hq, b, sz, hb, a.toNat - b.toNat, by omega, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [Sym.toNat_add_ofNat _ _ (by have := a.isLt; omega)]
  omega

/-- What a walk wrote is the claim's to write. -/
theorem Regs.ran (hx : x.Ok) {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} (h : Regs x bs m.dmem rs ro)
    {S : SState} (hm : Match (x.env m rs ro ret) S m') {lim : List (Nat × Nat × Nat)} (hl : writesWithin S lim = true)
    (hb : lim.all (fun q ↦ !ro.contains q.1 && decide (q.2.2 ≤ (((x.B, 5384) :: rs)[q.1]?.map (·.2)).getD 0)) = true) : x.Ran bs m.dmem m'.dmem := by
  refine ⟨(hm.sameOutside_within (h.wf hx) hl).mono fun a ha ↦ ?_, hm.kept_ro (h.wf hx)⟩
  obtain ⟨q, hq, b, sz, hr, i, h1, h2, rfl⟩ := lim_at ha
  have hqb := List.all_eq_true.mp hb q hq
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hqb
  have hr' : ((x.B, 5384) :: rs)[q.1]? = some (b, sz) := hr
  rw [hr'] at hqb
  have hi : i < sz := Nat.lt_of_lt_of_le h2 hqb.2
  have hn : q.1 ∉ ro := fun h ↦ by
    have := hqb.1
    rw [List.contains_iff_mem.mpr h] at this
    exact absurd this (by decide)
  revert hr' hn
  cases q.1 with
  | zero => rintro hr' -; cases hr'; exact .inr (.inl (hx.fr_stk (inRange_ofNat hi (by decide))))
  | succ j => intro hr' hn; exact ((h.ro j _ hr').resolve_left hn).1 i hi |>.1

/-- The walk's regions where all but the frame are only read. -/
theorem Regs.of_ro {d : DataMem} {rs : List (BitVec 64 × Nat)} {ro : List Nat} (hf : Mapped d x.B 5384) (h : ∀ r ∈ rs, RegOk x bs d r)
    (hro : ro = List.range' 1 rs.length) : Regs x bs d rs ro := by
  subst hro
  refine ⟨hf, h, by simp, fun i r hi ↦ .inl ?_⟩
  have := (List.getElem?_eq_some_iff.mp hi).1
  simp only [List.mem_range'_1]
  omega

/-- What a walk of the body may write of the frame. -/
@[expose] def bodyLim (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q ↦ q.1 != 0 || decide (q.2.2 ≤ 5328) && (decide (q.2.2 ≤ 24) || decide (32 ≤ q.2.1))

/-- **A walk of the body keeps `Mem`.** -/
theorem Regs.keep (hx : x.Ok) {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} (h : Regs x bs m.dmem rs ro)
    (h0 : Mem x m.dmem) {S : SState} (hm : Match (x.env m rs ro ret) S m') {lim : List (Nat × Nat × Nat)} (hl : writesWithin S lim = true)
    (hb : bodyLim lim = true) (hr : lim.all (fun q ↦ !ro.contains q.1 && decide (q.2.2 ≤ (((x.B, 5384) :: rs)[q.1]?.map (·.2)).getD 0)) = true) :
    Mem x m'.dmem := by
  refine h0.step hx (hm.kept_ro (h.wf hx)) (hm.sameOutside_within (h.wf hx) hl) fun a ha ↦ ?_
  obtain ⟨q, hq, b, sz, hg, i, h1, h2, rfl⟩ := lim_at ha
  have hqb := List.all_eq_true.mp hr q hq
  have hqc := List.all_eq_true.mp hb q hq
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hqb
  have hg' : ((x.B, 5384) :: rs)[q.1]? = some (b, sz) := hg
  rw [hg'] at hqb
  have hi : i < sz := Nat.lt_of_lt_of_le h2 hqb.2
  have hn : q.1 ∉ ro := fun h ↦ by
    have := hqb.1
    rw [List.contains_iff_mem.mpr h] at this
    exact absurd this (by decide)
  revert hg' hn hqc
  cases q.1 with
  | zero =>
    rintro hqc hg' -
    cases hg'
    simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hqc
    exact .inl ⟨i, by omega, by omega, rfl⟩
  | succ j =>
    intro _ hg' hn
    have := ((h.ro j _ hg').resolve_left hn).1 i hi
    exact .inr ⟨fun hf ↦ (h.each _ (List.mem_of_getElem? (i := j) hg')).off i hi (hx.fr_stk hf), this.2⟩

/-- A walk keeps a byte that is not where it may write. -/
theorem Regs.same (hx : x.Ok) {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} (h : Regs x bs m.dmem rs ro)
    {S : SState} (hm : Match (x.env m rs ro ret) S m') {lim : List (Nat × Nat × Nat)} (hl : writesWithin S lim = true) {q : BitVec 64}
    (hq : ∀ p ∈ lim, ∀ b sz, ((x.B, 5384) :: rs)[p.1]? = some (b, sz) → ∀ i, p.2.1 ≤ i → i < p.2.2 → q ≠ b + BitVec.ofNat 64 i) :
    m'.dmem.get? q = m.dmem.get? q :=
  hm.sameOutside_within (h.wf hx) hl q fun ha ↦ by
    obtain ⟨p, hp, b, sz, hg, i, h1, h2, e⟩ := lim_at ha
    exact hq p hp b sz hg i h1 h2 e

/-- A walk that writes only the frame keeps a byte off the stack. -/
theorem Regs.same_off (hx : x.Ok) {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} (h : Regs x bs m.dmem rs ro)
    {S : SState} (hm : Match (x.env m rs ro ret) S m') (hl : writesWithin S [(0, 0, 5384)] = true) {q : BitVec 64}
    (hq : ¬ scratchRet x.m0 x.S q) : m'.dmem.get? q = m.dmem.get? q :=
  h.same hx hm hl fun p hp b sz hg i _ h2 e ↦ by
    cases List.mem_singleton.mp hp
    cases hg
    exact hq (e ▸ hx.fr_stk (hx.fr_at h2).2)

/-- A walk keeps a word of the frame that it does not write. -/
theorem Regs.word (hx : x.Ok) {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} (h : Regs x bs m.dmem rs ro)
    {S : SState} (hm : Match (x.env m rs ro ret) S m') {lim : List (Nat × Nat × Nat)} (hl : writesWithin S lim = true) {o v : Nat} (ho : o + 8 ≤ 5384)
    (hb : lim.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 5384) && (decide (q.2.2 ≤ o) || decide (o + 8 ≤ q.2.1))) = true)
    (hw : WordAt m.dmem (x.B + BitVec.ofNat 64 o) 8 v) : WordAt m'.dmem (x.B + BitVec.ofNat 64 o) 8 v :=
  hw.of_agree fun i hi ↦ h.same hx hm hl fun p hp b sz hg j h1 h2 e ↦ by
    have := List.all_eq_true.mp hb p hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    rw [this.1.1] at hg
    cases hg
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at e
    have e1 := (hx.fr_at (i := o + i) (by omega)).1
    rw [e, (hx.fr_at (i := j) (by omega)).1] at e1
    omega

theorem frame_known {m : MachineData} (h : rspOf m = x.B + 8#64) {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} :
    m.regs.get64 .rsp = (Sym.ptr 0 8).eval (x.env m rs ro ret) := h

/-- **A call of `memset`** of `n` bytes at `p`, taken inside a segment. -/
theorem Ctx.Ok.memset (hx : x.Ok) {st : MachineState} {p : BitVec 64} {n : Nat} (hpc : st.pc = Kraken.label! "memset") (hrsp : rspOf st.data = x.B)
    (hdf : st.data.df = false) (hrdi : reg st.data .rdi = p) (hrsi : reg st.data .rsi = 0) (hrdx : (reg st.data .rdx).toNat = n)
    (hstk : ∀ q, scratchRet x.m0 x.S q → (st.data.dmem.get? q).isSome) (hm : Mapped st.data.dmem p n) (hnw : NoWrap p n)
    (hap : Apart p n x.B 8) (hwr : ∀ q, InRange p n q → x.wr bs q) {P : MachineState → Prop}
    (cont : ∀ st2, st2.pc = retOf st.data → rspOf st2.data = x.B + 8#64 → (∀ r, calleeSaved r = true → reg st2.data r = reg st.data r) →
      st2.data.df = false → (∀ i < n, ¬ scratch st.data x.S' (p + BitVec.ofNat 64 i) → st2.data.dmem.get? (p + BitVec.ofNat 64 i) = some 0) →
      SameOutside st.data.dmem st2.data.dmem (fun q ↦ InRange p n q ∨ scratch st.data x.S' q) → Kept st.data.dmem st2.data.dmem →
      Eventually (x.tr bs) P st2) : Eventually (x.tr bs) P st := by
  have H := hx.heapCall hrsp (hx.rule hrsp hdf) hstk
  have hst : StackOk st.data 0 := by
    obtain ⟨-, h1, h2⟩ := H.stack
    refine ⟨Nat.zero_le _, h1, fun i hi ↦ ?_⟩
    have := hstk _ (hx.fr_stk (hx.fr_at (i := i) (by omega)).2)
    rwa [← hrsp, show rspOf st.data = rspOf st.data - BitVec.ofNat 64 0 by simp] at this
  subst hrdi hrdx
  refine .step _ _ (.inr (.inr (.inr (.inl ⟨x.S', hx.budget, hpc, ⟨hst, hm, hnw, by rw [hrsp]; exact hap⟩, H.stack, .loose H.df,
    fun q hq ↦ .inr (.inr (.inl (H.sub q hq))), fun q hq ↦ hq.elim (hwr q) fun h ↦ .inr (.inl (hx.low hrsp h).1), fun st2 h ↦ h⟩)))) ?_
  rintro st2 ⟨h1, h2, ⟨⟨d, ⟨-, hb, hs, hsv⟩, hd⟩, hk⟩, h3⟩
  refine cont st2 h1 (h2.trans (by rw [hrsp])) hsv.1 h3 (fun i hi hn ↦ ?_) (fun q hq ↦ ?_) hk
  · rw [hd _ hn]
    have := hb i (by simpa using hi)
    rw [this, List.getElem_replicate, show reg st.data .rsi = 0 from hrsi]
    rfl
  · exact (hd q fun h ↦ hq (.inr h)).trans (hs q fun h ↦ hq (.inl h))

end

end

end ProverX64V3Clmul.KeccakGkr.SlotSlices
