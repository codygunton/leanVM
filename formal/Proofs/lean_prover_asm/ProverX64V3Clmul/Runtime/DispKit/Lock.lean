module

public import ProverX64V3Clmul.Runtime.DispKit.Walk

/-!
# Inline pool dispatches: the dispatch lock's walk (x86-64)

From `POOL`'s test (`AtPool`, two tasks and two threads) a site's code takes `POOL` (initialized), the dispatch lock (free),
reads `GLOBAL_PANIC_COUNT` (`0`) and the poison byte (clear), and writes the job's words (the environment, region `0`'s
`DispSite.data`, or the register `DispSite.dataR` that holds it from before the head; the vtable `DispSite.vt`; the task count
`DispSite.nS`), the counter and `exited` `0`, the lock, and in the frame the slots of `DispSite.slots` the head did not write.
Then it opens the dispatch (`DispKit.Open`).

This module has the walk's state (`lockS`): region `0` the frame (`K.fsz` bytes from `c.base`, RSP its `16`), `1` `POOL`'s `12`
bytes, `2` `GLOBAL_PANIC_COUNT`, `3` the `Pool` (at `POOL`'s word); the slots' checks; and what `PubKeep` keeps of the head's memory.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (wroteAt)
open ProverX64V3Clmul.Trace (eval_load writesIn get?_of_unwritten apart_of_not_inRange apart_symm)
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll)

@[expose] public section

/-- At `POOL`'s test: region `0` the frame's `fsz` bytes (RSP its `16`), `1` `POOL`'s `12` bytes, `2`
`GLOBAL_PANIC_COUNT` (both read-only), `3` the `Pool` (at `POOL`'s word). -/
def lockS (fsz : Nat) : SState := initRo [1, 2] [fsz, 12, 8, 640] [(.rsp, .ptr 0 16)]
  [(poolLabel, 1), (globalPanicCountLabel, 2)] [] [(.load 1 0 8, 3, 0)]

namespace DVal

/-- The value the lock writes to a slot, in `lockS`'s regions: the dispatch lock's address, `0`. -/
def lockSym : DVal → Option Sym
  | .lock => some (.bin .add .W64 (.load 1 0 8) (.lit 536))
  | .zero => some (.lit 0)
  | _ => none

/-- The register a slot keeps from the head (`.kept r`), which the lock's walk may store from
the register itself when the head's walk names it (`lockSlotOk`). -/
def keptReg : DVal → Option Reg64
  | .kept r => some r
  | _ => none

theorem keptReg_eq {v : DVal} {r : Reg64} (h : v.keptReg = some r) : v = .kept r := by
  cases v <;> simp only [keptReg, reduceCtorEq, Option.some.injEq] at h
  rw [h]

end DVal

/-- The job's word the lock writes, in `lockS`'s regions: the register `DispSite.dataR`, else the
address `.ptr 0 data`. -/
def DispSite.dataSym (K : DispSite) : Sym :=
  match K.dataR with
  | some r => .reg r
  | none => .ptr 0 K.data

/-- The `w` bytes at region `0`'s `o` lie in the frame's `(K.fsz - 8)` bytes above the calls' slot and in
none of the site's slots. -/
def frameFree (K : DispSite) (o w : Nat) : Bool :=
  decide (16 ≤ o ∧ o + w ≤ (K.fsz - 8)) && K.slots.all fun s ↦ decide (s.1 + s.2.1 ≤ o ∨ o + w ≤ s.1)

/-- `s` at the walks' starts holds the head's `t`: a register the head's walk names with `t`
(`rs`), or the frame word `t` off the slots. -/
def symOk (K : DispSite) (rs : List (Reg64 × Sym)) : Sym → Sym → Bool
  | .reg r, t => rs.any fun p ↦ decide (p.1 = r) && decide (p.2 = t)
  | .load r o w, t => decide (t = .load r o w) && decide (r = 0) && decide (w = 8) && frameFree K o 8
  | _, _ => false

/-- The task count at the walks' starts (`DispSite.nC`) holds the head's (`nS`); the registers the
inline path's test reads (`zR`) are the head's walk's (`rs`). -/
def nOk (K : DispSite) (rs : List (Reg64 × Sym)) : Bool :=
  symOk K rs K.nC K.nS && K.zR.all fun r ↦ rs.any fun p ↦ decide (p.1 = r.1) && decide (p.2 = r.2)

/-- The slots the head did not write. -/
def DispSite.lslots (K : DispSite) : List (Nat × Nat × DVal) := K.slots.filter (· ∉ K.hslots)

/-- **A slot the lock writes**, the slot `s` in `mem`: the value `DVal.lockSym` names, or
`IN_TASK`'s address from a register the head's walk names `itS` (`rs`, so `AtPool.regs`), or a
register kept from the head (`.kept r`) stored from `r`, which the head's walk names unchanged
(`(r, .reg r) ∈ rs`, so `AtPool.regs`). -/
def lockSlotOk (K : DispSite) (rs : List (Reg64 × Sym)) (s : Nat × Nat × DVal) (mem : List Write) :
    Bool :=
  match s.2.2.lockSym with
  | some v => wroteAt 0 s.1 s.2.1 v mem
  | none => (decide (s.2.2 = .it) &&
    rs.any fun q ↦ decide (q.2 = K.itS) && wroteAt 0 s.1 s.2.1 (.reg q.1) mem) ||
    match s.2.2.keptReg with
    | some r => rs.any (fun q ↦ decide (q = (r, Sym.reg r))) && wroteAt 0 s.1 s.2.1 (.reg r) mem
    | none => false

/-- No write to region `r`'s `w` bytes at `o`. -/
def unwritten (r o w : Nat) (mem : List Write) : Bool :=
  (List.range w).all fun i ↦ (findWrite r (o + i) mem).isNone

/-- The site's slots: in the frame's `(K.fsz - 8)` bytes above the calls' slot, of `8` bytes or `0`. -/
def slotsOk (K : DispSite) : Bool :=
  K.slots.all fun s ↦ decide (16 ≤ s.1 ∧ s.1 + s.2.1 ≤ (K.fsz - 8) ∧ 0 < s.2.1 ∧ s.2.1 ≤ 8)

section
variable [Host]

/-- The lock's environment over a machine's data. -/
def lockEnv [Kraken.Labels] (K : DispSite) (c : DispCtx) (d : MachineData) : Env :=
  { Env.ofMachine d [(c.base, K.fsz), (addrOf poolLabel, 12), (addrOf globalPanicCountLabel, 8),
    (c.X.p, 640)] with roRegions := [1, 2] }

end

end

/-! ## Memory from the head -/

public section

variable [Host] {c : DispCtx} {K : DispSite} {lines : Nat → BitVec 64 × Nat} {σc : RtState} {d0 : MachineData} {d : DataMem}

omit [Host] in
/-- `IN_TASK` is a shared byte of the dispatch. -/
theorem shared_it [Kraken.Labels] {X : DispPool}
    {lines : Nat → BitVec 64 × Nat} {d : DataMem} {q : BitVec 64} (h : q = X.it) :
    X.Shared lines d q := by
  subst h
  exact Or.inl (Or.inr (Or.inl (by unfold InRange; simp)))

/-- The frame byte at region `0`'s `o` is in none of the site's slots. -/
@[expose] def OffSlots (K : DispSite) (c : DispCtx) (o : Nat) : Prop :=
  ∀ s ∈ K.slots, ¬InRange (c.base + BitVec.ofNat 64 s.1) s.2.1 (c.base + BitVec.ofNat 64 o)

/-- **A frame byte from offset `16`, off the site's slots, is none of the dispatch's writes.** -/
theorem notDispW_frame (hI : HeadInv K c σc lines d0) {o : Nat}
    (h16 : 16 ≤ o) (ho : o < K.fsz) (hs : OffSlots K c o) :
    ¬DispW K c d0 (c.base + BitVec.ofNat 64 o) := by
  have hf := hI.fr
  have := hf.top
  have hqn : (c.base + BitVec.ofNat 64 o).toNat = c.base.toNat + o := hf.base_add (by omega)
  have hst := hf.frame_stack ho
  rintro (hx | hx | ⟨s, hs', hin⟩ | hx | hx)
  · exact hI.stackX _ (hst) (shared_it hx)
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hqn] at hx
    omega
  · exact hs s hs' hin
  · exact hI.stackX _ (hst) (.inl (.inl hx))
  · have := (hI.fr.out_stack hx).2
    omega

omit [Host] in
/-- The frame byte `o` avoids the slot of `s` bytes at `a` when it is before it or after it. -/
theorem offSlot_of {o a s : Nat} (hf : FrameOk K c) (ho : o < K.fsz) (ha : a + s ≤ K.fsz)
    (h : o < a ∨ a + s ≤ o) :
    ¬InRange (c.base + BitVec.ofNat 64 a) s (c.base + BitVec.ofNat 64 o) := fun hin ↦ by
  have := hf.top
  have hqn : (c.base + BitVec.ofNat 64 o).toNat = c.base.toNat + o := hf.base_add (by omega)
  by_cases hs0 : s = 0
  · subst hs0; exact Nat.not_lt_zero _ hin
  have han : (c.base + BitVec.ofNat 64 a).toNat = c.base.toNat + a := hf.base_add (by omega)
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [han]; omega), han, hqn] at hin
  omega

/-- **A frame byte** from offset `16`, off the slots, keeps its value. -/
theorem frame_same (hI : HeadInv K c σc lines d0)
    {sl : List (Nat × Nat × DVal)} (hk : PubKeep K c sl d0 d) {o : Nat}
    (h16 : 16 ≤ o) (ho : o < K.fsz) (hs : OffSlots K c o) :
    d.get? (c.base + BitVec.ofNat 64 o) = d0.dmem.get? (c.base + BitVec.ofNat 64 o) :=
  hk.frame _ (notDispW_frame hI h16 ho hs) (inRange_of_lt _ ho)

omit [Host] in
/-- `frameFree`'s bytes are off the slots. -/
theorem offSlots_of_free (hF : FrameOk K c) (hsl : slotsOk K = true) {o w : Nat}
    (hf : frameFree K o w = true) {i : Nat} (hi : i < w) : OffSlots K c (o + i) := by
  simp only [frameFree, slotsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hf hsl
  intro s hs
  have h1 := hsl s hs
  have h2 := hf.2 s hs
  exact offSlot_of hF (by omega) (by omega) (by omega)

omit [Host] in
/-- A `frameFree` word is none of the slots. -/
theorem not_mem_slots_of_free {o : Nat} {v : DVal} (hf : frameFree K o 8 = true) :
    (o, 8, v) ∉ K.slots := fun hs ↦ by
  simp only [frameFree, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hf
  have := hf.2 _ hs
  dsimp only at this
  omega

/-- A shared byte of the dispatch is none of the bytes `PubKeep` lets change but the pool's memory
and `IN_TASK`: no frame byte and no byte of the callees' stack. -/
theorem shared_not_stack (hI : HeadInv K c σc lines d0) {q : BitVec 64}
    (hs : c.X.Shared lines d0.dmem q) : ¬ InRange c.base K.fsz q ∧ ¬ InRange c.lo (c.S - 8) q :=
  ⟨fun h ↦ hI.stackX q ((hI.fr.frame_stk h)) hs,
    fun h ↦ hI.stackX q ((hI.fr.out_stack h).1) hs⟩

/-- **A shared byte off the pool's memory and `IN_TASK` is the head's** under `PubKeep`. -/
theorem PubKeep.shared (hI : HeadInv K c σc lines d0)
    {sl : List (Nat × Nat × DVal)} (hk : PubKeep K c sl d0 d) {q : BitVec 64}
    (hs : c.X.Shared lines d0.dmem q) (hp : ¬ (2 ≤ c.X.T ∧ PoolMem c.X.p c.X.wp c.X.T d0.dmem q))
    (hi : q ≠ c.X.it) : d.get? q = d0.dmem.get? q :=
  hk.same q fun hx ↦ by
    have ⟨h1, h2⟩ := shared_not_stack hI hs
    rcases hx with hx | hx | hx | hx
    · exact hi hx
    · exact h1 hx
    · exact hp hx
    · exact h2 hx

/-- **A value at the walks' starts** (`symOk`: the task count `nC`) is the head's `t`, along the
publication: a register the head's walk names with `t` (`rs`), or a frame word off the slots. -/
theorem headSym_eval (hI : HeadInv K c σc lines d0) (hsl : slotsOk K = true)
    {rs : List (Reg64 × Sym)} {s t : Sym} (hn : symOk K rs s t = true)
    {sl : List (Nat × Nat × DVal)} {d : MachineData} (hk : PubKeep K c sl d0 d.dmem)
    (hregs : ∀ r ∈ rs, reg d r.1 = r.2.eval (K.headEnv c d0)) {env : Env}
    (hr : ∀ x, env.regs x = reg d x) (hb0 : env.base 0 = c.base) (hm : env.mem0 = d.dmem) :
    s.eval env = t.eval (K.headEnv c d0) := by
  revert hn
  cases s <;> intro hn <;> simp only [symOk, Bool.false_eq_true] at hn
  case reg r =>
    obtain ⟨q, hq, hqr⟩ := List.any_eq_true.mp hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hqr
    have := hregs q hq
    rw [hqr.1, hqr.2] at this
    exact (hr r).trans this
  case load r o w =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hf⟩ := hn
    have hf' := hf
    simp only [frameFree, Bool.and_eq_true, decide_eq_true_eq] at hf'
    have hwo : wordOf d.dmem (c.base + BitVec.ofNat 64 o) 8 =
        wordOf d0.dmem (c.base + BitVec.ofNat 64 o) 8 := wordOf_congr fun i hi ↦ by
      rw [add_add_ofNat]
      exact frame_same hI hk (by omega) (by omega) (offSlots_of_free hI.fr hsl hf hi)
    show env.load 0 o 8 = (K.headEnv c d0).load 0 o 8
    rw [ProverX64V3Clmul.Trace.load_eq_wordOf', ProverX64V3Clmul.Trace.load_eq_wordOf', hb0, hm]
    exact congrArg (BitVec.ofNat 64) hwo

/-- A static is a shared byte, off the pool's memory and `IN_TASK`. -/
theorem statics_shared (hI : HeadInv K c σc lines d0) (hT : 2 ≤ c.X.T) {q : BitVec 64}
    (hq : ProverX64V3Clmul.Runtime.Statics q) :
    c.X.Shared lines d0.dmem q ∧ ¬ (2 ≤ c.X.T ∧ PoolMem c.X.p c.X.wp c.X.T d0.dmem q) ∧
      q ≠ c.X.it :=
  ⟨.inr (.inl hq), fun hm ↦ (hI.pool hT).not_statics hm.2 hq,
    fun he ↦ hI.pub.itStatics (he ▸ hq)⟩

end

end ProverX64V3Clmul.DispKit
