import ProverX64V3Clmul.Runtime.Threads.Pool.Balance
import ProverX64V3Clmul.Runtime.Threads.Pool.Join
import ProverX64V3Clmul.Runtime.Threads.Pool.Exit
import ProverX64V3Clmul.Runtime.Threads.Drain.Run
import Elf.X64.Sym.Cfg.Step1

/-!
# A worker's join and exit in the relation, and its joined status in a run (threads, step 2)

- `step_of_acc`: a step of a thread at a locked instruction that `step1Acc` describes from its memory, changing at
  most `8` bytes at `a`, is taken on an empty buffer and writes memory at once: memory after it is the end's;
- `join_step`: the join (`join201`): a success (ZF set) adds one to the entry word, a failure (ZF clear) changes no
  memory;
- `exit_step`: the exit (`exit205`): `exited` one more, the entry word as it was;
- `JoinedH`: **the history status** of worker `i` of the loop placed at `k` in a run: set by a successful join
  (`JoinsAt`: its step at 201, ZF set after it), cleared by its exit (`ExitsAt`: its step at 205). It is a fact of
  the run, not of a state: while the worker is in `drain` nothing about its places is needed, since no step there is
  at 201 or 205 of the loop (`joinedH_off`).
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.Lift (StepAt stepAt_any can_step At)
open ProverAsm.Threads.DrainWalk (mem_bytesOf wordOf_tr)

section
variable [Host]

/-! ## Places of the loop -/

/-- An instruction's address is not that of a later directive. -/
theorem addr_lt {a b : Nat} {i : Instr} (ha : Host.prog[a]? = some (.instr i)) (h : a < b) :
    Host.addrOf a ≠ Host.addrOf b := fun e ↦ by
  have hz := Sym.instr_size_pos ha
  have hc : Host.exe.program[a]? = some {directive := .instr i, size := Host.layout.size a} := by
    rw [Host.exe_getElem?, ha]; rfl
  have h1 := Host.sizeBefore_eq_of_addrOf_eq e
  have h2 := Host.exe.sizeBefore_mono (Nat.le_succ a)
  have h3 := Host.exe.sizeBefore_mono (Nat.succ_le_of_lt h)
  have h4 : Host.exe.sizeBefore (a + 1) = Host.exe.sizeBefore a := by simp only [Nat.succ_eq_add_one] at h2 h3; omega
  grind

/-- The directive `j` of the loop is an instruction. -/
def isInstr (j : Nat) : Bool :=
  match Closure0Closure1Closure12.code[j]? with
  | some (.instr _) => true
  | _ => false

omit [Host] in
theorem instrs : [201, 202, 203, 204, 205].all isInstr = true := by decide +kernel

/-- `lock incq 384(%r14)`, the exit (directive 205). -/
def exitD : Directive :=
  .instr (.regular .W64 .W64 (.lock .inc { base := some (.reg .r14), idx := none, disp := .int64 384 }))

omit [Host] in
theorem exitD_at : Closure0Closure1Closure12.code[205]? = some exitD := by decide +kernel

variable {k : Nat}

theorem addr_ne (hp : Placed Closure0Closure1Closure12.code k) {a b : Nat} (ha : a ∈ [201, 202, 203, 204, 205])
    (h : a < b) : Host.addrOf (k + a) ≠ Host.addrOf (k + b) := by
  have hi : isInstr a = true := List.all_eq_true.mp instrs a ha
  unfold isInstr at hi
  split at hi
  · rename_i i hj
    exact addr_lt (hp.1.getElem?_of hj rfl) (by omega)
  · cases hi

/-- A locked instruction drains the buffer. -/
theorem flushAt_lock {j : Nat} {w : Width} {o : LockOp w} {e : AddrExpr}
    (hj : Host.prog[j]? = some (.instr (.regular .W64 w (.lock o e)))) {st : MachineState}
    (hpc : st.pc = Host.addrOf j) : FlushAt Host.exe st :=
  ⟨j, .regular .W64 w (.lock o e), Host.layout.size j, by rw [Host.exe_getElem?, hj]; rfl, Sym.instr_size_pos hj,
    hpc.symm, .inl ⟨_, w.bytes, rfl, rfl⟩⟩

/-! ## A locked step -/

variable {lib : Int64 → Prop} {Call : LibCalls}
  {Spawn : BitVec 64 → MachineState → MachineState → Option (Thr MachineState) → Prop}

/-- **A step of a thread at a draining instruction** is taken on an empty buffer and writes memory at once, the other
threads as they were. -/
theorem direct_step (hsp : ∀ tb st st' o, Spawn tb st st' o → lib st.pc) {S S' : Sys MachineState DataMem Ent}
    {i : Nat} {t : Thr MachineState} (ht : S.thr i = some t) (hr : t.mode = .run) (hl : ¬ lib t.st.pc)
    (hns : t.st.pc ≠ Kraken.label! "syscall") (hd : FlushAt Host.exe t.st) (h : Step (arch lib Call Spawn) i S S') :
    S.buf i = [] ∧ S'.mem = S'.view (arch lib Call Spawn) i ∧ ∀ j, j ≠ i → S'.thr j = S.thr j := by
  cases h with
  | exec ht' _ _ _ _ hnd _ => rw [ht] at ht'; cases ht'; exact absurd (.inl hd) hnd
  | execD ht' _ _ _ hb _ _ _ =>
    rw [ht] at ht'; cases ht'
    exact ⟨hb, by simp [Sys.view, Sys.set, Arch.view], fun j hj ↦ by simp [Sys.set, hj]⟩
  | sleep ht' _ _ hw => rw [ht] at ht'; cases ht'; simp [arch, hns] at hw
  | wake _ ht' _ _ hk => rw [ht] at ht'; cases ht'; simp [arch, hns] at hk
  | spurious ht' hm => rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | resume ht' hm => rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | spawn _ ht' _ _ _ hs => rw [ht] at ht'; cases ht'; exact absurd (hsp _ _ _ _ hs.1) hl

/-- **A locked step from any memory**: a thread at a draining instruction that `step1Acc` takes from its memory to
ends of `P`, changing at most the `8` bytes at `a`, steps to such an end, which memory is after the step. -/
theorem step_of_acc (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb st st' o, Spawn tb st st' o → lib st.pc)
    {S S' : Sys MachineState DataMem Ent} {i : Nat} {t : Thr MachineState} (ht : S.thr i = some t)
    (hr : t.mode = .run) (hl : ¬ lib t.st.pc) (hd : FlushAt Host.exe t.st) {a : BitVec 64} {P : MachineState → Prop}
    (h : Sym.step1Acc (fun _ ↦ True) (fun _ ↦ True) Host.exe (view t.st S.mem) P)
    (hso : ∀ st, P st → SameOutside S.mem st.data.dmem (InRange a 8))
    (hs : Step (arch lib Call Spawn) i S S') :
    ∃ l, S'.thr i = some { t with st := l } ∧ S'.mem = l.data.dmem ∧ (∀ j, j ≠ i → S'.thr j = S.thr j) ∧
      P l := by
  obtain ⟨hb, hm, hj⟩ := direct_step hsp ht hr hl (fun e ↦ hl (e ▸ hsys)) hd hs
  have hv : S.view (arch lib Call Spawn) i = S.mem := by simp [Sys.view, Arch.view, hb]
  have hat : At (fun d₁ d₂ ↦ d₂ = d₁) t (S.view (arch lib Call Spawn) i) (view t.st S.mem) :=
    ⟨by rw [hv]; rfl, by rw [hv]; rfl⟩
  have hst : StepAt lib Call Spawn t.tb (fun _ ↦ False) (fun d₁ d₂ ↦ d₂ = d₁) (view t.st S.mem)
      (fun st ↦ P st ∧ SameOutside S.mem st.data.dmem (InRange a 8)) := stepAt_any hl fun d hd ↦ by
    subst hd
    refine stepS.mono ?_ (stepS_of_step1Acc (Kraken.Effects.AllAcc.post
      (P' := fun st ↦ P st ∧ SameOutside S.mem st.data.dmem (InRange a 8)) (fun st hP ↦ ⟨hP, hso st hP⟩) h))
    rintro st _ _ ⟨⟨hP, hs'⟩, -⟩
    exact ⟨⟨⟨hP, hs'⟩, rfl, fun _ h ↦ h.elim, fun _ _ _ _ h ↦ h⟩,
      changed_of _ fun q _ hne ↦ mem_bytesOf (Classical.byContradiction fun hc ↦ hne (hs' q hc).symm)⟩
  obtain ⟨l, hl', hview, ⟨m₁, hP, hR, heq⟩, -⟩ := (can_step hsys hsp ht rfl hr hat hst).2 S' hs
  obtain ⟨ld, lpc⟩ := l
  have e : ld = m₁ := heq.trans (by rw [hR])
  subst e
  exact ⟨_, hl', hm.trans hview, hj, hP.1⟩

/-! ## The join and the exit -/

omit [Host] in
theorem entry_not_exited {p : BitVec 64} {i : Nat} (hi : i < 8) :
    ¬ InRange (entryAt p) 8 (exitedAt p + BitVec.ofNat 64 i) ∧
      ¬ InRange (exitedAt p) 8 (entryAt p + BitVec.ofNat 64 i) := by
  unfold InRange entryAt exitedAt
  constructor <;> bv_omega

/-- **A worker's join in the relation**: worker `i` at the join of the loop at `k`, R14 the pool `p`, RCX one more
than RAX, steps to 202, the other threads as they were; either ZF is set, the entry word held RAX and is one more,
and `exited` is as it was, or ZF is clear and memory is as it was. -/
theorem join_step (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb st st' o, Spawn tb st st' o → lib st.pc)
    (hp : Placed Closure0Closure1Closure12.code k) {i : Nat}
    {S S' : Sys MachineState DataMem Ent} {t : Thr MachineState} {p : BitVec 64} (ht : S.thr i = some t)
    (hr : t.mode = .run) (hpc : t.st.pc = Host.addrOf (k + 201)) (hl : ¬ lib (Host.addrOf (k + 201)))
    (hb : reg t.st.data .r14 = p) (hnw : NoWrap p poolBytes) (hmap : Mapped S.mem (entryAt p) 8)
    (hcx : (reg t.st.data .rcx).toNat = (reg t.st.data .rax).toNat + 1)
    (hs : Step (arch lib Call Spawn) i S S') :
    (∀ j, j ≠ i → S'.thr j = S.thr j) ∧ ∃ l, S'.thr i = some { t with st := l } ∧ l.pc = Host.addrOf (k + 202) ∧
      ((l.data.status.zf = true ∧ (wordsAt S.mem p).entry = (reg t.st.data .rax).toNat ∧
          (wordsAt S'.mem p).entry = (wordsAt S.mem p).entry + 1 ∧
          (wordsAt S'.mem p).exited = (wordsAt S.mem p).exited) ∨
        (l.data.status.zf = false ∧ S'.mem = S.mem)) := by
  have hfl : FlushAt Host.exe t.st := flushAt_lock (hp.1.getElem?_of joinD_at rfl) hpc
  have h0 := join201 (m := { t.st.data with dmem := S.mem }) hp hb hnw hmap
  rw [← hpc] at h0
  obtain ⟨l, hl', hm, hj, hpc', -, hcase⟩ := step_of_acc (a := entryAt p) hsys hsp ht hr (hpc ▸ hl) hfl h0
    (fun st ⟨_, _, h3⟩ ↦ by
      rcases h3 with ⟨-, -, -, hso, -⟩ | ⟨-, -, hd, -, -⟩
      · exact hso
      · intro q _; rw [hd]) hs
  refine ⟨hj, l, hl', hpc', ?_⟩
  rcases hcase with ⟨hw, hzf, -, hso, hwa⟩ | ⟨-, hzf, hd, -, -⟩
  · refine .inl ⟨hzf, hw, ?_, ?_⟩
    · show wordOf S'.mem (p + 256#64) 8 = wordOf S.mem (p + 256#64) 8 + 1
      rw [hm, hwa.2]
      exact hcx.trans (congrArg (· + 1) hw.symm)
    · show wordOf S'.mem (p + 384#64) 8 = wordOf S.mem (p + 384#64) 8
      rw [hm]
      exact wordOf_tr fun j hj ↦ hso _ (entry_not_exited hj).1
  · exact .inr ⟨hzf, hm.trans hd⟩

/-- **A worker's exit in the relation**: worker `i` at the exit of the loop at `k`, R14 the pool `p`, `exited` below
`2^64 - 1`, steps to 206, the other threads as they were: `exited` one more, the entry word as it was. -/
theorem exit_step (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb st st' o, Spawn tb st st' o → lib st.pc)
    (hp : Placed Closure0Closure1Closure12.code k) {i : Nat}
    {S S' : Sys MachineState DataMem Ent} {t : Thr MachineState} {p : BitVec 64} (ht : S.thr i = some t)
    (hr : t.mode = .run) (hpc : t.st.pc = Host.addrOf (k + 205)) (hl : ¬ lib (Host.addrOf (k + 205)))
    (hb : reg t.st.data .r14 = p) (hnw : NoWrap p poolBytes) (hmap : Mapped S.mem (exitedAt p) 8)
    (hxe : (wordsAt S.mem p).exited + 1 < 2 ^ 64) (hs : Step (arch lib Call Spawn) i S S') :
    (∀ j, j ≠ i → S'.thr j = S.thr j) ∧ (∃ l, S'.thr i = some { t with st := l } ∧ l.pc = Host.addrOf (k + 206)) ∧
      (wordsAt S'.mem p).entry = (wordsAt S.mem p).entry ∧
      (wordsAt S'.mem p).exited = (wordsAt S.mem p).exited + 1 := by
  have hfl : FlushAt Host.exe t.st := flushAt_lock (hp.1.getElem?_of exitD_at rfl) hpc
  have h0 := exit205 (m := { t.st.data with dmem := S.mem }) hp hb hnw hmap
  rw [← hpc] at h0
  obtain ⟨l, hl', hm, hj, hpc', -, -, hso, hwa⟩ := step_of_acc (a := exitedAt p) hsys hsp ht hr (hpc ▸ hl) hfl h0
    (fun st h ↦ h.2.2.2.1) hs
  refine ⟨hj, ⟨l, hl', hpc'⟩, ?_, ?_⟩
  · show wordOf S'.mem (p + 256#64) 8 = wordOf S.mem (p + 256#64) 8
    rw [hm]
    exact wordOf_tr fun j hj ↦ hso _ (entry_not_exited hj).2
  · show wordOf S'.mem (p + 384#64) 8 = wordOf S.mem (p + 384#64) 8 + 1
    rw [hm, hwa.2]
    exact Nat.mod_eq_of_lt hxe

/-! ## The joined status in a run -/

/-- **Worker `i` joins at `m`**: its step at `m` is at the join (201) and sets ZF (the `cmpxchg` succeeded). -/
def JoinsAt (r : Run (arch lib Call Spawn)) (k i m : Nat) : Prop :=
  Lift.IS r i m ∧ (∃ t, (r.s m).thr i = some t ∧ t.st.pc = Host.addrOf (k + 201)) ∧
    ∃ t, (r.s (m + 1)).thr i = some t ∧ t.st.data.status.zf = true

/-- **Worker `i` exits at `m`**: its step at `m` is at the exit (205). -/
def ExitsAt (r : Run (arch lib Call Spawn)) (k i m : Nat) : Prop :=
  Lift.IS r i m ∧ ∃ t, (r.s m).thr i = some t ∧ t.st.pc = Host.addrOf (k + 205)

/-- **Worker `i` is joined at `m`**: since its last successful join before `m` it has not exited. -/
def JoinedH (r : Run (arch lib Call Spawn)) (k i : Nat) : Nat → Prop
  | 0 => False
  | m + 1 => JoinsAt r k i m ∨ (¬ ExitsAt r k i m ∧ JoinedH r k i m)

variable {r : Run (arch lib Call Spawn)} {i m : Nat}

/-- **A move that is not a step of worker `i` keeps its status.** -/
theorem joinedH_other (h : ¬ Lift.IS r i m) : JoinedH r k i (m + 1) ↔ JoinedH r k i m := by
  simp only [JoinedH, JoinsAt, ExitsAt, h, false_and, not_false_eq_true, true_and, false_or]

/-- **A step of worker `i` at neither the join nor the exit keeps its status.** -/
theorem joinedH_off {t : Thr MachineState} (ht : (r.s m).thr i = some t) (h1 : t.st.pc ≠ Host.addrOf (k + 201))
    (h5 : t.st.pc ≠ Host.addrOf (k + 205)) : JoinedH r k i (m + 1) ↔ JoinedH r k i m := by
  have hj : ¬ JoinsAt r k i m := fun ⟨_, ⟨t', ht', e⟩, _⟩ ↦ by rw [ht] at ht'; cases ht'; exact h1 e
  have hx : ¬ ExitsAt r k i m := fun ⟨_, t', ht', e⟩ ↦ by rw [ht] at ht'; cases ht'; exact h5 e
  simp only [JoinedH, hj, hx, not_false_eq_true, true_and, false_or]

/-- **Worker `i`'s step at the join**: joined after it exactly when it set ZF, or it was joined. -/
theorem joinedH_join (hp : Placed Closure0Closure1Closure12.code k) (hIS : Lift.IS r i m) {t : Thr MachineState}
    (ht : (r.s m).thr i = some t) (hpc : t.st.pc = Host.addrOf (k + 201)) :
    JoinedH r k i (m + 1) ↔
      (∃ t', (r.s (m + 1)).thr i = some t' ∧ t'.st.data.status.zf = true) ∨ JoinedH r k i m := by
  have hx : ¬ ExitsAt r k i m := fun ⟨_, t', ht', e⟩ ↦ by
    rw [ht] at ht'; cases ht'; exact addr_ne hp (by decide) (by decide) (hpc.symm.trans e)
  simp only [JoinedH, JoinsAt, hIS, hx, true_and, not_false_eq_true]
  exact or_congr ⟨fun h ↦ h.2, fun h ↦ ⟨⟨t, ht, hpc⟩, h⟩⟩ Iff.rfl

/-- **Worker `i`'s step at the exit** leaves it not joined. -/
theorem joinedH_exit (hp : Placed Closure0Closure1Closure12.code k) (hIS : Lift.IS r i m) {t : Thr MachineState}
    (ht : (r.s m).thr i = some t) (hpc : t.st.pc = Host.addrOf (k + 205)) : ¬ JoinedH r k i (m + 1) := by
  have hj : ¬ JoinsAt r k i m := fun ⟨_, ⟨t', ht', e⟩, _⟩ ↦ by
    rw [ht] at ht'; cases ht'; exact addr_ne hp (by decide) (by decide) (e.symm.trans hpc)
  simp only [JoinedH, hj, false_or, not_and]
  exact fun h ↦ absurd ⟨hIS, t, ht, hpc⟩ h

end

end ProverAsm.Threads.Pool
