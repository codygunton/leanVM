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

variable {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **A step of a thread at a draining instruction** is taken on an empty buffer and writes memory at once, the other
threads as they were. -/
theorem direct_step (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) {S S' : Sys MachineState DataMem Ent G}
    {i : Nat} {t : Thr MachineState} (ht : S.thr i = some t) (hr : t.mode = .run) (hl : ¬ lib t.st.pc)
    (hns : t.st.pc ≠ Kraken.label! "syscall") (hd : FlushAt Host.exe t.st) (h : Step (arch lib Call Spawn) i S S') :
    S.buf i = [] ∧ S'.mem = S'.view (arch lib Call Spawn) i ∧ ∀ j, j ≠ i → S'.thr j = S.thr j := by
  cases h with
  | exec ht' _ _ _ _ hnd _ _ => rw [ht] at ht'; cases ht'; exact absurd (.inl hd) hnd
  | execD ht' _ _ _ hb _ _ _ =>
    rw [ht] at ht'; cases ht'
    exact ⟨hb, by simp [Sys.view, Sys.set, Arch.view], fun j hj ↦ by simp [Sys.set, hj]⟩
  | sleep ht' _ _ hw => rw [ht] at ht'; cases ht'; simp [arch, hns] at hw
  | wake _ _ ht' _ _ hk => rw [ht] at ht'; cases ht'; simp [arch, hns] at hk
  | spurious ht' hm => rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | resume ht' hm => rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | spawn _ ht' _ _ _ hs => rw [ht] at ht'; cases ht'; exact absurd (hsp _ _ _ _ _ _ hs.1) hl

/-- **A locked step from any memory**: a thread at a draining instruction that `step1Acc` takes from its memory to
ends of `P`, changing at most the `8` bytes at `a`, steps to such an end, which memory is after the step. -/
theorem step_of_acc (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    {S S' : Sys MachineState DataMem Ent G} {i : Nat} {t : Thr MachineState} (ht : S.thr i = some t)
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
  have hst : StepAt lib Call Spawn t.tb (fun _ ↦ False) (fun d₁ d₂ ↦ d₂ = d₁) (fun _ ↦ True) (view t.st S.mem)
      (fun st ↦ P st ∧ SameOutside S.mem st.data.dmem (InRange a 8)) := stepAt_any hl fun d hd ↦ by
    subst hd
    refine stepS.mono ?_ (stepS_of_step1Acc (Kraken.Effects.AllAcc.post
      (P' := fun st ↦ P st ∧ SameOutside S.mem st.data.dmem (InRange a 8)) (fun st hP ↦ ⟨hP, hso st hP⟩) h))
    rintro st _ _ ⟨⟨hP, hs'⟩, -⟩
    exact ⟨⟨⟨hP, hs'⟩, rfl, fun _ h ↦ h.elim, fun _ _ _ _ h ↦ h⟩,
      changed_of _ fun q _ hne ↦ mem_bytesOf (Classical.byContradiction fun hc ↦ hne (hs' q hc).symm)⟩
  obtain ⟨l, hl', hview, ⟨m₁, hP, hR, heq⟩, -⟩ := (can_step hsys hsp ht rfl hr hat trivial hst).2 S' hs trivial
  have hv := hview hl
  obtain ⟨ld, lpc⟩ := l
  have e : ld = m₁ := by
    have h1 : ({ ld with dmem := S'.view (arch lib Call Spawn) i } : MachineData) = ld := by rw [hv]
    have hR' : S'.view (arch lib Call Spawn) i = m₁.dmem := hR
    have h2 : ({ m₁ with dmem := S'.view (arch lib Call Spawn) i } : MachineData) = m₁ := by rw [hR']
    exact h1.symm.trans (heq.trans h2)
  subst e
  exact ⟨_, hl', hm.trans hv, hj, hP.1⟩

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
theorem join_step (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hp : Placed Closure0Closure1Closure12.code k) {i : Nat}
    {S S' : Sys MachineState DataMem Ent G} {t : Thr MachineState} {p : BitVec 64} (ht : S.thr i = some t)
    (hr : t.mode = .run) (hpc : t.st.pc = Host.addrOf (k + 201)) (hl : ¬ lib (Host.addrOf (k + 201)))
    (hb : reg t.st.data .r14 = p) (hnw : NoWrap p poolBytes) (hmap : Mapped S.mem (entryAt p) 8)
    (hcx : (reg t.st.data .rcx).toNat = (reg t.st.data .rax).toNat + 1)
    (hs : Step (arch lib Call Spawn) i S S') :
    (∀ j, j ≠ i → S'.thr j = S.thr j) ∧ ∃ l, S'.thr i = some { t with st := l } ∧ l.pc = Host.addrOf (k + 202) ∧
      (∀ g, g ≠ .rax → reg l.data g = reg t.st.data g) ∧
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
  refine ⟨hj, l, hl', hpc', ?_, ?_⟩
  · rcases hcase with ⟨-, -, hg, -, -⟩ | ⟨-, -, -, -, hg⟩
    · exact fun g _ ↦ hg g
    · exact hg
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
theorem exit_step (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hp : Placed Closure0Closure1Closure12.code k) {i : Nat}
    {S S' : Sys MachineState DataMem Ent G} {t : Thr MachineState} {p : BitVec 64} (ht : S.thr i = some t)
    (hr : t.mode = .run) (hpc : t.st.pc = Host.addrOf (k + 205)) (hl : ¬ lib (Host.addrOf (k + 205)))
    (hb : reg t.st.data .r14 = p) (hnw : NoWrap p poolBytes) (hmap : Mapped S.mem (exitedAt p) 8)
    (hxe : (wordsAt S.mem p).exited + 1 < 2 ^ 64) (hs : Step (arch lib Call Spawn) i S S') :
    (∀ j, j ≠ i → S'.thr j = S.thr j) ∧ (∃ l, S'.thr i = some { t with st := l } ∧ l.pc = Host.addrOf (k + 206) ∧
      ∀ g, reg l.data g = reg t.st.data g) ∧
      (wordsAt S'.mem p).entry = (wordsAt S.mem p).entry ∧
      (wordsAt S'.mem p).exited = (wordsAt S.mem p).exited + 1 := by
  have hfl : FlushAt Host.exe t.st := flushAt_lock (hp.1.getElem?_of exitD_at rfl) hpc
  have h0 := exit205 (m := { t.st.data with dmem := S.mem }) hp hb hnw hmap
  rw [← hpc] at h0
  obtain ⟨l, hl', hm, hj, hpc', -, hg, hso, hwa⟩ := step_of_acc (a := exitedAt p) hsys hsp ht hr (hpc ▸ hl) hfl h0
    (fun st h ↦ h.2.2.2.1) hs
  refine ⟨hj, ⟨l, hl', hpc', hg⟩, ?_, ?_⟩
  · show wordOf S'.mem (p + 256#64) 8 = wordOf S.mem (p + 256#64) 8
    rw [hm]
    exact wordOf_tr fun j hj ↦ hso _ (entry_not_exited hj).2
  · show wordOf S'.mem (p + 384#64) 8 = wordOf S.mem (p + 384#64) 8 + 1
    rw [hm, hwa.2]
    exact Nat.mod_eq_of_lt hxe

/-! ## The joined status in a run -/

/-- **Thread `i` joins at `m`**: its step at `m` changes the entry word in memory (a worker's successful join). -/
def JoinsAt (r : Run (arch lib Call Spawn)) (p : BitVec 64) (i m : Nat) : Prop :=
  Lift.IS r i m ∧ (wordsAt (r.s (m + 1)).mem p).entry ≠ (wordsAt (r.s m).mem p).entry

/-- **Thread `i` exits at `m`**: its step at `m` changes `exited` in memory (a worker's exit). -/
def ExitsAt (r : Run (arch lib Call Spawn)) (p : BitVec 64) (i m : Nat) : Prop :=
  Lift.IS r i m ∧ (wordsAt (r.s (m + 1)).mem p).exited ≠ (wordsAt (r.s m).mem p).exited

/-- **Worker `i` is joined at `m`**: since its last join before `m` it has not exited. A fact of the run, read off
what the worker's own steps do to the two words, so no fact about its places is needed: a step that leaves both
words keeps it, wherever the worker is (`joinedH_same`). -/
def JoinedH (r : Run (arch lib Call Spawn)) (p : BitVec 64) (i : Nat) : Nat → Prop
  | 0 => False
  | m + 1 => JoinsAt r p i m ∨ (¬ ExitsAt r p i m ∧ JoinedH r p i m)

variable {r : Run (arch lib Call Spawn)} {p : BitVec 64} {i m : Nat}

/-- **A move that is not a step of thread `i` keeps its status.** -/
theorem joinedH_other (h : ¬ Lift.IS r i m) : JoinedH r p i (m + 1) ↔ JoinedH r p i m := by
  simp only [JoinedH, JoinsAt, ExitsAt, h, false_and, not_false_eq_true, true_and, false_or]

/-- **A move that leaves both words in memory keeps every status.** -/
theorem joinedH_same (he : (wordsAt (r.s (m + 1)).mem p).entry = (wordsAt (r.s m).mem p).entry)
    (hx : (wordsAt (r.s (m + 1)).mem p).exited = (wordsAt (r.s m).mem p).exited) :
    JoinedH r p i (m + 1) ↔ JoinedH r p i m := by
  simp only [JoinedH, JoinsAt, ExitsAt, he, hx, ne_eq, not_true_eq_false, and_false, not_false_eq_true, true_and,
    false_or]

/-- **A join**: worker `i`'s step adds one to the entry word; it is joined after it. -/
theorem joinedH_join (hIS : Lift.IS r i m)
    (he : (wordsAt (r.s (m + 1)).mem p).entry = (wordsAt (r.s m).mem p).entry + 1) : JoinedH r p i (m + 1) :=
  .inl ⟨hIS, by omega⟩

/-- **An exit**: worker `i`'s step adds one to `exited` and leaves the entry word; it is not joined after it. -/
theorem joinedH_exit (hIS : Lift.IS r i m)
    (he : (wordsAt (r.s (m + 1)).mem p).entry = (wordsAt (r.s m).mem p).entry)
    (hx : (wordsAt (r.s (m + 1)).mem p).exited = (wordsAt (r.s m).mem p).exited + 1) : ¬ JoinedH r p i (m + 1) :=
  fun h ↦ h.elim (fun ⟨_, h⟩ ↦ h he) fun ⟨h, _⟩ ↦ h ⟨hIS, by omega⟩

end

end ProverAsm.Threads.Pool
