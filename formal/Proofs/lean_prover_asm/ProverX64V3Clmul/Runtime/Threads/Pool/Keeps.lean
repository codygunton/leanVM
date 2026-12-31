import ProverX64V3Clmul.Runtime.Threads.Pool.Balance
import ProverX64V3Clmul.Runtime.Threads.Pool.Join
import ProverX64V3Clmul.Runtime.Threads.Pool.Exit
import ProverX64V3Clmul.Runtime.Threads.Drain.Run
import Elf.X64.Sym.Cfg.Step1

/-!
# A worker's join and exit keep the balance of joins (threads, step 2)

The phase of a worker of the loop placed at `k` (`phaseW k D`): joined from its successful join (directive 202 with ZF
set) through the call of `drain` (203, 204), while it is in that call (`D`, which holds at no place of the loop), to its
exit (205). Every other place of the loop is `other` here: only the joined phase enters the balance of joins.

- `step_of_acc`: a step of a thread at a locked instruction that `step1Acc` describes from its memory, changing at
  most `8` bytes at `a`, is taken on an empty buffer and writes memory at once: memory after it is the end's;
- `keeps_join`: the join (`join201`) keeps `Balance`: a success adds one to the entry word and one joined worker, a
  failure changes neither;
- `keeps_exit`: the exit (`exit205`) keeps `Balance`: `exited` one more, one joined worker fewer.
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

/-! ## The phase -/

/-- **Worker `k`'s joined places in its loop**: after a successful join (202 with ZF set), and up to its exit. -/
def joinedAt (k : Nat) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 202) ∧ st.data.status.zf = true) ∨ st.pc = Host.addrOf (k + 203) ∨
    st.pc = Host.addrOf (k + 204) ∨ st.pc = Host.addrOf (k + 205)

open Classical in
/-- **The phase of a worker of the loop at `k`**: joined at `joinedAt` or in `drain`'s call (`D`). -/
noncomputable def phaseW (k : Nat) (D : MachineState → Prop) (st : MachineState) : WPhase :=
  if joinedAt k st ∨ D st then .joined 0 else .other

theorem phaseW_joined {D : MachineState → Prop} {st : MachineState} :
    (∃ g, phaseW k D st = .joined g) ↔ joinedAt k st ∨ D st := by
  unfold phaseW
  split <;> simp_all

theorem isJoined_iff {D : MachineState → Prop} {B : Type} {S : Sys MachineState DataMem B} {i : Nat} :
    IsJoined (phaseW k D) S i ↔ ∃ t, S.thr i = some t ∧ (joinedAt k t.st ∨ D t.st) :=
  ⟨fun ⟨t, g, ht, h⟩ ↦ ⟨t, ht, phaseW_joined.1 ⟨g, h⟩⟩, fun ⟨t, ht, h⟩ ↦
    let ⟨g, hg⟩ := phaseW_joined.2 h; ⟨t, g, ht, hg⟩⟩

theorem not_joined201 (hp : Placed Closure0Closure1Closure12.code k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 201)) : ¬ joinedAt k st := by
  rintro (⟨h, -⟩ | h | h | h) <;> rw [hpc] at h
  · exact addr_ne hp (by decide) (by decide) h
  · exact addr_ne hp (by decide) (by decide) h
  · exact addr_ne hp (by decide) (by decide) h
  · exact addr_ne hp (by decide) (by decide) h

theorem not_joined202 (hp : Placed Closure0Closure1Closure12.code k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 202)) (hz : st.data.status.zf = false) : ¬ joinedAt k st := by
  rintro (⟨-, h⟩ | h | h | h)
  · rw [hz] at h; cases h
  all_goals rw [hpc] at h; exact addr_ne hp (by decide) (by decide) h

theorem not_joined206 (hp : Placed Closure0Closure1Closure12.code k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 206)) : ¬ joinedAt k st := by
  rintro (⟨h, -⟩ | h | h | h) <;> rw [hpc] at h <;> exact addr_ne hp (by decide) (by decide) h.symm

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

/-! ## The join and the exit keep the balance -/

omit [Host] in
theorem entry_not_exited {p : BitVec 64} {i : Nat} (hi : i < 8) :
    ¬ InRange (entryAt p) 8 (exitedAt p + BitVec.ofNat 64 i) ∧
      ¬ InRange (exitedAt p) 8 (entryAt p + BitVec.ofNat 64 i) := by
  unfold InRange entryAt exitedAt
  constructor <;> bv_omega

theorem others_iff {D : MachineState → Prop} {S S' : Sys MachineState DataMem Ent} {i : Nat}
    (hj : ∀ j, j ≠ i → S'.thr j = S.thr j) :
    ∀ j, j ≠ i → (IsJoined (phaseW k D) S' j ↔ IsJoined (phaseW k D) S j) := fun j h ↦ by
  unfold IsJoined; rw [hj j h]

/-- **A worker's join in the relation**: worker `i` at the join of the loop at `k`, R14 the pool `p`, RCX one more
than RAX. It was not joined, the others' status is as it was, and either the entry word held RAX and is one more,
`exited` as it was, and worker `i` is joined; or memory is as it was and worker `i` is not joined. -/
theorem join_step (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb st st' o, Spawn tb st st' o → lib st.pc)
    (hp : Placed Closure0Closure1Closure12.code k) {D : MachineState → Prop}
    (hD : ∀ st j, D st → st.pc ≠ Host.addrOf (k + j)) {i : Nat}
    {S S' : Sys MachineState DataMem Ent} {t : Thr MachineState} {p : BitVec 64} (ht : S.thr i = some t)
    (hr : t.mode = .run) (hpc : t.st.pc = Host.addrOf (k + 201)) (hl : ¬ lib (Host.addrOf (k + 201)))
    (hb : reg t.st.data .r14 = p) (hnw : NoWrap p poolBytes) (hmap : Mapped S.mem (entryAt p) 8)
    (hcx : (reg t.st.data .rcx).toNat = (reg t.st.data .rax).toNat + 1)
    (hs : Step (arch lib Call Spawn) i S S') :
    ¬ IsJoined (phaseW k D) S i ∧ (∀ j, j ≠ i → (IsJoined (phaseW k D) S' j ↔ IsJoined (phaseW k D) S j)) ∧
      (((wordsAt S.mem p).entry = (reg t.st.data .rax).toNat ∧ IsJoined (phaseW k D) S' i ∧
          (wordsAt S'.mem p).entry = (wordsAt S.mem p).entry + 1 ∧
          (wordsAt S'.mem p).exited = (wordsAt S.mem p).exited) ∨
        (¬ IsJoined (phaseW k D) S' i ∧ S'.mem = S.mem)) := by
  have hfl : FlushAt Host.exe t.st := flushAt_lock (hp.1.getElem?_of joinD_at rfl) hpc
  have h0 := join201 (m := { t.st.data with dmem := S.mem }) hp hb hnw hmap
  rw [← hpc] at h0
  obtain ⟨l, hl', hm, hj, hpc', -, hcase⟩ := step_of_acc (a := entryAt p) hsys hsp ht hr (hpc ▸ hl) hfl h0
    (fun st ⟨_, _, h3⟩ ↦ by
      rcases h3 with ⟨-, -, -, hso, -⟩ | ⟨-, -, hd, -, -⟩
      · exact hso
      · intro q _; rw [hd]) hs
  have hn0 : ¬ IsJoined (phaseW k D) S i := fun h ↦ by
    obtain ⟨t', ht', h⟩ := isJoined_iff.1 h
    rw [ht] at ht'; cases ht'
    exact h.elim (not_joined201 hp hpc) fun h ↦ hD _ 201 h hpc
  refine ⟨hn0, others_iff hj, ?_⟩
  rcases hcase with ⟨hw, hzf, -, hso, hwa⟩ | ⟨-, hzf, hd, -, -⟩
  · refine .inl ⟨hw, isJoined_iff.2 ⟨_, hl', .inl (.inl ⟨hpc', hzf⟩)⟩, ?_, ?_⟩
    · show wordOf S'.mem (p + 256#64) 8 = wordOf S.mem (p + 256#64) 8 + 1
      rw [hm, hwa.2]
      exact hcx.trans (congrArg (· + 1) hw.symm)
    · show wordOf S'.mem (p + 384#64) 8 = wordOf S.mem (p + 384#64) 8
      rw [hm]
      exact wordOf_tr fun j hj ↦ hso _ (entry_not_exited hj).1
  · refine .inr ⟨fun h ↦ ?_, hm.trans hd⟩
    obtain ⟨t', ht', h⟩ := isJoined_iff.1 h
    rw [hl'] at ht'; cases ht'
    exact h.elim (not_joined202 hp hpc' hzf) fun h ↦ hD _ 202 h hpc'

/-- A move that changes neither word, nor worker `i`'s status, nor the others', keeps the balance. -/
theorem balance_same_i {D : MachineState → Prop} {T i : Nat} {p : BitVec 64} {S S' : Sys MachineState DataMem Ent}
    (hb : Balance (phaseW k D) T p S) (h0 : ¬ IsJoined (phaseW k D) S i) (h1 : ¬ IsJoined (phaseW k D) S' i)
    (hoth : ∀ j, j ≠ i → (IsJoined (phaseW k D) S' j ↔ IsJoined (phaseW k D) S j)) (hmem : S'.mem = S.mem) :
    Balance (phaseW k D) T p S' :=
  balance_same hb (fun j ↦ by
    by_cases hji : j = i
    · subst hji; exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h0⟩
    · exact hoth j hji) (by rw [wordsAt, wordsAt, hmem]) (by rw [wordsAt, wordsAt, hmem])

/-- **The join keeps the balance**: with the entry word's joins below `2^63 - 1`, a success adds one join and one
joined worker, a failure neither. -/
theorem keeps_join (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb st st' o, Spawn tb st st' o → lib st.pc)
    (hp : Placed Closure0Closure1Closure12.code k) {D : MachineState → Prop}
    (hD : ∀ st j, D st → st.pc ≠ Host.addrOf (k + j)) {T i : Nat} (hi : 1 ≤ i) (hT : i < T)
    {S S' : Sys MachineState DataMem Ent} {t : Thr MachineState} {p : BitVec 64} (ht : S.thr i = some t)
    (hr : t.mode = .run) (hpc : t.st.pc = Host.addrOf (k + 201)) (hl : ¬ lib (Host.addrOf (k + 201)))
    (hb : reg t.st.data .r14 = p) (hnw : NoWrap p poolBytes) (hmap : Mapped S.mem (entryAt p) 8)
    (hcx : (reg t.st.data .rcx).toNat = (reg t.st.data .rax).toNat + 1)
    (hc : (wordsAt S.mem p).entry + 1 < closedBit) (hbal : Balance (phaseW k D) T p S)
    (hs : Step (arch lib Call Spawn) i S S') : Balance (phaseW k D) T p S' := by
  obtain ⟨hn0, hoth, ⟨-, h1, he, hx⟩ | ⟨h1, hmem⟩⟩ :=
    join_step hsys hsp hp hD ht hr hpc hl hb hnw hmap hcx hs
  · exact balance_join hbal hi hT hn0 h1 hoth he hc hx
  · exact balance_same_i hbal hn0 h1 hoth hmem

/-- **The exit keeps the balance**: worker `i` at the exit of the loop at `k`, R14 the pool `p`, `exited` below
`2^64 - 1`: `exited` one more, one joined worker fewer. -/
theorem keeps_exit (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb st st' o, Spawn tb st st' o → lib st.pc)
    (hp : Placed Closure0Closure1Closure12.code k) {D : MachineState → Prop}
    (hD : ∀ st j, D st → st.pc ≠ Host.addrOf (k + j)) {T i : Nat} (hi : 1 ≤ i) (hT : i < T)
    {S S' : Sys MachineState DataMem Ent} {t : Thr MachineState} {p : BitVec 64} (ht : S.thr i = some t)
    (hr : t.mode = .run) (hpc : t.st.pc = Host.addrOf (k + 205)) (hl : ¬ lib (Host.addrOf (k + 205)))
    (hb : reg t.st.data .r14 = p) (hnw : NoWrap p poolBytes) (hmap : Mapped S.mem (exitedAt p) 8)
    (hxe : (wordsAt S.mem p).exited + 1 < 2 ^ 64) (hbal : Balance (phaseW k D) T p S)
    (hs : Step (arch lib Call Spawn) i S S') : Balance (phaseW k D) T p S' := by
  have hfl : FlushAt Host.exe t.st := flushAt_lock (hp.1.getElem?_of exitD_at rfl) hpc
  have h0 := exit205 (m := { t.st.data with dmem := S.mem }) hp hb hnw hmap
  rw [← hpc] at h0
  obtain ⟨l, hl', hm, hj, hpc', -, -, hso, hwa⟩ := step_of_acc (a := exitedAt p) hsys hsp ht hr (hpc ▸ hl) hfl h0
    (fun st h ↦ h.2.2.2.1) hs
  have h0' : IsJoined (phaseW k D) S i := isJoined_iff.2 ⟨_, ht, .inl (.inr (.inr (.inr hpc)))⟩
  have h1 : ¬ IsJoined (phaseW k D) S' i := fun h ↦ by
    obtain ⟨t', ht', h⟩ := isJoined_iff.1 h
    rw [hl'] at ht'; cases ht'
    exact h.elim (not_joined206 hp hpc') fun h ↦ hD _ 206 h hpc'
  refine balance_exit hbal hi hT h0' h1 (others_iff hj) ?_ ?_
  · show wordOf S'.mem (p + 256#64) 8 = wordOf S.mem (p + 256#64) 8
    rw [hm]
    exact wordOf_tr fun j hj ↦ hso _ (entry_not_exited hj).2
  · show wordOf S'.mem (p + 384#64) 8 = wordOf S.mem (p + 384#64) 8 + 1
    rw [hm, hwa.2]
    exact Nat.mod_eq_of_lt hxe

end

end ProverAsm.Threads.Pool
