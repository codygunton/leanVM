module

public import ProverAsm.Runtime.Realize
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.Mono
public import ProverAsm.Runtime.LibcWitness.Confine
public import Elf.X64.Sym.AccFrame
public import Elf.X64.Sym.WalkIn
import all Kraken.Mem
import ProverAsm.Heavy

/-!
# One claim at a time runs the closure of a `Once` word

On the pool's machine a claim that has begun a call of `Once::call`, and has not published it, records the call in its
state: `Running.once`. This module proves that this record is an ownership.

- `SegEnd.lockStep`: what the end of a segment does to a set of words that the claim does not write. It leaves them as
  they are, or it begins a call on a word that is INCOMPLETE, or it publishes the open call, and its word is COMPLETE.
- `OnceOwn`: each open call's word is RUNNING, and two claims have no open calls on one word. `Safe.onceOwn`: the
  states of a safe job have it. The invariant of `Safe` with `OnceOwn` is an invariant again, so each move keeps it.
- `Safe.open_quiet`, `Safe.open_run`: while a claim has a call open, no claim's footprint has a byte of the word, and no
  claim's run inside a segment changes one.
- `SegEnd.complete`: a COMPLETE word stays COMPLETE at the end of a segment, and no call on it begins there.
- `AtomicWrite`: the atomic accesses but the loads. `SegEnd.lockStep_writes` and `SegEnd.complete_writes` are the two
  facts for an end that can load the word atomically.

`Safe.onceOwn` has one premise that the machine does not give: the runtime does not own a byte of an open call's word.
`GhostStep` lets the runtime take bytes of the mover's own blocks, and `Conf.Good` keeps the runtime's bytes only off
the footprints, where an open word is not.

`SegEnd.complete` has two premises that the machine does not give: no write set has a byte of the word, and no atomic
access writes one. `Conf.Good` and `SegEnd` protect a word only while a call is open on it. After the call is published,
a claim that has the word in its write set can store INCOMPLETE there, and the machine permits a new call on it. So "the
closure runs once in a dispatch" is not a fact of the machine alone: the job's footprints must give it.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym
open Kraken.X64 (Operation)

@[expose] public section

/-! ## The bytes of a `Once` word -/

/-- The 4 bytes at `b` are the same in `d'` as in `d`. -/
def WordKept (b : BitVec 64) (d d' : DataMem) : Prop := ∀ q, InRange b 4 q → d'.get? q = d.get? q

theorem WordAt.kept {d d' : DataMem} {b : BitVec 64} {v : Nat} (h : WordAt d b 4 v) (hk : WordKept b d d') :
    WordAt d' b 4 v :=
  h.of_agree fun i hi ↦ hk _ (by
    show (b + BitVec.ofNat 64 i - b).toNat < 4
    rw [toNat_add_ofNat_sub b (by omega)]
    exact hi)

theorem OnceRunning.kept {d d' : DataMem} {b : BitVec 64} (h : OnceRunning d b) (hk : WordKept b d d') :
    OnceRunning d' b :=
  h.imp (fun h ↦ h.kept hk) fun h ↦ h.kept hk

theorem OnceRunning.word {d : DataMem} {b : BitVec 64} (h : OnceRunning d b) : ∃ u, 0 < u ∧ u < 256 ∧ WordAt d b 4 u :=
  h.elim (fun h ↦ ⟨1, by decide, by decide, h⟩) fun h ↦ ⟨5, by decide, by decide, h⟩

theorem OnceRunning.val {d : DataMem} {b : BitVec 64} {v : Nat} (h : OnceRunning d b) (h' : WordAt d b 4 v) :
    v = 1 ∨ v = 5 :=
  h.imp (fun h ↦ h'.2.symm.trans h.2) fun h ↦ h'.2.symm.trans h.2

theorem small_div {v i : Nat} (hv : v < 256) (h0 : i ≠ 0) (hi : i < 4) : v / 256 ^ i = 0 := by
  have h : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with e | e | e <;> rw [e] <;> omega

/-- A 4-byte word below `256` has its value in its first byte and `0` in the others. -/
theorem WordAt.byte4 {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 4 v) (hv : v < 256) {q : BitVec 64}
    (hq : InRange a 4 q) : d.get? q = some (if q = a then UInt8.ofNat v else 0) := by
  have e : a + BitVec.ofNat 64 (q - a).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have hq' : (q - a).toNat < 4 := hq
  have hb := h.byte hq'
  rw [e] at hb
  rw [hb]
  by_cases ha : q = a
  · subst ha
    simp
  · have h0 : (q - a).toNat ≠ 0 := fun h0 ↦ ha (by rw [h0] at e; simpa using e.symm)
    simp only [small_div hv h0 hq', eq_false ha, ↓reduceIte]
    rfl

/-- **A change of one `Once` word leaves another word**, whether they overlap or not: of the changed word only the first
byte changes, and it is not `0` before. -/
theorem wordKept_of_other {d d' : DataMem} {b c : BitVec 64} {v u u' : Nat} (hb : WordAt d b 4 v) (hv : v < 256)
    (hc : WordAt d c 4 u) (h0 : 0 < u) (hu : u < 256) (hc' : WordAt d' c 4 u') (hu' : u' < 256) (hne : b ≠ c)
    (hs : ∀ q, InRange b 4 q → ¬ InRange c 4 q → d'.get? q = d.get? q) : WordKept b d d' := fun q hq ↦ by
  by_cases hqc : InRange c 4 q
  · have h2 := hc.byte4 hu hqc
    by_cases e : q = c
    · have e' : ¬ q = b := fun h ↦ hne (h.symm.trans e)
      have h3 := h2.symm.trans (hb.byte4 hv hq)
      simp only [eq_true e, eq_false e', ↓reduceIte, Option.some.injEq] at h3
      have h4 := congrArg UInt8.toNat h3
      rw [UInt8.toNat_ofNat'] at h4
      change u % 2 ^ 8 = 0 at h4
      exfalso
      omega
    · rw [hc'.byte4 hu' hqc, h2]
      simp only [eq_false e, ↓reduceIte]
  · exact hs q hq hqc

/-! ## What the steps write -/

/-- `d'` has each mapped byte of `d` that is neither in `Wr` nor the runtime's in `σ`. -/
def KeptBut (Wr : BitVec 64 → Prop) (σ : RtState) (d d' : DataMem) : Prop :=
  ∀ q, (d.get? q).isSome → ¬ Wr q → ¬ σ.own q → d'.get? q = d.get? q

/-- **What the end of a segment does to the `Once` words in `K`**, from memory `d` with the open call `on` to memory
`d'` with the open call `on'`: nothing; or it begins a call on an INCOMPLETE word that the claim may share, and the word
is then RUNNING; or it publishes the open call, whose word was RUNNING and is then COMPLETE. The other words of `K`
stay. -/
def LockStep (K Sh : BitVec 64 → Prop) (on on' : Option OnceRun) (d d' : DataMem) : Prop :=
  (on' = on ∧ ∀ b, K b → WordKept b d d') ∨
  (∃ o, on = none ∧ on' = some o ∧ (∀ q, InRange (reg o.m .rdi) 4 q → Sh q) ∧ WordAt d (reg o.m .rdi) 4 3 ∧
    OnceRunning d' (reg o.m .rdi) ∧ ∀ b, K b → b ≠ reg o.m .rdi → WordKept b d d') ∨
  (∃ o, on = some o ∧ on' = none ∧ OnceRunning d (reg o.m .rdi) ∧ WordAt d' (reg o.m .rdi) 4 0 ∧
    ∀ b, K b → b ≠ reg o.m .rdi → WordKept b d d')

section
variable [Host] {rt : Runtime} {σ₀ : RtState} {tb : BitVec 64} {Rd Wr : BitVec 64 → Prop} {st : MachineState}
  {P : MachineState → Prop}

/-- A confined instruction changes only what it may write. -/
theorem step1In_writes (h : step1In Host.exe Rd Wr st P) :
    step1In Host.exe Rd Wr st fun s' ↦ P s' ∧ SameOutside st.data.dmem s'.data.dmem Wr :=
  step1Acc_iff.mp (step1Acc_frame (step1Acc_iff.mpr h))

/-- **An atomic access changes only its word**, on every host. -/
theorem atomicAt_writes {a : BitVec 64 × Nat} (ha : AtomicAt Host.exe [a] st) (h : step1 Host.exe st P) :
    step1 Host.exe st fun s' ↦ P s' ∧ SameOutside st.data.dmem s'.data.dmem (InRange a.1 a.2) := by
  obtain ⟨m, pc⟩ := st
  obtain ⟨k, i, sz, hk, hsz, hpc, x, hx, hf⟩ := ha
  rw [List.mem_singleton.mp hx] at hf
  rw [Host.exe_getElem?] at hk
  obtain ⟨d, hd, hd'⟩ := Option.map_eq_some_iff.mp hk
  obtain ⟨rfl, rfl⟩ := Kraken.Sized.mk.inj hd'
  dsimp only at hpc hf
  subst hpc
  have hz : ∀ ret : Int64 → MachineData → Effects,
      Directives.interp (Host.exe.directivesAtAddress (Host.addrOf k)) m (Host.addrOf k) ret =
        Directives.interp [{directive := .instr i, size := Host.layout.size k}] m (Host.addrOf k) ret := fun ret ↦
    Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog)
      (Host.directivesAtAddress_addrOf hd hsz) m ret
  replace h : (Directives.interp (Host.exe.directivesAtAddress (Host.addrOf k)) m (Host.addrOf k)
    (fun pc s => .done ⟨s, pc⟩)).All P := h
  show (Directives.interp (Host.exe.directivesAtAddress (Host.addrOf k)) m (Host.addrOf k)
    (fun pc s => .done ⟨s, pc⟩)).All _
  rw [hz] at h ⊢
  simp only [Directives.interp, Directive.interp] at h ⊢
  cases i with
  | avx _ _ _ => exact hf.elim
  | regular as ow op =>
    have hs : ∀ e, ow.bytes = a.2 ∧
        operandAddr as e m.regs ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ = a.1 → ∀ m₁ : MachineData,
        SameOutside m.dmem m₁.dmem (InRange (operandAddr as e m.regs
          ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.size k)⟩) ow.bytes) →
        SameOutside m.dmem m₁.dmem (InRange a.1 a.2) := fun e he m₁ h1 ↦ by
      obtain ⟨hw, he⟩ := he
      rw [Host.addrOf_succ hd] at he
      rw [← hw, ← he]; exact h1
    cases op with
    | mov dst src =>
      cases dst with
      | mem _ => cases src <;> exact hf.elim
      | reg r =>
        cases src with
        | imm _ => exact hf.elim
        | regOrMem rm =>
          cases rm with
          | reg _ => exact hf.elim
          | mem e =>
            simp only [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
              Kraken.Effects.All] at h ⊢
            unfold MachineData.load at h ⊢
            rw [Kraken.Effects.All_require_read_access] at h ⊢
            generalize Mem.loadInt m.dmem _ ow.bytes = o at h ⊢
            cases o with
            | none => exact h.elim
            | some v => exact ⟨h, fun _ _ ↦ rfl⟩
    | lock op e =>
      refine LibcWitness.allIn_all (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) ?_
      replace h := LibcWitness.all_allIn h
      simp only [Instr.interp, AllIn] at h ⊢
      cases op <;> dsimp only [Operation.interp] at h ⊢ <;>
      refine LibcWitness.rmw_fr _ ow _ (fun old _ _ hso h1 ↦ ?_) h
      all_goals first
        | exact ⟨h1, hs e hf _ hso⟩
        | (by_cases hc : (old == m.regs.get (.low .rax ow)) = true
           · simp only [hc, ↓reduceIte] at h1 ⊢
             exact ⟨h1, hs e hf _ hso⟩
           · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
             exact ⟨h1, hs e hf _ hso⟩)
    | xchg dst _ =>
      cases dst with
      | reg _ => exact hf.elim
      | mem e =>
        refine LibcWitness.allIn_all (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) ?_
        replace h := LibcWitness.all_allIn h
        simp only [Instr.interp, AllIn] at h ⊢
        dsimp only [Operation.interp] at h ⊢
        refine LibcWitness.rmw_fr _ ow _ (fun _ _ _ hso h1 ↦ ?_) h
        exact ⟨h1, hs e hf _ hso⟩
    | _ => exact hf.elim

/-- The instruction `i` is a `mov` load of a word into a register: the form of `AtomicForm` that writes no memory. -/
def IsLoad (i : Instr) : Prop :=
  match i with
  | .regular _ _ (.mov (.reg _) (.regOrMem (.mem _))) => True
  | _ => False

/-- The machine at `st` is about to run an atomic access to the word `a` that is not a load: a `lock`-prefixed
instruction or an `xchg`. -/
def AtomicWrite [Kraken.Labels] (exe : Executable) (a : BitVec 64 × Nat) (st : MachineState) : Prop :=
  ∃ k i sz, exe.program[k]? = some { directive := .instr i, size := sz } ∧ 0 < sz ∧ exe.addrOf k = st.pc ∧
    ¬ IsLoad i ∧ AtomicForm i st.data.regs ⟨exe.addrOf k, exe.addrOf (k + 1)⟩ a.1 a.2

omit [Host] in
theorem AtomicWrite.at [Kraken.Labels] {exe : Executable} {a : BitVec 64 × Nat} (h : AtomicWrite exe a st) :
    AtomicAt exe [a] st := by
  obtain ⟨k, i, sz, hk, hsz, hpc, -, hf⟩ := h
  exact ⟨k, i, sz, hk, hsz, hpc, a, List.mem_singleton.mpr rfl, hf⟩

/-- **An atomic access that is no write changes no memory**, on every host. -/
theorem atomicAt_load {a : BitVec 64 × Nat} (ha : AtomicAt Host.exe [a] st) (hn : ¬ AtomicWrite Host.exe a st)
    (h : step1 Host.exe st P) :
    step1 Host.exe st fun s' ↦ P s' ∧ SameOutside st.data.dmem s'.data.dmem fun _ ↦ False := by
  obtain ⟨m, pc⟩ := st
  obtain ⟨k, i, sz, hk, hsz, hpc, x, hx, hf⟩ := ha
  rw [List.mem_singleton.mp hx] at hf
  have hi : IsLoad i := Classical.byContradiction fun hi ↦ hn ⟨k, i, sz, hk, hsz, hpc, hi, hf⟩
  rw [Host.exe_getElem?] at hk
  obtain ⟨d, hd, hd'⟩ := Option.map_eq_some_iff.mp hk
  obtain ⟨rfl, rfl⟩ := Kraken.Sized.mk.inj hd'
  dsimp only at hpc
  subst hpc
  have hz : ∀ ret : Int64 → MachineData → Effects,
      Directives.interp (Host.exe.directivesAtAddress (Host.addrOf k)) m (Host.addrOf k) ret =
        Directives.interp [{directive := .instr i, size := Host.layout.size k}] m (Host.addrOf k) ret := fun ret ↦
    Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog)
      (Host.directivesAtAddress_addrOf hd hsz) m ret
  replace h : (Directives.interp (Host.exe.directivesAtAddress (Host.addrOf k)) m (Host.addrOf k)
    (fun pc s => .done ⟨s, pc⟩)).All P := h
  show (Directives.interp (Host.exe.directivesAtAddress (Host.addrOf k)) m (Host.addrOf k)
    (fun pc s => .done ⟨s, pc⟩)).All _
  rw [hz] at h ⊢
  simp only [Directives.interp, Directive.interp] at h ⊢
  cases i with
  | avx _ _ _ => exact False.elim hi
  | regular _ ow op =>
    cases op with
    | mov dst src =>
      cases dst with
      | mem _ => cases src <;> exact False.elim hi
      | reg _ =>
        cases src with
        | imm _ => exact False.elim hi
        | regOrMem rm =>
          cases rm with
          | reg _ => exact False.elim hi
          | mem _ =>
            simp only [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
              Kraken.Effects.All] at h ⊢
            unfold MachineData.load at h ⊢
            rw [Kraken.Effects.All_require_read_access] at h ⊢
            generalize Mem.loadInt m.dmem _ ow.bytes = o at h ⊢
            cases o with
            | none => exact h.elim
            | some v => exact ⟨h, fun _ _ ↦ rfl⟩
    | _ => exact False.elim hi

omit [Host] in
theorem ret_of_scratch {m : MachineData} {S : Nat} {q : BitVec 64} (h : scratch m S q) : scratchRet m S q :=
  Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)

omit [Host] in
/-- A call that writes `X` and its own stack writes only within a set that has both. -/
theorem upToScratch_writes {S : Nat} {Q : MachineData → MachineData → Prop} {m m' : MachineData}
    {X : BitVec 64 → Prop} (hu : UpToScratch S Q m m')
    (hQ : ∀ m2, Q m m2 → SameOutside m.dmem m2.dmem X) (hW : ∀ q, X q ∨ scratch m S q → Wr q) :
    SameOutside m.dmem m'.dmem Wr := by
  obtain ⟨⟨d, hd, hs⟩, -⟩ := hu
  exact fun q hq ↦ (hs q fun h ↦ hq (hW q (.inr h))).trans (hQ _ hd q fun h ↦ hq (hW q (.inl h)))

/-- A step inside a segment changes only what the claim may write. -/
theorem runStepIn_writes (h : RunStepIn Host.exe rt Rd Wr st P) :
    RunStepIn Host.exe rt Rd Wr st fun s' ↦ P s' ∧ SameOutside st.data.dmem s'.data.dmem Wr := by
  rcases h with h | ⟨S, hb, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨S, hb, h1, h2, h3, h4, h5, h6⟩ |
    ⟨S, hb, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨S, hb, h1, h2, h3, h4, h5, h6⟩
  · exact .inl (step1In_writes h)
  · exact .inr (.inl ⟨S, hb, h1, h2, h3, h4, h5, h6, fun s' hr ↦
      ⟨h7 s' hr, upToScratch_writes hr.2.2.1 (fun _ hq ↦ hq.2.2.1) h6⟩⟩)
  · exact .inr (.inr (.inl ⟨S, hb, h1, h2, h3, h4, h5, fun s' hr ↦
      ⟨h6 s' hr, upToScratch_writes hr.2.2.1 (fun _ hq ↦ hq.2.2.1) h5⟩⟩))
  · exact .inr (.inr (.inr (.inl ⟨S, hb, h1, h2, h3, h4, h5, h6, fun s' hr ↦
      ⟨h7 s' hr, upToScratch_writes hr.2.2.1 (fun _ hq ↦ hq.2.2.1) h6⟩⟩)))
  · exact .inr (.inr (.inr (.inr ⟨S, hb, h1, h2, h3, h4, h5, fun s' hr ↦
      ⟨h6 s' hr, fun q hq ↦ hr.2.2.1.2.1 q fun hs ↦ hq (h5 q hs)⟩⟩)))

/-- **A run inside a segment changes only what the claim may write.** -/
theorem run_writes (h : Eventually (RunStepIn Host.exe rt Rd Wr) P st) :
    Eventually (RunStepIn Host.exe rt Rd Wr)
      (fun s' ↦ P s' ∧ SameOutside st.data.dmem s'.data.dmem Wr) st := by
  induction h with
  | done s h => exact .done _ ⟨h, fun _ _ ↦ rfl⟩
  | step s mid h _ ih =>
    exact .step _ _ (runStepIn_writes h) fun s1 ⟨hm, hs⟩ ↦
      (ih s1 hm).monoR fun s2 ⟨hp, hs'⟩ ↦ ⟨hp, fun q hq ↦ (hs' q hq).trans (hs q hq)⟩

theorem rtPostRel_kept {S : Nat} {σ σ' : RtState} {X Rel : BitVec 64 → Prop} {m m' : MachineData}
    (h : RtPostRel rt S σ σ' X Rel m m') (hs : ∀ q, scratch m S q → Wr q) (hX : ∀ q, X q → Wr q) :
    KeptBut Wr σ m.dmem m'.dmem := fun q hm hw ho ↦ by
  refine h.2.2.2.1 q ?_
  rintro (h | h | h | h)
  · exact ho h
  · exact hw (hs q h)
  · exact hw (hX q h)
  · rw [Option.isNone_iff_eq_none.mp h] at hm
    exact absurd hm (by simp)

/-- **A call of the C library that uses the runtime's memory** changes only the runtime's bytes, unmapped bytes, and
what the claim may write. -/
theorem rtCallIn_writes (h : RtCallIn (rt.at σ₀) tb Rd Wr st P) :
    RtCallIn (rt.at σ₀) tb Rd Wr st fun s' ↦ P s' ∧ KeptBut Wr σ₀ st.data.dmem s'.data.dmem := by
  rcases h with ⟨S, σ, h1, h2, h3, h4, h5, h6, h7, h8, h⟩ | ⟨S, σ, h1, h2, h3, h4, h5, h⟩ |
    ⟨S, σ, h1, h2, h3, h4, h5, h6, h⟩ | ⟨S, σ, h1, h2, h3, h4, h5, h6, h⟩ | ⟨S, σ, h1, h2, h3, h4, h5, h6, h⟩ <;>
  obtain rfl : σ = σ₀ := h1.2
  · refine .inl ⟨S, σ, h1, h2, h3, h4, h5, h6, h7, h8, fun st' h' ↦ ⟨h st' h', ?_⟩⟩
    obtain ⟨-, -, ⟨σ', hr, -⟩, -⟩ := h'
    exact rtPostRel_kept hr (fun q hq ↦ h8 q (ret_of_scratch hq)) fun _ h ↦ False.elim h
  · refine .inr (.inl ⟨S, σ, h1, h2, h3, h4, h5, fun st' h' ↦ ⟨h st' h', ?_⟩⟩)
    obtain ⟨-, -, ⟨σ', hr, -⟩, -⟩ := h'
    exact rtPostRel_kept hr (fun q hq ↦ (h5 q (ret_of_scratch hq)).2) fun _ h ↦ False.elim h
  · refine .inr (.inr (.inl ⟨S, σ, h1, h2, h3, h4, h5, h6, fun st' h' ↦ ⟨h st' h', ?_⟩⟩))
    obtain ⟨-, -, ⟨σ', ⟨-, q0, hr, -⟩ | ⟨-, hr, -⟩, -⟩, -⟩ := h'
    · exact rtPostRel_kept hr (fun q hq ↦ (h5 q (ret_of_scratch hq)).2) h6
    · exact rtPostRel_kept hr (fun q hq ↦ (h5 q (ret_of_scratch hq)).2) fun _ h ↦ False.elim h
  · refine .inr (.inr (.inr (.inl ⟨S, σ, h1, h2, h3, h4, h5, h6, fun st' h' ↦ ⟨h st' h', ?_⟩⟩)))
    obtain ⟨-, -, ⟨σ', hr, -⟩, -⟩ := h'
    exact rtPostRel_kept hr (fun q hq ↦ (h6 q (ret_of_scratch hq)).2) fun _ h ↦ False.elim h
  · refine .inr (.inr (.inr (.inr ⟨S, σ, h1, h2, h3, h4, h5, h6, fun st' h' ↦ ⟨h st' h', ?_⟩⟩)))
    obtain ⟨-, -, ⟨σ', ⟨hr, -⟩, -⟩, -⟩ := h'
    exact rtPostRel_kept hr (fun q hq ↦ (h6 q (ret_of_scratch hq)).2) fun _ h ↦ False.elim h

/-! ## The end of a segment -/

/-- **Each end of a segment is a `LockStep`** for words `K` below `256` that the claim does not write, that the runtime
does not own, and that no atomic write of this end is on. An atomic load of a word of `K` is admitted. -/
theorem SegEnd.lockStep_writes {on : Option OnceRun} {oR oW held Sh K : BitVec 64 → Prop}
    {G : (BitVec 64 → Prop) → Option OnceRun → MachineState → Prop}
    (hK : ∀ b, K b → (∃ v, v < 256 ∧ WordAt st.data.dmem b 4 v) ∧ ∀ q, InRange b 4 q → ¬ Wr q ∧ ¬ σ₀.own q)
    (hat : ∀ a, AtomicWrite Host.exe a st → (∀ q, InRange a.1 a.2 q → (∀ x, held x → ¬ InRange x 4 q) ∧
      ∀ o, on = some o → ¬ InRange (reg o.m .rdi) 4 q) → ∀ b, K b → ∀ q, InRange b 4 q → ¬ InRange a.1 a.2 q)
    (h : SegEnd Host.exe (rt.at σ₀) tb on Rd Wr oR oW held Sh st G) :
    SegEnd Host.exe (rt.at σ₀) tb on Rd Wr oR oW held Sh st fun fr on' st' ↦
      G fr on' st' ∧ LockStep K Sh on on' st.data.dmem st'.data.dmem := by
  have same : ∀ d', KeptBut Wr σ₀ st.data.dmem d' → LockStep K Sh on on st.data.dmem d' := fun d' hd ↦
    .inl ⟨rfl, fun b hb q hq ↦ by
      obtain ⟨⟨v, hv, hw⟩, hn⟩ := hK b hb
      exact hd q (by rw [hw.byte4 hv hq]; rfl) (hn q hq).1 (hn q hq).2⟩
  have off : ∀ d', SameOutside st.data.dmem d' Wr → LockStep K Sh on on st.data.dmem d' := fun d' hd ↦
    same d' fun q _ hw _ ↦ hd q hw
  rcases h with h | ⟨a, ha, hq, hat', h⟩ | ⟨S, σ, n, hb, h1, h2, h3, h4, h5⟩ |
    ⟨S, σ, n, hb, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ | h | ⟨h1, h2, h3, S, σ, f, h4, h5, h6, h7, h8, h⟩ |
    ⟨o, h1, h2, h3, h⟩ | ⟨h2, S, σ, f, h4, h5, h6, h7, h8, h⟩ | ⟨h1, h2, h3, h4⟩
  · exact .inl ⟨h, off _ fun _ _ ↦ rfl⟩
  · refine .inr (.inl ⟨a, ha, hq, hat', ?_⟩)
    rcases h with ⟨h1, h⟩ | h
    · by_cases hw : AtomicWrite Host.exe a st
      · exact .inl ⟨h1, step1_mono (atomicAt_writes hat' h) fun st' ⟨h, hs⟩ ↦ ⟨h, .inl ⟨rfl, fun b hb q hi ↦
          hs q (hat a hw (fun q hi ↦ (h1 q hi).2) b hb q hi)⟩⟩⟩
      · exact .inl ⟨h1, step1_mono (atomicAt_load hat' hw h) fun st' ⟨h, hs⟩ ↦
          ⟨h, .inl ⟨rfl, fun _ _ q _ ↦ hs q id⟩⟩⟩
    · refine .inr (allIn_mono (fun _ h ↦ h) (fun _ h ↦ h) ?_ _ (step1In_writes h))
      exact fun st' h ↦ ⟨h.1, off _ h.2⟩
  · obtain rfl : σ = σ₀ := hb.2
    refine .inr (.inr (.inl ⟨S, σ, n, hb, h1, h2, h3, h4, fun st' h' ↦ ⟨h5 st' h', same _ ?_⟩⟩))
    obtain ⟨-, -, ⟨σ', ⟨-, hr, -⟩ | ⟨hp, hr, -⟩, -⟩, -⟩ := h'
    · exact rtPostRel_kept hr (fun q hq ↦ (h4 q (.inl (ret_of_scratch hq))).2) fun _ h ↦ False.elim h
    · exact rtPostRel_kept hr (fun q hq ↦ (h4 q (.inl (ret_of_scratch hq))).2) fun q hq ↦ (h4 q (.inr ⟨hp, hq⟩)).2
  · obtain rfl : σ = σ₀ := hb.2
    refine .inr (.inr (.inr (.inl ⟨S, σ, n, hb, h1, h2, h3, h4, h5, h6, h7, h8, h9, fun st' h' ↦
      ⟨h10 st' h', same _ ?_⟩⟩)))
    obtain ⟨-, -, ⟨σ', ⟨-, hr, -⟩ | ⟨-, hr, -⟩, -⟩, -⟩ := h'
    · exact rtPostRel_kept hr (fun q hq ↦ (h9 q (.inl (ret_of_scratch hq))).2) fun _ h ↦ False.elim h
    · exact rtPostRel_kept hr (fun q hq ↦ (h9 q (.inl (ret_of_scratch hq))).2) fun q hq ↦ (h9 q (.inr hq)).2
  · exact .inr (.inr (.inr (.inr (.inl ((rtCallIn_writes h).mono fun _ h ↦ ⟨h.1, same _ h.2⟩)))))
  · refine .inr (.inr (.inr (.inr (.inr (.inl ⟨h1, h2, h3, S, σ, f, h4, h5, h6, h7, h8, fun m1 a b ↦
      ⟨h m1 a b, .inr (.inl ⟨⟨S, st.data, m1⟩, h1, rfl, fun q hq ↦ (h2 q hq).1, h6, b, fun b' hb hne ↦ ?_⟩)⟩⟩)))))
    obtain ⟨⟨v, hv, hw⟩, hn⟩ := hK b' hb
    obtain ⟨u, -, hu, hu'⟩ := b.word
    obtain ⟨-, -, -, -, -, hso, -⟩ := a
    refine wordKept_of_other hw hv h6 (by decide) (by decide) hu' hu hne fun q hq hqc ↦ hso q ?_
    rintro (hf | hf)
    · exact (hn q hq).1 (h8 q (scratch_mono' h5.2.1.1 (Nat.le_add_left _ _) hf))
    · exact hqc hf
  · obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, h⟩ := h
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨o, h1, h2, h3, k1, k2, k3, k4, k5, k6, k7, k8,
      fun st' a b c d e f g i ↦ ⟨h st' a b c d e f g i, .inr (.inr ⟨o, h1, rfl, k6, g, fun b' hb hne ↦ ?_⟩)⟩⟩))))))
    obtain ⟨⟨v, hv, hw⟩, hn⟩ := hK b' hb
    obtain ⟨u, hu0, hu, hu'⟩ := k6.word
    refine wordKept_of_other hw hv hu' hu0 hu g (by decide) hne fun q hq hqc ↦ i q ?_
    rintro (hf | hf)
    · exact hqc hf
    · exact (hn q hq).1 (k8 q hf)
  · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h2, S, σ, f, h4, h5, h6, h7, h8,
      fun st' h' ↦ ⟨h st' h', off _ ?_⟩⟩)))))))
    obtain ⟨-, -, -, -, -, hso, -⟩ := h'
    exact fun q hq ↦ hso q fun hs ↦ hq (h8 q hs)
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨h1, h2, h3, h4⟩)))))))

/-- `SegEnd.lockStep_writes`, for words that no atomic access of this end is on. -/
theorem SegEnd.lockStep {on : Option OnceRun} {oR oW held Sh K : BitVec 64 → Prop}
    {G : (BitVec 64 → Prop) → Option OnceRun → MachineState → Prop}
    (hK : ∀ b, K b → (∃ v, v < 256 ∧ WordAt st.data.dmem b 4 v) ∧ ∀ q, InRange b 4 q → ¬ Wr q ∧ ¬ σ₀.own q)
    (hat : ∀ a, AtomicAt Host.exe [a] st → (∀ q, InRange a.1 a.2 q → (∀ x, held x → ¬ InRange x 4 q) ∧
      ∀ o, on = some o → ¬ InRange (reg o.m .rdi) 4 q) → ∀ b, K b → ∀ q, InRange b 4 q → ¬ InRange a.1 a.2 q)
    (h : SegEnd Host.exe (rt.at σ₀) tb on Rd Wr oR oW held Sh st G) :
    SegEnd Host.exe (rt.at σ₀) tb on Rd Wr oR oW held Sh st fun fr on' st' ↦
      G fr on' st' ∧ LockStep K Sh on on' st.data.dmem st'.data.dmem :=
  SegEnd.lockStep_writes hK (fun a ha ↦ hat a ha.at) h

/-- **A COMPLETE word stays COMPLETE at the end of a segment, and no call on it begins there**, if the claim does not
write it, the runtime does not own it, and no atomic write at `st` is on it. An atomic load of the word is admitted. The
machine does not give these premises (the module's text has a case where they fail). -/
theorem SegEnd.complete_writes {on : Option OnceRun} {oR oW held Sh : BitVec 64 → Prop} {a : BitVec 64}
    {G : (BitVec 64 → Prop) → Option OnceRun → MachineState → Prop} (h0 : WordAt st.data.dmem a 4 0)
    (hn : ∀ q, InRange a 4 q → ¬ Wr q ∧ ¬ σ₀.own q)
    (hat : ∀ x, AtomicWrite Host.exe x st → ∀ q, InRange a 4 q → ¬ InRange x.1 x.2 q)
    (h : SegEnd Host.exe (rt.at σ₀) tb on Rd Wr oR oW held Sh st G) :
    SegEnd Host.exe (rt.at σ₀) tb on Rd Wr oR oW held Sh st fun fr on' st' ↦
      G fr on' st' ∧ WordAt st'.data.dmem a 4 0 ∧ ∀ o, on' = some o → on = some o ∨ reg o.m .rdi ≠ a := by
  have h' := SegEnd.lockStep_writes (K := fun b ↦ b = a)
    (fun b (hb : b = a) ↦ by subst hb; exact ⟨⟨0, by decide, h0⟩, hn⟩)
    (fun x hx _ b (hb : b = a) ↦ by subst hb; exact hat x hx) h
  refine SegEnd.mono (fun _ _ h ↦ h) (fun _ _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) ?_ h'
  rintro fr on' st' ⟨hG, ⟨rfl, hk⟩ | ⟨o, -, rfl, -, h3, -, hk⟩ | ⟨o, -, rfl, hr, -, hk⟩⟩
  · exact ⟨hG, h0.kept (hk a rfl), fun o ho ↦ .inl ho⟩
  · have hne : a ≠ reg o.m .rdi := fun e ↦ by
      rw [← e] at h3
      exact absurd (h0.2.symm.trans h3.2) (by decide)
    exact ⟨hG, h0.kept (hk a rfl hne), fun o' ho ↦ .inr (by
      obtain rfl := Option.some.inj ho
      exact hne.symm)⟩
  · have hne : a ≠ reg o.m .rdi := fun e ↦ by
      rw [← e] at hr
      exact absurd (hr.val h0) (by decide)
    exact ⟨hG, h0.kept (hk a rfl hne), fun o' ho ↦ by cases ho⟩

/-- `SegEnd.complete_writes`, if no atomic access at `st` is on the word. -/
theorem SegEnd.complete {on : Option OnceRun} {oR oW held Sh : BitVec 64 → Prop} {a : BitVec 64}
    {G : (BitVec 64 → Prop) → Option OnceRun → MachineState → Prop} (h0 : WordAt st.data.dmem a 4 0)
    (hn : ∀ q, InRange a 4 q → ¬ Wr q ∧ ¬ σ₀.own q)
    (hat : ∀ x, AtomicAt Host.exe [x] st → ∀ q, InRange a 4 q → ¬ InRange x.1 x.2 q)
    (h : SegEnd Host.exe (rt.at σ₀) tb on Rd Wr oR oW held Sh st G) :
    SegEnd Host.exe (rt.at σ₀) tb on Rd Wr oR oW held Sh st fun fr on' st' ↦
      G fr on' st' ∧ WordAt st'.data.dmem a 4 0 ∧ ∀ o, on' = some o → on = some o ∨ reg o.m .rdi ≠ a :=
  SegEnd.complete_writes h0 hn (fun x hx ↦ hat x hx.at) h

end

/-! ## The owner of an open call -/

/-- **An open call owns its word**: each claim sees the shared memory; the word of each open call is shared and RUNNING;
and two claims that have a call open on one word are one claim. -/
structure OnceOwn (D : Disp) (C : Conf) : Prop where
  view : ∀ w r, C.thr w = some r → ∀ q, ¬ D.Local q → r.st.data.dmem.get? q = C.mem.get? q
  run : ∀ w r o, C.thr w = some r → r.once = some o →
    (∀ q, InRange (reg o.m .rdi) 4 q → ¬ D.Local q) ∧ OnceRunning C.mem (reg o.m .rdi)
  one : ∀ v w r r' o o', C.thr v = some r → C.thr w = some r' → r.once = some o → r'.once = some o' →
    reg o.m .rdi = reg o'.m .rdi → v = w

/-- **A move keeps `OnceOwn`** if the mover's new open call has a word that is shared, RUNNING and no other claim's, and
the words that other claims hold are as before. -/
theorem OnceOwn.moved {D : Disp} {C C' : Conf} (h : OnceOwn D C) {w n : Nat} {x : Option Running} {d : DataMem}
    {γ : Ghost} (hC : C.Moved D w x d γ n C')
    (hx : ∀ r, x = some r → (∀ q, ¬ D.Local q → r.st.data.dmem.get? q = d.get? q) ∧ ∀ o, r.once = some o →
      (∀ q, InRange (reg o.m .rdi) 4 q → ¬ D.Local q) ∧ OnceRunning d (reg o.m .rdi) ∧ ¬ C.held w (reg o.m .rdi))
    (hk : ∀ b, C.held w b → WordKept b C.mem d) : OnceOwn D C' := by
  obtain ⟨-, -, hv, hw, ho⟩ := hC
  have back : ∀ v r, v ≠ w → C'.thr v = some r → ∃ r₀ M, C.thr v = some r₀ ∧
      r = { r₀ with st := ⟨{ r₀.st.data with dmem := M }, r₀.st.pc⟩ } ∧
      ∀ q, ¬ D.Local q → M.get? q = C'.mem.get? q := by
    intro v r hne hr
    cases e : C.thr v with
    | none =>
      rw [(ho v hne).1 e] at hr
      cases hr
    | some r₀ =>
      obtain ⟨M, hM, hq⟩ := (ho v hne).2 r₀ e
      exact ⟨r₀, M, rfl, Option.some.inj (hr.symm.trans hM), fun q ↦ (hq q).1⟩
  have mine : ∀ v r, v = w → C'.thr v = some r → x = some r := fun v r e hr ↦ by
    rw [e] at hr
    exact hw.symm.trans hr
  refine ⟨fun v r hr q hq ↦ ?_, fun v r o hr hro ↦ ?_, fun v u r r' o o' hr hr' hro hro' he ↦ ?_⟩
  · by_cases hvw : v = w
    · exact ((hx r (mine v r hvw hr)).1 q hq).trans ((hv q).1 hq).symm
    · obtain ⟨r₀, M, -, rfl, hM⟩ := back v r hvw hr
      exact hM q hq
  · have key : (∀ q, InRange (reg o.m .rdi) 4 q → ¬ D.Local q) ∧ OnceRunning d (reg o.m .rdi) := by
      by_cases hvw : v = w
      · have h1 := (hx r (mine v r hvw hr)).2 o hro
        exact ⟨h1.1, h1.2.1⟩
      · obtain ⟨r₀, M, e, rfl, -⟩ := back v r hvw hr
        have h1 := h.run v r₀ o e hro
        exact ⟨h1.1, h1.2.kept (hk _ ⟨v, r₀, o, hvw, e, hro, rfl⟩)⟩
    exact ⟨key.1, key.2.kept fun q hq ↦ (hv q).1 (key.1 q hq)⟩
  · by_cases hvw : v = w
    · by_cases huw : u = w
      · exact hvw.trans huw.symm
      · obtain ⟨r₀, M, e, rfl, -⟩ := back u r' huw hr'
        exact (((hx r (mine v r hvw hr)).2 o hro).2.2 ⟨u, r₀, o', huw, e, hro', he.symm⟩).elim
    · obtain ⟨r₀, M, e, rfl, -⟩ := back v r hvw hr
      by_cases huw : u = w
      · exact (((hx r' (mine u r' huw hr')).2 o' hro').2.2 ⟨v, r₀, o, hvw, e, hro, he⟩).elim
      · obtain ⟨r₁, M', e', rfl, -⟩ := back u r' huw hr'
        exact h.one v u r₀ r₁ o o' e e' hro hro' he

section
variable [Host] {D : Disp} {Post : Ghost → DataMem → Prop} {X : Type} {Inv : X → Conf → Prop}
  {fp : X → Conf → Nat → Foot}

/-- **While a claim has a call open, no claim's footprint has a byte of the word**, its own footprint included
(`Conf.Good`, its clause on open calls). -/
theorem Safe.open_quiet (h : Safe D Post Inv fp) {x : X} {C : Conf} (hx : Inv x C) {v w : Nat} {r r' : Running}
    {o : OnceRun} (hr : C.thr w = some r) (ho : r.once = some o) (hr' : C.thr v = some r') {q : BitVec 64}
    (hq : InRange (reg o.m .rdi) 4 q) : ¬ (fp x C v).rd q ∧ ¬ (fp x C v).wr q :=
  ((h.good x C hx).2 w r hr).2.2.1 o ho v r' hr' q hq

/-- **While a claim has a call open, no claim's run inside a segment changes the word.** -/
theorem Safe.open_run (h : Safe D Post Inv fp) {x : X} {C : Conf} (hx : Inv x C) {v w : Nat} {r r' : Running}
    {o : OnceRun} (hr : C.thr w = some r) (ho : r.once = some o) (hr' : C.thr v = some r')
    {P : MachineState → Prop} (hP : Eventually (RunStepIn Host.exe D.rt (fp x C v).rd (fp x C v).wr) P r'.st) :
    Eventually (RunStepIn Host.exe D.rt (fp x C v).rd (fp x C v).wr)
      (fun st ↦ P st ∧ WordKept (reg o.m .rdi) r'.st.data.dmem st.data.dmem) r'.st :=
  (run_writes hP).monoR fun _ ⟨h1, hs⟩ ↦ ⟨h1, fun q hq ↦ hs q (h.open_quiet hx hr ho hr' hq).2⟩

/-- **Along a safe job, at most one claim has a call of `Once::call` open on a word, and the word is then RUNNING.** The
job is safe by its invariant together with `OnceOwn`: the entry has it, and each start, move and return keeps it. The
premise says that the runtime does not own a byte of an open call's word. -/
theorem Safe.onceOwn (h : Safe D Post Inv fp)
    (hrt : ∀ x C w r o, Inv x C → C.thr w = some r → r.once = some o →
      ∀ q, InRange (reg o.m .rdi) 4 q → ¬ C.gh.rt.own q) :
    Safe D Post (fun x C ↦ Inv x C ∧ OnceOwn D C) fp where
  init C h1 h2 h3 h4 := by
    obtain ⟨x, hx⟩ := h.init C h1 h2 h3 h4
    have no : ∀ w r, C.thr w ≠ some r := fun w r hr ↦ by
      rw [h4 w] at hr
      cases hr
    exact ⟨x, hx, ⟨fun w r hr ↦ absurd hr (no w r), fun w r _ hr ↦ absurd hr (no w r),
      fun v _ r _ _ _ hr ↦ absurd hr (no v r)⟩⟩
  good x C hx := h.good x C hx.1
  start x C c m0 hx hi hc hn hp hs hid hv := by
    obtain ⟨n, hn'⟩ := h.start x C c m0 hx.1 hi hc hn hp hs hid hv
    refine ⟨n, fun C' hC ↦ ?_⟩
    obtain ⟨x', hi', hf⟩ := hn' C' hC
    refine ⟨x', ⟨hi', hx.2.moved hC (fun r hr ↦ ?_) fun _ _ _ _ ↦ rfl⟩, hf⟩
    obtain rfl := Option.some.inj hr
    exact ⟨fun q hq ↦ (hv q).1 hq, fun o ho ↦ by simp at ho⟩
  move x C w r k hx hr hl := by
    have hopen : ∀ b, (∃ v r' o, C.thr v = some r' ∧ r'.once = some o ∧ reg o.m .rdi = b) →
        OnceRunning r.st.data.dmem b ∧ WordKept b C.mem r.st.data.dmem ∧
          ∀ q, InRange b 4 q → ¬ (fp x C w).wr q ∧ ¬ C.gh.rt.own q := by
      rintro b ⟨v, r', o, e, eo, rfl⟩
      obtain ⟨hloc, hrun⟩ := hx.2.run v r' o e eo
      have hk : WordKept (reg o.m .rdi) C.mem r.st.data.dmem := fun q hq ↦ hx.2.view w r hr q (hloc q hq)
      exact ⟨hrun.kept hk, hk, fun q hq ↦ ⟨(h.open_quiet hx.1 e eo hr hq).2, hrt x C v r' o hx.1 e eo q hq⟩⟩
    refine (run_writes (h.move x C w r k hx.1 hr hl)).monoR fun st ⟨hst, hso⟩ ↦ ?_
    rcases hst with hst | hst
    · exact .inl hst
    have hs : ∀ b, (∃ v r' o, C.thr v = some r' ∧ r'.once = some o ∧ reg o.m .rdi = b) →
        OnceRunning st.data.dmem b ∧ WordKept b C.mem st.data.dmem := fun b hb ↦ by
      obtain ⟨h1, h2, h3⟩ := hopen b hb
      have hk : WordKept b r.st.data.dmem st.data.dmem := fun q hq ↦ hso q (h3 q hq).1
      exact ⟨h1.kept hk, fun q hq ↦ (hk q hq).trans (h2 q hq)⟩
    refine .inr (SegEnd.mono (fun _ _ h ↦ h) (fun _ _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) ?_
      (SegEnd.lockStep (K := fun b ↦ ∃ v r' o, C.thr v = some r' ∧ r'.once = some o ∧ reg o.m .rdi = b)
        (fun b hb ↦ ?_) ?_ hst))
    · rintro fr on st' ⟨⟨γ, h1, h2, h3⟩, hL⟩
      refine ⟨γ, h1, h2, fun C' hC ↦ ?_⟩
      obtain ⟨x', hi', hf⟩ := h3 C' hC
      refine ⟨x', ⟨hi', hx.2.moved hC (fun r₁ hr₁ ↦ ?_) ?_⟩, hf⟩
      · obtain rfl := Option.some.inj hr₁
        refine ⟨fun _ _ ↦ rfl, fun o ho ↦ ?_⟩
        replace ho : on = some o := ho
        rcases hL with ⟨rfl, hk⟩ | ⟨o', -, rfl, hsh, h3w, hrun, -⟩ | ⟨o', -, rfl, -⟩
        · have hK : ∃ v r' o₁, C.thr v = some r' ∧ r'.once = some o₁ ∧ reg o₁.m .rdi = reg o.m .rdi :=
            ⟨w, r, o, hr, ho, rfl⟩
          refine ⟨(hx.2.run w r o hr ho).1, (hs _ hK).1.kept (hk _ hK), ?_⟩
          rintro ⟨v, r', o₂, hne, e, eo, he⟩
          exact hne (hx.2.one v w r' r o₂ o e hr eo ho he)
        · obtain rfl := Option.some.inj ho
          refine ⟨fun q hq ↦ (hsh q hq).1, hrun, ?_⟩
          rintro ⟨v, r', o₂, -, e, eo, he⟩
          have h2 : OnceRunning st.data.dmem (reg o₂.m .rdi) := (hs _ ⟨v, r', o₂, e, eo, rfl⟩).1
          rw [he] at h2
          exact absurd (h2.val h3w) (by decide)
        · cases ho
      · rintro b ⟨v, r', o, hne, e, eo, rfl⟩
        have hK : ∃ v r' o₁, C.thr v = some r' ∧ r'.once = some o₁ ∧ reg o₁.m .rdi = reg o.m .rdi :=
          ⟨v, r', o, e, eo, rfl⟩
        have hb := hs _ hK
        have hkw : WordKept (reg o.m .rdi) st.data.dmem st'.data.dmem := by
          rcases hL with ⟨-, hk⟩ | ⟨o', -, -, -, h3w, -, hk⟩ | ⟨o', h4, -, -, -, hk⟩
          · exact hk _ hK
          · refine hk _ hK fun he ↦ ?_
            rw [← he] at h3w
            exact absurd (hb.1.val h3w) (by decide)
          · exact hk _ hK fun he ↦ hne (hx.2.one v w r' r o o' e hr eo h4 he)
        exact fun q hq ↦ (hkw q hq).trans (hb.2 q hq)
    · obtain ⟨u, -, hu, hw⟩ := (hs b hb).1.word
      exact ⟨⟨u, hu, hw⟩, (hopen b hb).2.2⟩
    · rintro a - hcl b ⟨v, r', o, e, eo, rfl⟩ q hq ha
      by_cases hvw : v = w
      · subst hvw
        obtain rfl := Option.some.inj (e.symm.trans hr)
        exact (hcl q ha).2 o eo hq
      · exact (hcl q ha).1 _ ⟨v, r', o, hvw, e, eo, rfl⟩ hq
  ret x C w r hx hr hl := by
    obtain ⟨h1, h2⟩ := h.ret x C w r hx.1 hr hl
    refine ⟨h1, fun C' hC ↦ ?_⟩
    obtain ⟨x', hi', hf⟩ := h2 C' hC
    exact ⟨x', ⟨hi', hx.2.moved hC (fun _ h ↦ by cases h) fun _ _ _ _ ↦ rfl⟩, hf⟩
  fin x C hx := h.fin x C hx.1

end

end

#guard_axioms atomicAt_writes
#guard_axioms atomicAt_load
#guard_axioms SegEnd.lockStep_writes
#guard_axioms SegEnd.lockStep
#guard_axioms SegEnd.complete_writes
#guard_axioms SegEnd.complete
#guard_axioms OnceOwn.moved
#guard_axioms Safe.open_quiet
#guard_axioms Safe.open_run
#guard_axioms Safe.onceOwn

end ProverAsm.Runtime
