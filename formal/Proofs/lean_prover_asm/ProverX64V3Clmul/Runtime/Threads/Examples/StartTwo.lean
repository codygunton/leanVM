import ProverX64V3Clmul.Runtime.Threads.Inv.ClassifyStart
import ProverX64V3Clmul.Runtime.Threads.DrainEndsEx

/-!
# Two workers starting at once: the start slot's birth (threads, the examples)

The pool invariant's start slot (`Inv/ClassifyStart.lean`) begins a worker's start at its first moment, from the
spawn that made it (`Start.step_born`) and what `pthread_create` gives the new thread (`SpawnOk`). Here thread 0
spawns two workers in two consecutive steps, over any host and any library, the library's state holding the two
workers' boxes as live blocks (`twoG`):

- `twoL`: `DrainEndsEx`'s layout with three threads; `twoSpawn`: a `pthread_create` that makes the thread
  `SpawnOk` allows, with `twoSpawn_ok` its `SpawnOk` and `twoSpawn_of` a successful call;
- `twoS0`, `twoS1`, `twoS2`: thread 0 alone, then with worker 1, then with workers 1 and 2;
- `two_start`: both steps are spawns of the model (`Step.spawn`), and, by the slot's lemmas, each worker at its
  first moment has an empty buffer, reads memory, runs at `thread_start`'s entry (its box live, `BoxLive`) with its
  box in RDI, in its block and stack of `twoL`; worker 1 is as it was after worker 2's birth.
-/

namespace ProverAsm.Threads.Examples

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Threads.Start

/-- `DrainEndsEx`'s layout (`exL`) with three threads. -/
def twoL : PoolLayout := { exL with T := 3 }

/-- The two workers' boxes. -/
def box1 : BitVec 64 := 0x30000000#64
def box2 : BitVec 64 := 0x30000100#64

/-- **The example's library state**: the two boxes its live blocks of 24 bytes, no key, no byte its own. -/
def twoG : WLib (fun _ ↦ False) where
  B p n := (p = box1 ∨ p = box2) ∧ n = 24
  K _ := False
  O _ := False
  uniq _ _ _ h h' := h.2.trans h'.2.symm
  bhole p n h i hi := by
    obtain ⟨hp, rfl⟩ := h
    refine ⟨fun ⟨h1, _⟩ ↦ ?_, id⟩
    have hi' : i < 2 ^ 64 := by omega
    rcases hp with rfl | rfl <;> simp only [box1, box2, BitVec.toNat_add, BitVec.toNat_ofNat] at h1 <;> omega
  ohole _ h := h.elim
  disj a n b m ha hb hab i hi j hj := by
    obtain ⟨ha, rfl⟩ := ha
    obtain ⟨hb, rfl⟩ := hb
    intro e
    have e' := congrArg BitVec.toNat e
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | exact hab rfl |
      (simp only [box1, box2, BitVec.toNat_add, BitVec.toNat_ofNat] at e'; omega)
  bo _ _ _ _ _ h := h

section

/-- **The example's `pthread_create`**: a call from `st` that returns at `st'` having made `o` is one that
`SpawnOk` allows. -/
def twoSpawn {G : Type} (Call : LibCalls G) (rt : Runtime) (tb : BitVec 64) (g : G) (st : MachineState) (g' : G)
    (st' : MachineState) (o : Option (Thr MachineState)) : Prop :=
  SpawnOk Call (fun a b c d e f ↦ a = tb ∧ b = g ∧ c = st ∧ d = g' ∧ e = st' ∧ f = o) rt twoL

/-- The example's `pthread_create` meets `SpawnOk`. -/
theorem twoSpawn_ok {G : Type} (Call : LibCalls G) (rt : Runtime) : SpawnOk Call (twoSpawn Call rt) rt twoL :=
  fun tb g st g' st' o h ↦ h tb g st g' st' o ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The creator's return from `pthread_create` entered at `m`: RSP 8 higher, RAX `0` (a thread made), RCX `c`. -/
def twoRet (m : MachineData) (c : BitVec 64) : MachineState :=
  ⟨{ m with regs := ((m.regs.set64 .rsp (rspOf m + 8#64)).set64 .rax 0#64).set64 .rcx c }, retOf m⟩

/-- Worker `i` as the call from `m` makes it: at the start routine (RDX), its argument (RCX) in RDI, RSP in the
middle of its stack. -/
def twoNew (i : Nat) (m : MachineData) : Thr MachineState :=
  ⟨⟨{ regs := (({ fsBase := 0 } : MachineData).regs.set64 .rsp ((twoL.stack i).1 + 0x7ff8#64)).set64 .rdi (reg m .rcx),
      fsBase := ⟨twoL.tb i⟩ },
    Int64.ofBitVec (reg m .rdx)⟩, twoL.tb i, .run⟩

/-- **A successful call of the example's `pthread_create`** from `m` (direction flag clear) making worker `i`. -/
theorem twoSpawn_of {G : Type} (Call : LibCalls G) (rt : Runtime) {i : Nat} (hi : i < 3) (tb : BitVec 64) (g : G)
    {m : MachineData} (hdf : m.df = false) (pc : Int64) (c : BitVec 64) :
    twoSpawn Call rt tb g ⟨m, pc⟩ g (twoRet m c) (some (twoNew i m)) := by
  rintro _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨⟨rfl, ?_, fun _ _ ↦ rfl, ⟨fun r hr ↦ ?_, fun _ _ h ↦ h⟩, hdf, ?_⟩, fun t ht ↦ ?_, id⟩
  · simp [twoRet, rspOf, get64_set64_ne, get64_set64_self]
  · cases r <;> simp_all [twoRet, calleeSaved, get64_set64_ne]
  · simp [twoRet, NativeRustcX64.reg, get64_set64_ne, get64_set64_self]
  · cases ht
    refine ⟨i, hi, rfl, rfl, rfl, by simp [twoNew, NativeRustcX64.reg, get64_set64_self], rfl, ?_⟩
    simp only [twoNew, rspOf, get64_set64_ne _ _ (show Reg64.rdi ≠ .rsp by decide), get64_set64_self]
    rcases i with _ | _ | _ | i
    · simp only [twoL, exL, InRange]; decide
    · simp only [twoL, exL, InRange]; decide
    · simp only [twoL, exL, InRange]; decide
    · omega

end

section
variable [Host]

/-- Thread 0's state at its call: RSP in its stack, RDX `thread_start`, RCX the first box. -/
def twoM0 : MachineData :=
  { regs := ((({ fsBase := 0 } : MachineData).regs.set64 .rsp ((twoL.stack 0).1 + 0x8000#64)).set64 .rdx
      (Kraken.label! threadStartLabel).toBitVec).set64 .rcx box1, fsBase := ⟨twoL.tb 0⟩ }

/-- Thread 0 at `pc0`, about to spawn. -/
def twoT0 (pc0 : Int64) : Thr MachineState := ⟨⟨twoM0, pc0⟩, twoL.tb 0, .run⟩

/-- Thread 0's state after the first spawn (RCX now the second box) and after the second. -/
def twoL1 : MachineState := twoRet twoM0 box2
def twoL2 : MachineState := twoRet twoL1.data box2

/-- **Thread 0 alone**, every buffer empty, the library in `twoG`. -/
def twoS0 (pc0 : Int64) : Sys MachineState DataMem Ent (WLib (fun _ ↦ False)) :=
  ⟨∅, fun k ↦ if k = 0 then some (twoT0 pc0) else none, fun _ ↦ [], twoG⟩

/-- **After the first spawn**: worker 1 made (`Step.spawn`'s state). -/
def twoS1 (pc0 : Int64) : Sys MachineState DataMem Ent (WLib (fun _ ↦ False)) :=
  ⟨twoL1.data.dmem, fun k ↦ if k = 0 then some { twoT0 pc0 with st := twoL1 } else
      if k = 1 then some (twoNew 1 twoM0) else (twoS0 pc0).thr k,
    fun k ↦ if k = 1 then [] else (twoS0 pc0).buf k, twoG⟩

/-- **After the second spawn**: worker 2 made. -/
def twoS2 (pc0 : Int64) : Sys MachineState DataMem Ent (WLib (fun _ ↦ False)) :=
  ⟨twoL2.data.dmem, fun k ↦ if k = 0 then some { { twoT0 pc0 with st := twoL1 } with st := twoL2 } else
      if k = 2 then some (twoNew 2 twoL1.data) else (twoS1 pc0).thr k,
    fun k ↦ if k = 2 then [] else (twoS1 pc0).buf k, twoG⟩

/-- **A worker at its first moment, by the slot's lemmas**: born at `S'` by thread 0's step from `S`, where `SpawnOk`
holds, it has an empty buffer, reads memory, and runs at the spawner's RDX with RDI its RCX, in a block and a stack
of `twoL`. -/
theorem two_born {lib : Int64 → Prop} {Call : LibCalls (WLib (fun _ ↦ False))} {rt : Runtime}
    {S S' : Sys MachineState DataMem Ent (WLib (fun _ ↦ False))} {i : Nat}
    (h : Step (arch lib Call (twoSpawn Call rt)) 0 S S') (h0 : S.thr i = none) {t : Thr MachineState}
    (h1 : S'.thr i = some t) :
    S'.buf i = [] ∧ S'.view (arch lib Call (twoSpawn Call rt)) i = S'.mem ∧
      ∃ tp, S.thr 0 = some tp ∧ ∃ i' < twoL.T, t.tb = twoL.tb i' ∧ t.mode = .run ∧
        t.st.pc = Int64.ofBitVec (reg (view tp.st S.mem).data .rdx) ∧
        reg t.st.data .rdi = reg (view tp.st S.mem).data .rcx := by
  obtain ⟨tp, g, l, ht, -, -, hs, -, -, hb⟩ := step_born h h0 h1
  obtain ⟨i', hi', htb, hm, hpc, hdi, -⟩ := (twoSpawn_ok Call rt _ _ _ _ _ _ hs.1).2.1 t rfl
  exact ⟨hb, by simp [Sys.view, hb, Arch.view], tp, ht, i', hi', htb, hm, hpc, hdi⟩

/-- **Two workers starting at once** (any host, any library over `twoG`'s type, the library's state holding the two
boxes): thread 0's two steps are spawns of the model; at its first moment each worker, by `two_born` (the slot's
`step_born` with `SpawnOk`), has an empty buffer, reads memory, runs in `twoL`'s block `i` at `thread_start`'s entry
(its box live) with its box in RDI; worker 1 is as it was after worker 2's birth. -/
theorem two_start (lib : Int64 → Prop) (Call : LibCalls (WLib (fun _ ↦ False))) (rt : Runtime) (pc0 : Int64) :
    Step (arch lib Call (twoSpawn Call rt)) 0 (twoS0 pc0) (twoS1 pc0) ∧
      Step (arch lib Call (twoSpawn Call rt)) 0 (twoS1 pc0) (twoS2 pc0) ∧
      twoG.B box1 24 ∧ twoG.B box2 24 ∧
      (∀ i (S S' : Sys MachineState DataMem Ent (WLib (fun _ ↦ False))), (i = 1 ∧ S = twoS0 pc0 ∧ S' = twoS1 pc0 ∨
          i = 2 ∧ S = twoS1 pc0 ∧ S' = twoS2 pc0) →
        S.thr i = none ∧ ∃ t, S'.thr i = some t ∧ S'.buf i = [] ∧
          S'.view (arch lib Call (twoSpawn Call rt)) i = S'.mem ∧ t.mode = .run ∧ t.tb = twoL.tb i ∧
          BoxLive (rspOf t.st.data) t.st ∧ reg t.st.data .rdi = if i = 1 then box1 else box2) ∧
      (twoS2 pc0).thr 1 = (twoS1 pc0).thr 1 ∧ (twoS2 pc0).buf 1 = (twoS1 pc0).buf 1 := by
  have hdf0 : twoM0.df = false := rfl
  have hst1 : Step (arch lib Call (twoSpawn Call rt)) 0 (twoS0 pc0) (twoS1 pc0) :=
    Step.spawn (t := twoT0 pc0) 1 (by simp [twoS0]) rfl rfl (by simp [twoS0])
      ⟨twoSpawn_of Call rt (i := 1) (by decide) _ _ hdf0 pc0 box2, rfl, rfl⟩
  have hst2 : Step (arch lib Call (twoSpawn Call rt)) 0 (twoS1 pc0) (twoS2 pc0) :=
    Step.spawn (t := { twoT0 pc0 with st := twoL1 }) 2 (by simp [twoS1]) rfl rfl (by simp [twoS1, twoS0])
      ⟨twoSpawn_of Call rt (i := 2) (m := twoL1.data) (by decide) _ _ rfl _ box2, rfl, rfl⟩
  have hB1 : twoG.B box1 24 := ⟨.inl rfl, rfl⟩
  have hB2 : twoG.B box2 24 := ⟨.inr rfl, rfl⟩
  refine ⟨hst1, hst2, hB1, hB2, ?_, by simp [twoS2], by simp [twoS2]⟩
  rintro i S S' (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
  · have h0 : (twoS0 pc0).thr 1 = none := by simp [twoS0]
    have h1 : (twoS1 pc0).thr 1 = some (twoNew 1 twoM0) := by simp [twoS1]
    obtain ⟨hb, hv, tp, htp, i', -, htb, hm, hpc, hdi⟩ := two_born hst1 h0 h1
    have etp : tp = twoT0 pc0 := by simpa [twoS0] using htp.symm
    subst etp
    refine ⟨h0, _, h1, hb, hv, hm, rfl, .inl ?_, ?_⟩
    · rw [hpc]
      simp [X64.view, NativeRustcX64.reg, twoT0, twoM0, get64_set64_ne, get64_set64_self]
    · rw [hdi]
      simp [X64.view, NativeRustcX64.reg, twoT0, twoM0, get64_set64_self]
  · have h0 : (twoS1 pc0).thr 2 = none := by simp [twoS1, twoS0]
    have h1 : (twoS2 pc0).thr 2 = some (twoNew 2 twoL1.data) := by simp [twoS2]
    obtain ⟨hb, hv, tp, htp, i', -, htb, hm, hpc, hdi⟩ := two_born hst2 h0 h1
    have etp : tp = { twoT0 pc0 with st := twoL1 } := by simpa [twoS1] using htp.symm
    subst etp
    refine ⟨h0, _, h1, hb, hv, hm, rfl, .inl ?_, ?_⟩
    · rw [hpc]
      simp [X64.view, NativeRustcX64.reg, twoL1, twoRet, twoM0, get64_set64_ne, get64_set64_self]
    · rw [hdi]
      simp [X64.view, NativeRustcX64.reg, twoL1, twoRet, get64_set64_self]

end

end ProverAsm.Threads.Examples
