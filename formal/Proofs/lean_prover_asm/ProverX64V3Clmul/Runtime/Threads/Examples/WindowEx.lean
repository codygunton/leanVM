import ProverX64V3Clmul.Runtime.Threads.Examples.RecFacts
import ProverX64V3Clmul.Runtime.Threads.Start.Witness
import ProverX64V3Clmul.Runtime.Threads.LibExamples

/-!
# `WindowThm`'s premises at `replicate` with two threads: the pieces (threads, the examples)

Cody's order: before `WindowThm` is proved, its premises at `repl_window` hold together at one state with `T = 2`, on
the recorded host, the library's contracts the only premise left (`libModel_exists`). This file gives the pieces over
any host with the recorded host's facts (`RecFacts`); `ProverAsm/P03/WindowEx.lean` closes them at the recorded host.

- `spawnAt`: `pthread_create` at its entry, succeeding (`LibExamples.newSpawn`).
- `winLib_rec`: `WinLib` from `libModel_exists`, the pool a live block of every library state, the threads' own
  bytes, the pool's and the image's none of the library's.
-/

namespace ProverAsm.Threads.Examples

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.Pool ProverAsm.Threads.Start ProverAsm.Threads.Site

section
variable [Host]

/-- **`pthread_create` at its entry, succeeding**: thread `i` of `L` at the start routine on the RSP `sp`, no byte and
no state of the library changed (`LibExamples.newSpawn`), only at `pthread_create`'s entry. -/
def spawnAt {G : Type} (L : PoolLayout) (i : Nat) (sp : BitVec 64) (tb : BitVec 64) (g : G) (st : MachineState)
    (g' : G) (st' : MachineState) (o : Option (Thr MachineState)) : Prop :=
  st.pc = Kraken.label! "pthread_create" ∧ LibExamples.newSpawn L i sp tb g st g' st' o

/-- The bytes no library state owns in the example: the threads' own, the pool's, the image's. -/
def ThEx (L : PoolLayout) (q : BitVec 64) : Prop := ThreadsOwn L q ∨ InRange L.p poolBytes q ∨ HostImage q

/-- The pool, a live block of every library state. -/
def BlEx {G : Type} (L : PoolLayout) (_ : G) (p : BitVec 64) (n : Nat) : Prop := p = L.p ∧ n = poolBytes

theorem pthread_lib {lib : Int64 → Prop} (hT : TextOk lib) : lib (Kraken.label! "pthread_create") :=
  hT.entries _ (by simp [libEntries])

/-- `__errno_location` is a place of the library whose text is `lib` (`ParkFeet.herr`). -/
theorem errno_lib {lib : Int64 → Prop} (hT : TextOk lib) : lib (Kraken.label! "__errno_location") :=
  hT.entries _ (by simp [libEntries])

/-- `pthread_create` is not `syscall` (`OtherApart`). -/
theorem pthread_ne_syscall (hO : OtherApart) : Kraken.label! "pthread_create" ≠ Kraken.label! "syscall" := fun e ↦
  hO.2 (Kraken.label! "pthread_create") (List.mem_map.mpr ⟨"pthread_create", by simp [otherNames], rfl⟩)
    (by simp [e])

/-- **`ParkFeet.hns` for `spawnAt`**: a succeeding `pthread_create` is at neither `syscall` nor `__errno_location`. -/
theorem spawnAt_ns (hO : OtherApart) (hne : Kraken.label! "pthread_create" ≠ Kraken.label! "__errno_location")
    {G : Type} (L : PoolLayout) (i : Nat) (sp : BitVec 64) :
    ∀ tb (g : G) st g' st' o, spawnAt L i sp tb g st g' st' o →
      st.pc ≠ Kraken.label! "syscall" ∧ st.pc ≠ Kraken.label! "__errno_location" :=
  fun _ _ _ _ _ _ h ↦ ⟨h.1 ▸ pthread_ne_syscall hO, h.1 ▸ hne⟩

theorem pthread_not_mem (hO : OtherApart) : ¬ MemPc (Kraken.label! "pthread_create") := by
  have h := hO.2 (Kraken.label! "pthread_create")
    (List.mem_map.mpr ⟨"pthread_create", by simp [otherNames], rfl⟩)
  rintro (e | e | e | e) <;> exact h (by simp [e])

/-- **`WinLib` at a host with the recorded host's facts**: the library `C` of `libModel_exists` for the bytes
`ThEx L`, `spawnAt` for `pthread_create`, the pool `BlEx`, the image `HostImage`; `C` in order at every state and
owning the state's own bytes `g.O` only. -/
theorem winLib_rec {lib : Int64 → Prop} (F : RecFacts lib) (rt : Runtime) (L : PoolLayout) (i : Nat)
    (sp : BitVec 64) :
    ∃ C : LibCalls (WLib fun q ↦ ThEx L q ∨ HostImage q), LibModel rt C lib L.errnoOff ∧ OwnApart C (ThEx L) ∧
      WinLib lib C (spawnAt L i sp) rt (BlEx L) HostImage (ThEx L) ∧ (∀ g, C.ok g) ∧ ∀ g q, C.own g q ↔ g.O q := by
  obtain ⟨C, hM, -, hA, hok, hown⟩ := libModel_exists F.apart F.start F.other rt lib F.text L.errnoOff (ThEx L)
  obtain ⟨B, K, hc⟩ := hM
  refine ⟨C, ⟨B, K, hc⟩, hA, ?_, hok, hown⟩
  exact
    { hsys := F.text.entries _ (by simp [libEntries])
      hsp := fun _ _ _ _ _ _ h ↦ h.1 ▸ pthread_lib F.text
      hC0 := hc.mem
      hLA := F.apart
      hlibM := by rintro _ (rfl | rfl | rfl | rfl) <;> exact F.text.entries _ (by simp [libEntries])
      hspM := fun _ _ _ _ _ _ h ↦ h.1 ▸ pthread_not_mem F.other
      hAC := fun g _ ↦ ⟨fun p n hB j hj ↦ by
          obtain ⟨rfl, rfl⟩ := hB
          exact hA g _ (.inr (.inl (in_add hj (by decide)))),
        fun q hq ↦ hA g q (.inr (.inr hq))⟩
      hTh := hA }

/-- The directive `j` of `c` is an instruction. -/
def isInstrAt (c : List Directive) (j : Nat) : Bool :=
  match c[j]? with
  | some (.instr _) => true
  | _ => false

/-- **An instruction of placed code is at no place of the library** whose text is `lib` (`TextOk.off`: a directive
with bytes at a place of `lib` is data). The instruction-only form of `LibOffProg` (`LibOffProg` itself is false on
the recorded host, `libOff_not_syscall`). -/
theorem notLib_instr {lib : Int64 → Prop} (hT : TextOk lib) {c : List Directive} {k j : Nat} (hp : Placed c k)
    (hj : isInstrAt c j = true) : ¬ lib (Host.addrOf (k + j)) := by
  unfold isInstrAt at hj
  split at hj
  · rename_i i hi
    have hlt := (List.getElem?_eq_some_iff.mp hi).1
    have hg : Host.prog[k + j]? = some (.instr i) := by
      rw [(List.isInfixAt_iff_getElem?.mp hp.1) j hlt, (List.getElem?_eq_some_iff.mp hi).2]
    have hz : 0 < Host.layout.size (k + j) := by
      unfold Kraken.Layout.size
      rw [hg]
      exact Host.layout.instrSize_pos _
    intro hl
    exact hT.off _ _ hg hz hl
  · cases hj

/-- **`WinCode` but `LibOffProg`** (false on the recorded host; the instruction-only form is `notLib_instr`): the
loop and `drain` placed, the join (201) and the exit (205) no places of the library, the stop entries alone. -/
theorem winCode_rest {lib : Int64 → Prop} (F : RecFacts lib) :
    ∃ k kD, Placed Closure0Closure1Closure12.code k ∧ Placed ParallelDrain.code kD ∧
      ¬ lib (Host.addrOf (k + 201)) ∧ ¬ lib (Host.addrOf (k + 205)) ∧
      LabelsAlone ProverX64V3Clmul.DispKit.stopLabels := by
  obtain ⟨k, hk⟩ := F.loop
  obtain ⟨kD, hkD⟩ := F.drain
  exact ⟨k, kD, hk, hkD, notLib_instr F.text hk (by decide +kernel), notLib_instr F.text hk (by decide +kernel),
    F.stops⟩

end

end ProverAsm.Threads.Examples
