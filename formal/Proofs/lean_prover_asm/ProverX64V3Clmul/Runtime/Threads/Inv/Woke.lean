import ProverX64V3Clmul.Runtime.Threads.Inv.Window

/-!
# A woken thread returns from its futex wait (the pool's invariant, x86)

`WinInst.woke` asks that a woken thread, at a state of the invariant, has a step. On x86 its one step is
`Step.resume`: the return of the pinned futex wait (`FutexCalls`' `FutexWaitIn`), a library call with one end
(`FutexCalls`' last clause). `resume_of`: with the thread's buffer empty and the wait's contract premises holding of
its view (the call at `syscall` with the pinned wait's arguments, `Call.call` with no post), that step exists. What
`woke` then owes of the invariant: a thread that is not running has an empty buffer (it slept with one, and no move
of another thread adds to it), and its wait's contract premises hold of its view while it sleeps.
-/

namespace ProverAsm.Threads.Inv

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **A woken thread at the pinned futex wait returns** (`Step.resume`): its buffer empty, its state at `syscall`
with the wait's arguments (`FutexWaitPre`) on its view, and the call's contract premises holding (`Call.call` with no
post), the call's one end (`FutexCalls`) and its entries (every byte listed, `libEntries_of`) make the move. -/
theorem resume_of {rt : Runtime} {off : BitVec 64} (hsys : lib (Kraken.label! "syscall"))
    (hFC : FutexCalls rt Call off) {S : Sys MachineState DataMem Ent G} {i : Nat} {t : Thr MachineState}
    (ht : S.thr i = some t) (hw : t.mode = .woken) (hb : S.buf i = [])
    (hpc : t.st.pc = Kraken.label! "syscall") (hpre : FutexWaitPre (view t.st S.mem).data)
    (hcall : Call.call t.tb S.lib (view t.st S.mem) fun _ _ ↦ True) :
    ∃ S', Step (arch lib Call Spawn) i S S' := by
  obtain ⟨-, -, hiff, hex⟩ := (hFC t.tb S.lib (view t.st S.mem) hpc).2 hpre
  obtain ⟨g0, st0, hdet⟩ := hex hcall
  obtain ⟨es, hes⟩ := libEntries_of
    (W := fun q ↦ Call.wr t.tb S.lib (view t.st S.mem) q ∨ Call.own S.lib q ∨ Call.own g0 q)
    (fd := Call.fenced t.tb S.lib (view t.st S.mem)) (m := S.mem) (m' := st0.data.dmem)
    (wl := (List.range (2 ^ 64)).map (BitVec.ofNat 64)) fun a _ ↦
      List.mem_map.mpr ⟨a.toNat, List.mem_range.mpr a.isLt, by simp⟩
  have hmv : Moves (arch lib Call Spawn) t.tb S.lib (t.st, S.mem) g0 (st0, es) := by
    refine ⟨.inl ⟨hpc ▸ hsys, ?_⟩, fun P hP ↦ ?_⟩
    · have h := (hiff _).1 hcall
      exact (hiff _).2 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        fun _ _ _ _ _ _ ↦ trivial⟩
    · rcases hP with ⟨-, hP⟩ | ⟨hl, -⟩
      · exact hdet.2 _ hP hdet.1 es hes
      · exact absurd (hpc ▸ hsys) hl
  exact ⟨_, .resume ht hw hb hmv rfl⟩

end ProverAsm.Threads.Inv
