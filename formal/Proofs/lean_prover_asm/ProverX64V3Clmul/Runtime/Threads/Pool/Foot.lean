import ProverX64V3Clmul.Runtime.Threads.Pool.Dispatch

/-!
# A worker's footprint out of `drain` (threads, step 2)

`site_dispatch`'s `hC` asks, of every thread out of `drain` at a move, a footprint `FootAt` (what its step writes
and reads, what its buffer names). A worker in a segment of its loop (`WPos.free`, `WPos.into`) stands at a step
within `RW` that writes and reads only its loop frame (`WA`), its buffer naming its loop frame and what the paths not
walked left (`Bo`): `foot_seg`, on the data of those two places. At a load (`WPos.load`) it writes nothing and reads
only the generation or the entry word (`word_rd`, `reads_load`): `foot_load`.

Still open for `hC` (HANDOFF, eleventh part): the join and the exit, locked, read and write one pool word each,
stated so far with no read set (`join201`, `exit205`); `WPos.ret` (its buffer still holds `drain`'s writes); thread
0's site code between its bump and its close; the paths not walked (PoolOff's `off_foot`).
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.Lift (At IS)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)}

/-- **A worker at a step of its loop is within its footprint**: it writes only its loop frame (within any `Wo`
that holds it), reads only its loop frame, and its buffer names only `B` (within `Wo`). -/
theorem foot_seg (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) {i m : Nat} {sp : BitVec 64}
    {t : Thr MachineState} {s : MachineState} {mid : MachineState → Prop} {B Wo : BitVec 64 → Prop}
    (ht : (r.s m).thr i = some t) (hr : t.mode = .run) (hat : At (RW sp) t ((r.s m).view (arch lib Call Spawn) i) s)
    (hs : WA lib Call Spawn t.tb sp s mid) (hb : BufIn r i m B) (hBW : ∀ q, B q → Wo q)
    (hfW : ∀ q, InRange (wframe sp) 80 q → Wo q) : FootAt r i m Wo (InRange (wframe sp) 80) where
  wr hIS := DrainWalk.quietAt_anti r i (fun q hq hf ↦ hq (hfW q hf)) (stepAt_run hsys hsp ht hr hat hs.1 hIS).1
  rd _ t' ht' := by
    obtain rfl := Option.some.inj (ht.symm.trans ht')
    exact Lift.read_step (R := RW sp) (Lg := fun _ ↦ True) rfl hat hs.2 trivial
  buf := hb.mono hBW

/-- A place of the loop that `oneStep` checks is no library place. -/
theorem nolib_of_oneStep {k j : Nat} (hp : Placed Closure0Closure1Closure12.code k)
    (hlib : ∀ pc, lib pc → Host.exe.directivesAtAddress pc = []) {S S' : NativeRustcX64.Sym.SState}
    (h : DrainWalk.oneStep Closure0Closure1Closure12.code j S S' = true) : ¬ lib (Host.addrOf (k + j)) := fun hl ↦ by
  obtain ⟨dd, hd, hz⟩ := DrainWalk.oneStep_placed hp h
  obtain ⟨pre, h1, -⟩ := Host.directivesAtAddress_addrOf hd.cons.1 hz
  have h2 := h1.symm.trans (hlib _ hl)
  simp at h2

/-- **A load of a pool word reads only that word**, on the thread's own state and view. -/
theorem reads_load {k : Nat} (hp : Placed Closure0Closure1Closure12.code k)
    (hlib : ∀ pc, lib pc → Host.exe.directivesAtAddress pc = []) {p : BitVec 64} (hnw : NoWrap p poolBytes)
    {j o : Nat} {S' : NativeRustcX64.Sym.SState}
    (hj : DrainWalk.oneStep Closure0Closure1Closure12.code j (tWordRo o) S' = true) (ho : o + 8 ≤ poolBytes)
    (hz : BitVec.ofNat 64 o + BitVec.ofInt 64 (-(o : Int)) = 0#64) {l : MachineState} {V : DataMem}
    (hpc : l.pc = Host.addrOf (k + j)) (hb : reg l.data .r14 = p) (hmap : Mapped V (p + BitVec.ofNat 64 o) 8)
    {tb : BitVec 64} {g : G} {q : BitVec 64} (hq : Reads lib Call tb g l V q) : InRange (p + BitVec.ofNat 64 o) 8 q := by
  have hv : view l V = ⟨(view l V).data, Host.addrOf (k + j)⟩ := by
    show (⟨_, l.pc⟩ : MachineState) = _; rw [hpc]; rfl
  have hs : NativeRustcX64.Sym.step1Acc (InRange (p + BitVec.ofNat 64 o) 8) (fun _ ↦ False) Host.exe (view l V)
      fun _ ↦ True := by
    rw [hv]; exact word_rd hp ho hz hj hb hnw hmap
  exact Lift.reads_rd (fun h ↦ nolib_of_oneStep hp hlib hj (hpc ▸ h)) hs hq

/-- **A worker at a load of a pool word is within its footprint**: the load writes nothing (within any `Wo`),
reads only the generation or the entry word, and its buffer names only `B` (within `Wo`). -/
theorem foot_load (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) {k : Nat}
    (hp : Placed Closure0Closure1Closure12.code k) (hlib : ∀ pc, lib pc → Host.exe.directivesAtAddress pc = [])
    {p sp : BitVec 64} (hnw : NoWrap p poolBytes) {i m j : Nat} {t : Thr MachineState} {B Wo : BitVec 64 → Prop}
    (ht : (r.s m).thr i = some t) (hr : t.mode = .run) (hj : j ∈ [63, 191, 195, 207]) (hw : WReg k sp p j t.st)
    (hmG : Mapped ((r.s m).view (arch lib Call Spawn) i) (p + BitVec.ofNat 64 0) 8)
    (hmE : Mapped ((r.s m).view (arch lib Call Spawn) i) (p + BitVec.ofNat 64 256) 8)
    (hb : BufIn r i m B) (hBW : ∀ q, B q → Wo q) :
    FootAt r i m Wo (fun q ↦ InRange (p + BitVec.ofNat 64 0) 8 q ∨ InRange (p + BitVec.ofNat 64 256) 8 q) where
  wr hIS := by
    have hat : Lift.At (fun d₁ d₂ ↦ d₂ = d₁) t ((r.s m).view (arch lib Call Spawn) i)
        (view t.st ((r.s m).view (arch lib Call Spawn) i)) := ⟨rfl, rfl⟩
    exact (stepAt_run hsys hsp ht hr hat (load_at (F := fun q ↦ ¬ Wo q) hp hlib hnw hj hw hmG hmE) hIS).1
  rd _ t' ht' q hq := by
    obtain rfl := Option.some.inj (ht.symm.trans ht')
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact .inl (reads_load hp hlib hnw ok63R (by decide) (by decide) hw.1 hw.2.2 hmG hq)
    · exact .inl (reads_load hp hlib hnw ok191R (by decide) (by decide) hw.1 hw.2.2 hmG hq)
    · exact .inr (reads_load hp hlib hnw ok195R (by decide) (by decide) hw.1 hw.2.2 hmE hq)
    · exact .inl (reads_load hp hlib hnw ok207R (by decide) (by decide) hw.1 hw.2.2 hmG hq)
  buf := hb.mono hBW

end

end ProverAsm.Threads.Pool
