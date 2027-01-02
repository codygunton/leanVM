import ProverX64V3Clmul.Runtime.Threads.Pool.Dispatch
import Elf.X64.Sym.WalkIn

/-!
# A worker's footprint out of `drain` (threads, step 2)

The footprint table (`pool_feet`) asks, of every thread out of `drain` at a move, a footprint `FootAt` (what its step writes
and reads, what its buffer names). A worker in a segment of its loop (`WPos.free`, `WPos.into`) stands at a step
within `RW` that writes and reads only its loop frame (`WA`), its buffer naming its loop frame and what the paths not
walked left (`Bo`): `foot_seg`, on the data of those two places. At a load (`WPos.load`) it writes nothing and reads
only the generation or the entry word (`word_rd`, `reads_load`): `foot_load`. At the join (201) and the exit (205)
it reads and writes only the entry word and `exited` (`join_in`, `exit_in`): `foot_join`, `foot_exit`. `foot_in` is
the general form: a thread whose own state on its view steps within `Rd` and `Wr` (`step1In`, no place of the
library) is within its footprint.

Still open for `hC`: `WPos.ret` (its buffer still holds `drain`'s writes); thread 0's
position through the window (`Pool/Site0.lean` has its footprint at each state of the site's walks); the paths not
walked (PoolOff's `off_foot`).
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.Lift (At IS)

section
variable [Host] {k : Nat} {m : MachineData} {p : BitVec 64}

/-- **The join reads and writes only the entry word** (`lock cmpxchgq %rcx, 256(%r14)`, directive 201), from any
memory in which it is data. -/
theorem join_in (hp : Placed Closure0Closure1Closure12.code k) (hb : reg m .r14 = p) (hnw : NoWrap p poolBytes)
    (hmap : Mapped m.dmem (entryAt p) 8) :
    Sym.step1Acc (InRange (entryAt p) 8) (InRange (entryAt p) 8) Host.exe ⟨m, Host.addrOf (k + 201)⟩
      fun _ ↦ True := by
  obtain ⟨hwf, hm⟩ := envJ_ok hb hnw hmap
  have hk := NativeRustcX64.Sym.Cfg.placed_infix hp joinD_at
  have hz : 0 < Host.layout.size (k + 201) := by
    unfold Kraken.Layout.size
    rw [hk.cons.1]
    exact Host.layout.instrSize_pos _
  refine Kraken.Effects.AllAcc.mono (fun q hq ↦ ?_) (fun q hq ↦ ?_)
    ((DrainWalk.step1Acc_of_interp hk hz (Sym.ok_lockCmpxchgFork
      ⟨Host.addrOf (k + 201), Host.addrOf (k + 201 + 1)⟩ hwf.toWFRo hm joinR_eq)).post fun _ _ ↦ trivial)
  · obtain ⟨r, b, n, hr, i, hi, rfl⟩ := hq
    match r, hr with
    | 0, hr =>
      simp at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact inRange_ofNat hi (by decide)
    | _ + 1, hr => simp at hr
  · obtain ⟨r, b, n, hr, -, i, hi, rfl, -⟩ := hq
    match r, hr with
    | 0, hr =>
      simp at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact inRange_ofNat hi (by decide)
    | _ + 1, hr => simp at hr

/-- **The exit reads and writes only `exited`** (`lock incq 384(%r14)`, directive 205), from any memory in which it
is data. -/
theorem exit_in (hp : Placed Closure0Closure1Closure12.code k) (hb : reg m .r14 = p) (hnw : NoWrap p poolBytes)
    (hmap : Mapped m.dmem (exitedAt p) 8) :
    Sym.step1Acc (InRange (exitedAt p) 8) (InRange (exitedAt p) 8) Host.exe ⟨m, Host.addrOf (k + 205)⟩
      fun _ ↦ True := by
  obtain ⟨hwf, hm⟩ := envX_ok hb hnw hmap
  refine Kraken.Effects.AllAcc.mono (fun q hq ↦ ?_) (fun q hq ↦ ?_)
    ((DrainWalk.oneStep_sound hp ok205 hwf.toWFRo hm).post fun _ _ ↦ trivial)
  · obtain ⟨r, b, n, hr, i, hi, rfl⟩ := hq
    match r, hr with
    | 0, hr =>
      simp at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact inRange_ofNat hi (by decide)
    | _ + 1, hr => simp at hr
  · obtain ⟨r, b, n, hr, -, i, hi, rfl, -⟩ := hq
    match r, hr with
    | 0, hr =>
      simp at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact inRange_ofNat hi (by decide)
    | _ + 1, hr => simp at hr

end

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)}

/-- **A thread at a step of the sequential proofs is within its footprint**: at no place of the library, its own
state on its view steps within `Rd` and `Wr` (`step1In`); so its step writes only `Wr` (within `Wo`), reads only
`Rd`, and its buffer names only `B` (within `Wo`). -/
theorem foot_in (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) {i m : Nat} {t : Thr MachineState}
    {Rd Wr Wo B : BitVec 64 → Prop} {P : MachineState → Prop}
    (ht : (r.s m).thr i = some t) (hr : t.mode = .run) (hl : ¬ lib t.st.pc)
    (hs : step1In Host.exe Rd Wr (view t.st ((r.s m).view (arch lib Call Spawn) i)) P)
    (hb : BufIn r i m B) (hBW : ∀ q, B q → Wo q) (hWW : ∀ q, Wr q → Wo q) : FootAt r i m Wo Rd := by
  have hat : At (Ag Rd Wr) t ((r.s m).view (arch lib Call Spawn) i)
      (view t.st ((r.s m).view (arch lib Call Spawn) i)) := ⟨rfl, fun _ _ ↦ rfl⟩
  have hA := Lift.stepA_of_acc (lib := lib) (Call := Call) (Spawn := Spawn) (tb := t.tb) (F := fun q ↦ ¬ Wo q)
    (W := fun _ ↦ False) (Lg := fun _ ↦ True) (R := Ag Rd Wr)
    (s := view t.st ((r.s m).view (arch lib Call Spawn) i)) (fun _ _ h ↦ h) (fun _ _ _ _ _ _ _ h ↦ h)
    (fun q _ ↦ Site.mem_allAddrs q) (fun q hq hw ↦ hq (hWW q hw)) hl (NativeRustcX64.Sym.step1Acc_iff.mpr hs)
  exact {
    wr := fun hIS ↦ (stepAt_run hsys hsp ht hr hat hA.1 hIS).1
    rd := fun _ t' ht' ↦ by
      obtain rfl := Option.some.inj (ht.symm.trans ht')
      exact Lift.read_step rfl hat hA.2 trivial
    buf := hb.mono hBW }

/-- **A thread at a step of the sequential proofs keeps every byte off `Wr`** (`foot_in`'s write half, whatever its
buffer holds). -/
theorem quiet_in (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) {i m : Nat} {t : Thr MachineState}
    {Rd Wr : BitVec 64 → Prop} {P : MachineState → Prop}
    (ht : (r.s m).thr i = some t) (hr : t.mode = .run) (hl : ¬ lib t.st.pc)
    (hs : step1In Host.exe Rd Wr (view t.st ((r.s m).view (arch lib Call Spawn) i)) P) (hIS : IS r i m) :
    Lift.QuietAt r i (fun q ↦ ¬ Wr q) m := by
  have hat : At (Ag Rd Wr) t ((r.s m).view (arch lib Call Spawn) i)
      (view t.st ((r.s m).view (arch lib Call Spawn) i)) := ⟨rfl, fun _ _ ↦ rfl⟩
  have hA := Lift.stepA_of_acc (lib := lib) (Call := Call) (Spawn := Spawn) (tb := t.tb) (F := fun q ↦ ¬ Wr q)
    (W := fun _ ↦ False) (Lg := fun _ ↦ True) (R := Ag Rd Wr)
    (s := view t.st ((r.s m).view (arch lib Call Spawn) i)) (fun _ _ h ↦ h) (fun _ _ _ _ _ _ _ h ↦ h)
    (fun q _ ↦ Site.mem_allAddrs q) (fun q hq hw ↦ hq hw) hl (NativeRustcX64.Sym.step1Acc_iff.mpr hs)
  exact (stepAt_run hsys hsp ht hr hat hA.1 hIS).1

/-- A thread at the loop's place `j` stands, on its view, at `⟨_, k + j⟩`. -/
theorem view_at {k j : Nat} {sp p : BitVec 64} {st : MachineState} {d : DataMem} (hw : WReg k sp p j st) :
    view st d = ⟨(view st d).data, Host.addrOf (k + j)⟩ := by
  show (⟨_, st.pc⟩ : MachineState) = _; rw [hw.1]; rfl

/-- **A worker at its join is within its footprint**: it reads and writes only the entry word (within `Wo`), its
buffer naming only `B` (within `Wo`). -/
theorem foot_join (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) {k : Nat}
    (hp : Placed Closure0Closure1Closure12.code k) (hl201 : ¬ lib (Host.addrOf (k + 201))) {p sp : BitVec 64}
    (hnw : NoWrap p poolBytes) {i m : Nat} {t : Thr MachineState} {B Wo : BitVec 64 → Prop}
    (ht : (r.s m).thr i = some t) (hr : t.mode = .run) (hw : WReg k sp p 201 t.st)
    (hmE : Mapped ((r.s m).view (arch lib Call Spawn) i) (entryAt p) 8)
    (hb : BufIn r i m B) (hBW : ∀ q, B q → Wo q) (hEW : ∀ q, InRange (entryAt p) 8 q → Wo q) :
    FootAt r i m Wo (InRange (entryAt p) 8) := by
  have hs := join_in (m := (view t.st ((r.s m).view (arch lib Call Spawn) i)).data) hp hw.2.2 hnw hmE
  rw [← view_at hw] at hs
  exact foot_in hsys hsp ht hr (hw.1 ▸ hl201) (NativeRustcX64.Sym.step1Acc_iff.mp hs) hb hBW hEW

/-- **A worker's join keeps every byte off the entry word.** -/
theorem quiet_join (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) {k : Nat}
    (hp : Placed Closure0Closure1Closure12.code k) (hl201 : ¬ lib (Host.addrOf (k + 201))) {p sp : BitVec 64}
    (hnw : NoWrap p poolBytes) {i m : Nat} {t : Thr MachineState}
    (ht : (r.s m).thr i = some t) (hr : t.mode = .run) (hw : WReg k sp p 201 t.st)
    (hmE : Mapped ((r.s m).view (arch lib Call Spawn) i) (entryAt p) 8) (hIS : IS r i m) :
    Lift.QuietAt r i (fun q ↦ ¬ InRange (entryAt p) 8 q) m := by
  have hs := join_in (m := (view t.st ((r.s m).view (arch lib Call Spawn) i)).data) hp hw.2.2 hnw hmE
  rw [← view_at hw] at hs
  exact quiet_in hsys hsp ht hr (hw.1 ▸ hl201) (NativeRustcX64.Sym.step1Acc_iff.mp hs) hIS

/-- **A worker's exit keeps every byte off `exited`.** -/
theorem quiet_exit (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) {k : Nat}
    (hp : Placed Closure0Closure1Closure12.code k) (hl205 : ¬ lib (Host.addrOf (k + 205))) {p sp : BitVec 64}
    (hnw : NoWrap p poolBytes) {i m : Nat} {t : Thr MachineState}
    (ht : (r.s m).thr i = some t) (hr : t.mode = .run) (hw : WReg k sp p 205 t.st)
    (hmX : Mapped ((r.s m).view (arch lib Call Spawn) i) (exitedAt p) 8) (hIS : IS r i m) :
    Lift.QuietAt r i (fun q ↦ ¬ InRange (exitedAt p) 8 q) m := by
  have hs := exit_in (m := (view t.st ((r.s m).view (arch lib Call Spawn) i)).data) hp hw.2.2 hnw hmX
  rw [← view_at hw] at hs
  exact quiet_in hsys hsp ht hr (hw.1 ▸ hl205) (NativeRustcX64.Sym.step1Acc_iff.mp hs) hIS

/-- **A worker at its exit is within its footprint**: it reads and writes only `exited` (within `Wo`), its buffer
naming only `B` (within `Wo`). -/
theorem foot_exit (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) {k : Nat}
    (hp : Placed Closure0Closure1Closure12.code k) (hl205 : ¬ lib (Host.addrOf (k + 205))) {p sp : BitVec 64}
    (hnw : NoWrap p poolBytes) {i m : Nat} {t : Thr MachineState} {B Wo : BitVec 64 → Prop}
    (ht : (r.s m).thr i = some t) (hr : t.mode = .run) (hw : WReg k sp p 205 t.st)
    (hmX : Mapped ((r.s m).view (arch lib Call Spawn) i) (exitedAt p) 8)
    (hb : BufIn r i m B) (hBW : ∀ q, B q → Wo q) (hXW : ∀ q, InRange (exitedAt p) 8 q → Wo q) :
    FootAt r i m Wo (InRange (exitedAt p) 8) := by
  have hs := exit_in (m := (view t.st ((r.s m).view (arch lib Call Spawn) i)).data) hp hw.2.2 hnw hmX
  rw [← view_at hw] at hs
  exact foot_in hsys hsp ht hr (hw.1 ▸ hl205) (NativeRustcX64.Sym.step1Acc_iff.mp hs) hb hBW hXW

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
    (hlib : LibOffProg lib) {S S' : NativeRustcX64.Sym.SState}
    (h : DrainWalk.oneStep Closure0Closure1Closure12.code j S S' = true) : ¬ lib (Host.addrOf (k + j)) :=
  hlib _ k j hp (DrainWalk.oneStep_lt h)

/-- **A load of a pool word reads only that word**, on the thread's own state and view. -/
theorem reads_load {k : Nat} (hp : Placed Closure0Closure1Closure12.code k)
    (hlib : LibOffProg lib) {p : BitVec 64} (hnw : NoWrap p poolBytes)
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
    (hp : Placed Closure0Closure1Closure12.code k) (hlib : LibOffProg lib)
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
