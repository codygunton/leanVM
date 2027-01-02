import ProverX64V3Clmul.Runtime.Threads.Start.Hyps
import ProverX64V3Clmul.Runtime.Threads.Start.WalkPc
import ProverX64V3Clmul.Runtime.Threads.Start.Count

/-!
# The start's run, piece by piece (threads, a thread's start)

`start_safe` composes the start's pieces at the run level, as `drain_safe_rd` composes `drain`'s. The pieces are of
two kinds:

- **runs of steps within the rely** (`Eventually` of `StepP`): the frame segments, the accesses, and the library calls
  that leave the library's state as it was (`TlsCalls`, `MemCalls`). `spos_upto` takes one from a position
  (`SPos`) to its end, at a fresh moment, or leaves the thread running at `M`;
- **a library call that changes the library's state** (`StartCalls`' entries, `free`), one step. After it the run's
  postcondition cannot say that the kept bytes outside the thread's stack and TLS block are unchanged (its contract
  lets the library take bytes, and the postcondition cannot name the library's new state), so it is taken alone,
  as `drain_safe` takes its `lock xadd`: `call_upto`, with a larger `F₂` (the kept bytes the call does not write)
  for that step, gives the kept bytes of the view after it as they were before it, from `Quiet` and the library
  owning none of them (`StartHyp.not_own`).

Each step carries the place it starts from (`StepP`'s `Ok`): a place of the start (`StartPlace`), which the running
case of `StartSafeAt` states. Every step reads within `Rd` (`ReadOn`, `SPos`); for the start it is `StartRd`.

The rely and the library's states are asked for under a guard (`Guard`): only at the moments thread `i` stands at a
state of `Inv`, and just after a step from one. Each step of a run stands at a state of `Inv` (`StepP`'s `Inv`), so
the pieces ask for nothing at the other moments. The stages before the box's `free` take `Inv` a state where the box
is live (`BoxOn`, `BoxNotLib` are only about those); with `Inv` true everywhere the guard is `KeepOn` and the library's
states at every moment (`Guard.of_all`).
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Threads.Lift (StepA)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {tb : BitVec 64} {F : BitVec 64 → Prop}

variable (lib Call Spawn) in
/-- **A step of the start from a place `Ok`, at a state of `Inv`**: a step within `R` that reads atomically, only
`Rd` (`StepA`), from a state whose `pc` is a place of `Ok` and which is a state of `Inv` (the guard under which the
pieces ask for the rely, `Guard`). -/
def StepP (tb : BitVec 64) (F W Rd : BitVec 64 → Prop) (R : DataMem → DataMem → Prop) (Lg : G → Prop)
    (Ok : Int64 → Prop) (Inv : MachineState → Prop) (s : MachineState) (P : MachineState → Prop) : Prop :=
  StepA lib Call Spawn tb F W Rd R Lg s P ∧ Ok s.pc ∧ Inv s

/-- **Thread `i`'s start stands at `s` at the fresh moment `m`** (`PosA`), its steps from `n` having read only
`Rd`. -/
def SPos (r : Run (arch lib Call Spawn)) (i n : Nat) (tb : BitVec 64) (F Rd : BitVec 64 → Prop)
    (R : DataMem → DataMem → Prop) (s : MachineState) (m : Nat) : Prop :=
  DrainWalk.PosA r i n tb F R s m ∧ Lift.ReadOn r i Rd n m

/-- **Thread `i`'s steps from `a` up to `b` keep `DTORS`' 8 bytes on its view** (the library's `DtorsKey` needs them,
`OwnStep`). -/
def DKept (r : Run (arch lib Call Spawn)) (i a b : Nat) : Prop :=
  ∀ k, a ≤ k → k < b → Lift.IS r i k → ∀ q, InRange (addrOf dtorsKeyLabel) 8 q →
    ((r.s (k + 1)).view (arch lib Call Spawn) i).get? q = ((r.s k).view (arch lib Call Spawn) i).get? q

/-- **Thread `i` stands at a state of `Inv` at `k`.** -/
def StandsAt (r : Run (arch lib Call Spawn)) (i : Nat) (Inv : MachineState → Prop) (k : Nat) : Prop :=
  ∃ t, (r.s k).thr i = some t ∧ Inv t.st

/-- **The rely and the library's states while thread `i` stands at a state of `Inv`**, from `a` up to `b`, its steps
since `n₀` having kept `F`: at each moment it stands at such a state, the others' move keeps `R` on its view (as
`KeepOn`), and the library's state is in `Lg` there (`now`) and at the moment after (`next`). `Inv` reads no memory
(`onView`). The start's stages before the box's `free` take `BoxLive`'s states, where `BoxOn` and `BoxNotLib` give the
rely that keeps the box and the library's states that own none of it; `Guard.of_all` is the guard of `Inv` true
everywhere. -/
structure Guard (r : Run (arch lib Call Spawn)) (i : Nat) (F : BitVec 64 → Prop) (R : DataMem → DataMem → Prop)
    (Lg : G → Prop) (Inv : MachineState → Prop) (n₀ a b : Nat) : Prop where
  onView : ∀ st d, Inv (view st d) ↔ Inv st
  keep : ∀ k, a ≤ k → k < b → ¬ Lift.IS r i k → Lift.Quiet r i F n₀ k → StandsAt r i Inv k →
    R ((r.s k).view (arch lib Call Spawn) i) ((r.s (k + 1)).view (arch lib Call Spawn) i)
  now : ∀ k, a ≤ k → k ≤ b → StandsAt r i Inv k → Lg (r.s k).lib
  next : ∀ k, a ≤ k → k < b → StandsAt r i Inv k → Lg (r.s (k + 1)).lib

variable (lib) in
/-- **What the stages before the box's `free` ask of the guard's states `Inv`**: a state at one of `thread_start`'s
directives before the free (`TsBox`), one at an entry of the library other than `free`'s with RSP in the 160 bytes
below `sp` (the calls of `thread_start` and `lazy_init` before the free), and one at the placed stub
`__tls_get_addr@PLT` with RSP there (the TLS calls before the free), is a state of `Inv`. `BoxInv`, where the box is
live and the thread is not at `free`'s entry, is one. -/
structure InvOk (sp : BitVec 64) (Inv : MachineState → Prop) : Prop where
  code : ∀ s, TsBox s.pc → Inv s
  lazy : ∀ s, LzPc s.pc → Inv s
  call : ∀ s, lib s.pc → s.pc ≠ Kraken.label! glibcAlloc.free → InRange (sp - 160#64) 160 (rspOf s.data) → Inv s
  stub : ∀ ks s, Placed tlsStubCode ks → s.pc = Kraken.label! "__tls_get_addr@PLT" →
    InRange (sp - 160#64) 160 (rspOf s.data) → Inv s

section
variable {r : Run (arch lib Call Spawn)} {i : Nat} {Inv : MachineState → Prop} {n₀ a b : Nat}

theorem Guard.mono (h : Guard r i F R Lg Inv n₀ a b) {a' b' : Nat} (ha : a ≤ a') (hb : b' ≤ b) :
    Guard r i F R Lg Inv n₀ a' b' :=
  ⟨h.onView, fun k h1 h2 ↦ h.keep k (by omega) (by omega), fun k h1 h2 ↦ h.now k (by omega) (by omega),
    fun k h1 h2 ↦ h.next k (by omega) (by omega)⟩

/-- The guard for a larger `F₂`, its steps counted from `m` (as `DrainWalk.keepOn_restart`). -/
theorem Guard.restart {F₂ : BitVec 64 → Prop} (hF : ∀ q, F q → F₂ q) {m : Nat} (h : Guard r i F R Lg Inv n₀ m b)
    (hq : Lift.Quiet r i F n₀ m) : Guard r i F₂ R Lg Inv m m b :=
  ⟨h.onView, fun k h1 h2 hIS hq' ↦ h.keep k h1 h2 hIS (DrainWalk.quiet_restart r i n₀ hF hq hq'), h.now, h.next⟩

/-- **`KeepOn` and the library's states at every moment** are the guard of `Inv` true everywhere. -/
theorem Guard.of_all (hk : Lift.KeepOn r i F R n₀ a b) (hg : ∀ k, k ≤ b → Lg (r.s k).lib) :
    Guard r i F R Lg (fun _ ↦ True) n₀ a b :=
  ⟨fun _ _ ↦ Iff.rfl, fun k h1 h2 hIS hq _ ↦ hk k h1 h2 hIS hq, fun k _ h2 _ ↦ hg k h2, fun k _ h2 _ ↦ hg (k + 1) h2⟩

/-- **A guard for fewer states** `Inv'` (that read no memory): it asks the rely and the library's states only where
the thread stands at one. -/
theorem Guard.sub {Inv' : MachineState → Prop} (h : Guard r i F R Lg Inv n₀ a b) (hI : ∀ s, Inv' s → Inv s)
    (hv : ∀ st d, Inv' (view st d) ↔ Inv' st) : Guard r i F R Lg Inv' n₀ a b :=
  ⟨hv, fun k h1 h2 hIS hq ⟨t, ht, hi⟩ ↦ h.keep k h1 h2 hIS hq ⟨t, ht, hI _ hi⟩,
    fun k h1 h2 ⟨t, ht, hi⟩ ↦ h.now k h1 h2 ⟨t, ht, hI _ hi⟩,
    fun k h1 h2 ⟨t, ht, hi⟩ ↦ h.next k h1 h2 ⟨t, ht, hI _ hi⟩⟩

/-- **The guard at the program's places**: at states of `Inv` off the C library's places. -/
theorem Guard.prog (h : Guard r i F R Lg Inv n₀ a b) :
    Guard r i F R Lg (fun s ↦ Inv s ∧ ¬ lib s.pc) n₀ a b :=
  h.sub (fun _ h ↦ h.1) fun st d ↦ and_congr (h.onView st d) Iff.rfl

/-- **A guard asking more of the library's states** (`Lg₂` too, which holds from `a` to `b`: a live key). -/
theorem Guard.and {Lg₂ : G → Prop} (h : Guard r i F R Lg Inv n₀ a b) (h₂ : ∀ k, a ≤ k → k ≤ b → Lg₂ (r.s k).lib) :
    Guard r i F R (fun g ↦ Lg g ∧ Lg₂ g) Inv n₀ a b :=
  ⟨h.onView, h.keep, fun k h1 h2 hs ↦ ⟨h.now k h1 h2 hs, h₂ k h1 h2⟩,
    fun k h1 h2 hs ↦ ⟨h.next k h1 h2 hs, h₂ (k + 1) (by omega) (by omega)⟩⟩

end

omit [Host] in
/-- The thread's `pc` is the state's it stands at. -/
theorem at_pc {t : Thr MachineState} {d : DataMem} {s : MachineState} (h : Lift.At R t d s) : t.st.pc = s.pc :=
  congrArg (·.pc) h.1

omit [Host] in
/-- **The thread stands at a state of `Inv`** when it stands where a state of `Inv` does (`Inv` reads no memory). -/
theorem inv_at {Inv : MachineState → Prop} (hv : ∀ st d, Inv (view st d) ↔ Inv st) {t : Thr MachineState}
    {d : DataMem} {s : MachineState} (h : Lift.At R t d s) (hs : Inv s) : Inv t.st :=
  (hv _ d).1 (by rw [h.1]; exact (hv _ d).2 hs)

/-- **Thread `i`, not stepping from `m` up to `m + e`, stands where it stood.** -/
theorem stays (r : Run (arch lib Call Spawn)) (i : Nat) {t : Thr MachineState} {m : Nat}
    (ht : (r.s m).thr i = some t) (hr : t.mode = .run) :
    ∀ e, (∀ j, m ≤ j → j < m + e → ¬ Lift.IS r i j) → (r.s (m + e)).thr i = some t
  | 0, _ => ht
  | e + 1, h => (Lift.not_step_keeps r (h (m + e) (by omega) (by omega))).2 t
      (stays r i ht hr e fun j h1 h2 ↦ h j h1 (by omega)) hr

/-- **Thread `i`, standing at a state of `Inv` at `m`, stands at one until its next step.** -/
theorem stands_wait (r : Run (arch lib Call Spawn)) (i : Nat) {Inv : MachineState → Prop}
    (hv : ∀ st d, Inv (view st d) ↔ Inv st) {t : Thr MachineState} {s : MachineState} {m : Nat}
    (ht : (r.s m).thr i = some t) (hr : t.mode = .run)
    (hat : Lift.At R t ((r.s m).view (arch lib Call Spawn) i) s) (hs : Inv s) {k : Nat} (hmk : m ≤ k)
    (hno : ∀ j, m ≤ j → j < k → ¬ Lift.IS r i j) : StandsAt r i Inv k := by
  have h := stays r i ht hr (k - m) fun j h1 h2 ↦ hno j h1 (by omega)
  rw [show m + (k - m) = k by omega] at h
  exact ⟨t, h, inv_at hv hat hs⟩

/-- A place of the C library is a place of the start. -/
theorem place_lib {pc : Int64} (h : lib pc) : StartPlace lib pc := .inl h

/-- A directive of one of the start's functions is a place of the start. -/
theorem place_code {c : List Directive} (hc : c ∈ startCodes) {k j : Nat} (hp : Placed c k) (hj : j < c.length)
    {pc : Int64} (hpc : pc = Host.addrOf (k + j)) : StartPlace lib pc :=
  .inr (.inl ⟨c, hc, k, j, hp, hj, hpc⟩)

/-- **The stub `__tls_get_addr@PLT`, placed at `ks`, stands at its label.** -/
theorem stub_label {ks : Nat} (hstub : Placed tlsStubCode ks) :
    Kraken.label! "__tls_get_addr@PLT" = Host.addrOf (ks + 0) :=
  hstub.label (j := 0) (l := "__tls_get_addr@PLT") rfl

/-- The placed stub is a place of the start (`startCodes`). -/
theorem stub_place {ks : Nat} (hstub : Placed tlsStubCode ks) : StartPlace lib (Kraken.label! "__tls_get_addr@PLT") :=
  place_code (by simp [startCodes]) hstub (by decide) (stub_label hstub)

/-- A directive of the pool loop's head before the generation load is a place of the start. -/
theorem place_head {k j : Nat} (hp : Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code k) (hj : HeadPath j)
    {pc : Int64} (hpc : pc = Host.addrOf (k + j)) : StartPlace lib pc :=
  .inr (.inr ⟨k, j, hp, hj, hpc⟩)

/-- **A step of the start at a known place and state** (`StepP` from `StepA`). -/
theorem stepP_of {W Rd : BitVec 64 → Prop} {Ok : Int64 → Prop} {Inv : MachineState → Prop} {s : MachineState}
    {P : MachineState → Prop} (h : StepA lib Call Spawn tb F W Rd R Lg s P) (hok : Ok s.pc) (hinv : Inv s) :
    StepP lib Call Spawn tb F W Rd R Lg Ok Inv s P :=
  ⟨h, hok, hinv⟩

/-- **A walk of kept bytes whose steps stand at places `Ok₀` is a run of the start's steps from places `Ok`, at
states of `Inv`** (`FAcc`, `HAcc`, `OAcc`, `CAcc` runs): its steps read only `Rd` and write only `Wr`, which `R` keeps
(`K`), `Wr` written by the thread alone (`W`), none of `F`. A step at a place of the library leaves the state as it
is (`Eventually.offText`, from the library's text), so the run's steps are off the library's places; a state at a
place of `Ok₀` is a state of `Inv` (`hinv`: for the stages before the box's `free`, `thread_start`'s directives
before it, `TsBox`). -/
theorem eventually_stepP_ok {tp : BitVec 64} {K W Rd Wr W' : BitVec 64 → Prop} {wl : List (BitVec 64)}
    {Ok₀ Ok : Int64 → Prop} {Inv : MachineState → Prop} (hlib : TextOk lib)
    (hy : StartHyp Call Lg R tp K W) (hK : ∀ q, Rd q ∨ Wr q → K q) (hW : ∀ q, Wr q → W q) (hD : DtorsWhole Wr)
    (hwl : ∀ q, Wr q → q ∈ wl) (hF : ∀ q, F q → ¬ Wr q) (hok : ∀ pc, Ok₀ pc → Ok pc)
    (hinv : ∀ s, Ok₀ s.pc → Inv s) {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (fun s P ↦ Sym.step1Acc Rd Wr Host.exe s P ∧ Ok₀ s.pc) Q s) :
    Eventually (StepP lib Call Spawn tb F W' Rd R Lg Ok Inv) Q s :=
  Eventually.of_imp (fun _ _ hs ↦ ⟨Lift.stepA_of_acc (fun d₁ d₂ hR q hq ↦ (hy.keep d₁ d₂ hR q (hK q hq)).symm)
      (fun d₁ d₂ e₁ e₂ hR h₁ h₂ hag ↦ hy.wr Wr hW hD d₁ d₂ e₁ e₂ hR h₁ h₂ fun q hq ↦ (hag q (.inr hq)).symm)
      hwl hF hs.2 hs.1.1, hok _ hs.1.2, hinv _ hs.1.2⟩)
    (h.offText hlib fun _ _ h ↦ Kraken.Effects.AllAcc.all h.1)

/-- **A read-only access of kept bytes from places `Ok₀` is a run of the start's steps from places `Ok`**, for any
`F` (`ro_stepAt` with places: the box's reads, the handle's words, the GOT slots, the closure's data). -/
theorem ro_stepP {tp : BitVec 64} {K W Rd W' : BitVec 64 → Prop} {Ok₀ Ok : Int64 → Prop}
    {Inv : MachineState → Prop} (hlib : TextOk lib)
    (hy : StartHyp Call Lg R tp K W) (hK : ∀ q, Rd q → K q) (hok : ∀ pc, Ok₀ pc → Ok pc)
    (hinv : ∀ s, Ok₀ s.pc → Inv s) {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (fun s P ↦ Sym.step1Acc Rd (fun _ ↦ False) Host.exe s P ∧ Ok₀ s.pc) Q s) :
    Eventually (StepP lib Call Spawn tb F W' Rd R Lg Ok Inv) Q s :=
  eventually_stepP_ok (wl := []) hlib hy (fun q hq ↦ hq.elim (hK q) False.elim) (fun _ h ↦ h.elim)
    .none (fun _ h ↦ h.elim) (fun _ _ h ↦ h) hok hinv h

/-- **An access of a word the thread alone writes and `R` keeps, from places `Ok₀`, is a run of the start's steps from
places `Ok`** (`word_stepAt` with places: the thread-locals, the record's `Once` word): it reads and writes only the
`n` bytes at `a`, kept (`K`), the thread's to write (`W`), none of `F`. -/
theorem word_stepP {tp : BitVec 64} {K W W' : BitVec 64 → Prop} {a : BitVec 64} {n : Nat} {Ok₀ Ok : Int64 → Prop}
    {Inv : MachineState → Prop} (hlib : TextOk lib)
    (hy : StartHyp Call Lg R tp K W) (hK : ∀ q, InRange a n q → K q) (hW : ∀ q, InRange a n q → W q)
    (hF : ∀ q, F q → ¬ InRange a n q) (hD : ∀ q, InRange a n q → ¬ InRange (addrOf dtorsKeyLabel) 8 q)
    (hok : ∀ pc, Ok₀ pc → Ok pc) (hinv : ∀ s, Ok₀ s.pc → Inv s) {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (fun s P ↦ Sym.step1Acc (InRange a n) (InRange a n) Host.exe s P ∧ Ok₀ s.pc) Q s) :
    Eventually (StepP lib Call Spawn tb F W' (InRange a n) R Lg Ok Inv) Q s :=
  eventually_stepP_ok (wl := DrainWalk.bytesOf a n) hlib hy (fun q hq ↦ hK q (hq.elim id id)) hW
    (.apart hD) (fun _ h ↦ DrainWalk.mem_bytesOf h) hF hok hinv h

/-- A larger `W`, `Rd` and `Ok`, a smaller `F`. -/
theorem StepP.mono {F₁ W W' Rd Rd' : BitVec 64 → Prop} {Ok Ok' : Int64 → Prop} {Inv : MachineState → Prop}
    {s : MachineState} {P : MachineState → Prop} (hF : ∀ q, F₁ q → F q) (hW : ∀ q, W q → W' q)
    (hRd : ∀ q, Rd q → Rd' q) (hOk : ∀ pc, Ok pc → Ok' pc) (h : StepP lib Call Spawn tb F W Rd R Lg Ok Inv s P) :
    StepP lib Call Spawn tb F₁ W' Rd' R Lg Ok' Inv s P :=
  ⟨⟨(DrainWalk.stepA_anti hF h.1).1, Lift.AtomAt.mono hW hRd h.1.2⟩, hOk _ h.2.1, h.2.2⟩

/-- A step within `R` from the library's states of `Lg` is one from those of `Lg` where also nothing more holds. -/
theorem stepAt_true {F : BitVec 64 → Prop} {s : MachineState} {mid : MachineState → Prop}
    (h : Lift.StepAt lib Call Spawn tb F R Lg s mid) : Lift.StepAt lib Call Spawn tb F R (fun g ↦ Lg g ∧ True) s mid :=
  h.imp id fun ⟨hl, hs', h⟩ ↦ ⟨hl, hs', fun g d hg hd ↦
    let ⟨a, b, c, e, f, k, l⟩ := h g d hg.1 hd
    ⟨a, b, c, e, f, fun g' d₁ d₂ d₃ hg' ↦ k g' d₁ d₂ d₃ hg'.1, l⟩⟩

/-- **A step within `R` under the guard, up to a moment** (`Lift.step_upto2` with one rely): as `Lift.step_upto`, the
rely and the library's states asked for only while thread `i` stands at the step, a state of `Inv`, and just after
its step (`Guard`). -/
theorem step_upto_g (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) (r : Run (arch lib Call Spawn)) (i : Nat)
    {W Rd : BitVec 64 → Prop} {Inv : MachineState → Prop} (htr : ∀ a b c, R a b → R b c → R a c) (n₀ n : Nat)
    {s : MachineState} {mid : MachineState → Prop} (hs : StepA lib Call Spawn tb F W Rd R Lg s mid) (hinv : Inv s) :
    ∀ e m t, n₀ ≤ m → Lift.Fresh r i n m → Lift.Quiet r i F n₀ m → (r.s m).thr i = some t → t.tb = tb →
      t.mode = .run → Lift.At R t ((r.s m).view (arch lib Call Spawn) i) s → Guard r i F R Lg Inv n₀ m (m + e) →
      Lift.NoReadOn r i F W n₀ m (m + e) →
      ((r.s (m + e)).thr i = some t ∧ Lift.At R t ((r.s (m + e)).view (arch lib Call Spawn) i) s ∧
          Lift.Quiet r i F n₀ (m + e) ∧ Lift.AtomOn r i n m (m + e) ∧ Lift.ReadOn r i Rd m (m + e) ∧
          ∀ j, m ≤ j → j < m + e → ¬ Lift.IS r i j) ∨
        ∃ m', m ≤ m' ∧ m' < m + e ∧ Lift.IS r i m' ∧ (∀ j, m ≤ j → j < m' → ¬ Lift.IS r i j) ∧
          Lift.Quiet r i F n₀ (m' + 1) ∧ Lift.AtomOn r i n m (m' + 1) ∧ Lift.ReadOn r i Rd m (m' + 1) ∧
          (r.s m').thr i = some t ∧ Lift.At R t ((r.s m').view (arch lib Call Spawn) i) s ∧ ∃ l m₁,
          (r.s (m' + 1)).thr i = some { t with st := l } ∧
          (¬ lib s.pc → (r.s (m' + 1)).view (arch lib Call Spawn) i = l.data.dmem) ∧
          mid ⟨m₁, l.pc⟩ ∧ R m₁.dmem ((r.s (m' + 1)).view (arch lib Call Spawn) i) ∧
          { l.data with dmem := (r.s (m' + 1)).view (arch lib Call Spawn) i } =
            { m₁ with dmem := (r.s (m' + 1)).view (arch lib Call Spawn) i } := by
  intro e m t hn hfr hq ht htb hr hat hG hnr
  have hst : ∀ k, m ≤ k → (∀ j, m ≤ j → j < k → ¬ Lift.IS r i j) → StandsAt r i Inv k :=
    fun k hmk hno ↦ stands_wait r i hG.onView ht hr hat hinv hmk hno
  refine Lift.step_upto2 hsys hsp r i htr n₀ n (fun _ _ h ↦ h) hs.1 hs.2 e m t ?_ ?_ hn hfr hq ht htb hr hat ?_ hnr
  · intro k h1 h2 hno
    by_cases hall : ∀ j, m ≤ j → j < k → ¬ Lift.IS r i j
    · exact hG.now k h1 h2 (hst k h1 hall)
    · -- the thread's first step since `m` is at `k - 1`: the moment after it
      have hk1 : m < k := Nat.lt_of_not_le fun hc ↦ hall fun j h1' h2' ↦ absurd h2' (by omega)
      have h := hG.next (k - 1) (by omega) (by omega) (hst (k - 1) (by omega) fun j h1' h2' ↦ hno j h1' (by omega))
      rwa [show k - 1 + 1 = k by omega] at h
  · exact fun k h1 h2 hno ↦ hG.now k h1 (by omega) (hst k h1 hno)
  · exact fun k h1 h2 hno hIS hq' ↦ hG.keep k h1 h2 hIS hq' (hst k h1 hno)

/-- **A run of steps within `R` from places `Ok`, at states of `Inv`, under the guard** (`run_upto`, each step's place
kept): thread `i`, standing where the run starts at the fresh moment `m`, stands at some `k` up to `M` at an end of the
run (`Q`) at a fresh moment, or at `M` at a step of the run from a place of `Ok`, at a state of `Inv`. It stood at a
state of `Inv` at every moment from `m` up to `k`. -/
theorem run_upto_pc (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) (r : Run (arch lib Call Spawn)) (i : Nat)
    {W Rd : BitVec 64 → Prop} {Ok : Int64 → Prop} {Inv : MachineState → Prop}
    (htr : ∀ a b c, R a b → R b c → R a c) (n₀ n : Nat) {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (StepP lib Call Spawn tb F W Rd R Lg Ok Inv) Q s) :
    ∀ M m t, n₀ ≤ m → m ≤ M → Lift.Fresh r i n m → Lift.Quiet r i F n₀ m → (r.s m).thr i = some t → t.tb = tb →
      t.mode = .run → Lift.At R t ((r.s m).view (arch lib Call Spawn) i) s → Guard r i F R Lg Inv n₀ m M →
      Lift.NoReadOn r i F W n₀ m M →
      ∃ k, m ≤ k ∧ k ≤ M ∧ Lift.Quiet r i F n₀ k ∧ Lift.AtomOn r i n m k ∧ Lift.ReadOn r i Rd m k ∧
        (∀ j, m ≤ j → j < k → StandsAt r i Inv j) ∧ ∃ t' s',
        (r.s k).thr i = some t' ∧ t'.tb = tb ∧ t'.mode = .run ∧
        Lift.At R t' ((r.s k).view (arch lib Call Spawn) i) s' ∧
        ((Q s' ∧ Lift.Fresh r i n k) ∨
          (k = M ∧ Ok s'.pc ∧ Inv s' ∧ ∃ mid, StepA lib Call Spawn tb F W Rd R Lg s' mid)) := by
  induction h with
  | done s hQ =>
    exact fun _ m t _ hmM hfr hq ht htb hr hat _ _ ↦
      ⟨m, Nat.le_refl _, hmM, hq, Lift.AtomOn.nil, Lift.ReadOn.nil, fun _ h1 h2 ↦ absurd h2 (by omega), t, s, ht,
        htb, hr, hat, .inl ⟨hQ, hfr⟩⟩
  | step s mid hs _ ih =>
    intro M m t hn hmM hfr hq ht htb hr hat hG hnr
    have hG' : Guard r i F R Lg Inv n₀ m (m + (M - m)) := by rw [show m + (M - m) = M by omega]; exact hG
    have hnr' : Lift.NoReadOn r i F W n₀ m (m + (M - m)) := by rw [show m + (M - m) = M by omega]; exact hnr
    rcases step_upto_g hsys hsp r i htr n₀ n hs.1 hs.2.2 (M - m) m t hn hfr hq ht htb hr hat hG' hnr' with
      ⟨hte, hate, hqe, hae, hre, hno⟩ |
        ⟨m', h1, h2, hIS, hno, hqm, ham, hrm, -, -, l, m₁, hl, -, hm₁, hag₁, heq₁⟩
    · rw [show m + (M - m) = M by omega] at hte hate hqe hae hre hno
      exact ⟨M, hmM, Nat.le_refl _, hqe, hae, hre,
        fun j h1 h2 ↦ stands_wait r i hG.onView ht hr hat hs.2.2 h1 fun j' h1' h2' ↦ hno j' h1' (by omega),
        t, s, hte, htb, hr, hate, .inr ⟨rfl, hs.2.1, hs.2.2, mid, hs.1⟩⟩
    · obtain ⟨k, hk1, hk2, hqk, hak, hrk, hsk, rest⟩ := ih _ hm₁ M (m' + 1) _ (by omega) (by omega)
        (Lift.Fresh.step (by have := hfr.1; omega) hIS) hqm hl htb hr (Lift.at_end hag₁ heq₁)
        (hG.mono (by omega) (Nat.le_refl _)) (hnr.mono (by omega) (Nat.le_refl _))
      refine ⟨k, by omega, hk2, hqk, ham.trans hak, hrm.trans hrk, fun j hj1 hj2 ↦ ?_, rest⟩
      rcases Nat.lt_or_ge j (m' + 1) with hj | hj
      · exact stands_wait r i hG.onView ht hr hat hs.2.2 hj1 fun j' h1' h2' ↦ hno j' h1' (by omega)
      · exact hsk j hj hj2

variable (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
  (r : Run (arch lib Call Spawn)) (i n : Nat)

/-- **The start runs at `M` from a place of `Ok`**: `RunsAt`, reading only `Rd` from `n`, at a place of `Ok`. -/
def RunsOk (F Rd : BitVec 64 → Prop) (Ok : Int64 → Prop) (M : Nat) : Prop :=
  DrainWalk.RunsAt r i n (F := F) M ∧ Lift.ReadOn r i Rd n M ∧ ∃ t', (r.s M).thr i = some t' ∧ Ok t'.st.pc

include hsys hsp in
/-- **Standing at a step at `M`, a state of `Inv` from a place of `Ok`, the start runs at `M`** (the library's state
at `M` from the guard). -/
theorem runsOk_of {Inv : MachineState → Prop} {a M : Nat} (hG : Guard r i F R Lg Inv n a M) (haM : a ≤ M)
    {W Rd' Rd : BitVec 64 → Prop} {Ok : Int64 → Prop} {s : MachineState} {mid : MachineState → Prop}
    {t : Thr MachineState} (hq : Lift.Quiet r i F n M) (ha : Lift.AtomOn r i n n M) (hrd : Lift.ReadOn r i Rd n M)
    (ht : (r.s M).thr i = some t) (htb : t.tb = tb) (hr : t.mode = .run)
    (hat : Lift.At R t ((r.s M).view (arch lib Call Spawn) i) s) (hok : Ok s.pc) (hinv : Inv s)
    (hs : StepA lib Call Spawn tb F W Rd' R Lg s mid) : RunsOk r i n F Rd Ok M :=
  ⟨⟨hq, ha, t, ht, hr, fun hb ↦ (Lift.can_step hsys hsp ht htb hr hat
      (hG.now M haM (Nat.le_refl _) ⟨t, ht, inv_at hG.onView hat hinv⟩) hs.1).1 (.inl hb)⟩,
    hrd, t, ht, by rw [at_pc hat]; exact hok⟩

include hsys hsp in
/-- **A run of the start within `R`, up to `M`, under the guard** (`pos_upto` with the reads and the places): it runs
at `M` from a place of `Ok`, or reached the run's end at a fresh moment up to `M`. The others do not read `W`
meanwhile (`hnr`). -/
theorem spos_upto (htr : ∀ a b c, R a b → R b c → R a c) {M : Nat} {Inv : MachineState → Prop}
    (hG : Guard r i F R Lg Inv n n M) {W Rd : BitVec 64 → Prop} {Ok : Int64 → Prop} {Q : MachineState → Prop}
    {s : MachineState} {m : Nat} (h : Eventually (StepP lib Call Spawn tb F W Rd R Lg Ok Inv) Q s)
    (hp : SPos r i n tb F Rd R s m) (hmM : m ≤ M) (hnr : Lift.NoReadOn r i F W n m M) :
    RunsOk r i n F Rd Ok M ∨ ∃ m' s', m ≤ m' ∧ m' ≤ M ∧ Q s' ∧ SPos r i n tb F Rd R s' m' := by
  obtain ⟨⟨⟨hn, hq, t, ht, htb, hr, hat⟩, hfr, ha⟩, hrd⟩ := hp
  obtain ⟨k, hk, hkM, hqk, hak, hrk, -, t', s', ht', htb', hr', hat', ⟨hQ, hfk⟩ | ⟨rfl, hok, hinv, mid, hs⟩⟩ :=
    run_upto_pc hsys hsp r i htr n n h M m t hn hmM hfr hq ht htb hr hat (hG.mono hn (Nat.le_refl _)) hnr
  · exact .inr ⟨k, s', hk, hkM, hQ, ⟨⟨by omega, hqk, t', ht', htb', hr', hat'⟩, hfk, ha.trans hak⟩, hrd.trans hrk⟩
  · exact .inl (runsOk_of hsys hsp r i n hG (by omega) hqk (ha.trans hak) (hrd.trans hrk) ht' htb' hr' hat' hok
      hinv hs)

include hsys hsp in
/-- **A library call that changes the library's state, taken alone, its library fact asked only where it starts**
(`Lift.step_upto3`, as the box's `free`): the call is a step within `R` that keeps `F₂`, larger than `F` (for the
start: the kept bytes `K` that the call does not write), from library states of `Lg` where also `Lw` holds (a call's
contract may ask of the library's state what its end no longer holds, as `pthread_key_delete` a live key: `hw`, while
the thread waits at the call), reading atomically from the guard's `Lg`; `R` ignores the library's bytes of `Lg`'s
states (`hRo`). Thread `i`, standing at it at the fresh moment `m`, runs at `M` from a place of `Ok`, or took it at
some `m' < M`: it stands at an end of the call (`mid`) at `m' + 1`, and every byte of `K` and `F₂` is on its view as
it was at `m`: the others kept `K` up to `m'` (`R` keeps it), the call kept `F₂` outside the library's bytes
(`Quiet`), and the library owns no byte of `K` (`hno`; `StartHyp.not_own` for `StartKeptB`). So too a byte of `F₂`
that `R` keeps mapped and no library state owns stays mapped on the view. The thread stood at the call, a state of
`Inv`, from `m` to `m'`, not stepping before `m'`. The call is thread `i`'s step at `m'`, and a guarantee `Q` that the
call's contract gives from every library state it may start from holds of the run's library states before and after it
and of the thread's state after it (`Lift.step_lib_post`), which is, on the view, the call's end `s'`. -/
theorem call_upto_w (htr : ∀ a b c, R a b → R b c → R a c) {M : Nat} {Inv : MachineState → Prop}
    {F₂ K W Rd : BitVec 64 → Prop} (hF : ∀ q, F q → F₂ q)
    (hK : ∀ d d', R d d' → ∀ q, K q → d'.get? q = d.get? q) (hno : ∀ g, Lg g → ∀ q, K q → ¬ Call.own g q)
    {Ok : Int64 → Prop} {s : MachineState} {mid : MachineState → Prop} {Lw : G → Prop}
    (hS : Lift.StepAt lib Call Spawn tb F₂ R (fun g ↦ Lg g ∧ Lw g) s mid)
    (hA : Lift.AtomAt lib Call tb W Rd R Lg s) (hok : Ok s.pc) (hinv : Inv s)
    (hRo : lib s.pc → ∀ g', Lg g' → ∀ d₁ d₂ d₃, R d₁ d₂ → (∀ q, ¬ Call.own g' q → d₃.get? q = d₂.get? q) →
      R d₁ d₃)
    {m : Nat} (hp : SPos r i n tb F Rd R s m) (hmM : m ≤ M)
    (hG : Guard r i F R Lg Inv n m M) (hnr : Lift.NoReadOn r i F W n m M)
    (hw : ∀ k, m ≤ k → k ≤ M → (∀ j, m ≤ j → j < k → ¬ Lift.IS r i j) → Lw (r.s k).lib) :
    RunsOk r i n F Rd Ok M ∨ ∃ m' s', m ≤ m' ∧ m' < M ∧ mid s' ∧ SPos r i n tb F Rd R s' (m' + 1) ∧
      Lift.Quiet r i F₂ m (m' + 1) ∧
      (∀ q, K q → F₂ q → ((r.s (m' + 1)).view (arch lib Call Spawn) i).get? q =
        ((r.s m).view (arch lib Call Spawn) i).get? q) ∧
      (∀ q, (∀ d d', R d d' → (d.get? q).isSome → (d'.get? q).isSome) → (∀ g, Lg g → ¬ Call.own g q) → F₂ q →
        (((r.s m).view (arch lib Call Spawn) i).get? q).isSome →
        (((r.s (m' + 1)).view (arch lib Call Spawn) i).get? q).isSome) ∧
      (∀ j, m ≤ j → j ≤ m' → StandsAt r i Inv j) ∧ (∀ j, m ≤ j → j < m' → ¬ Lift.IS r i j) ∧ Lift.IS r i m' ∧
      (lib s.pc → ∀ Q : G → G → MachineState → Prop,
        (∀ g d, Lg g → Lw g → R s.data.dmem d → Call.call tb g (view s d) (Q g)) →
        ∃ l, Q (r.s m').lib (r.s (m' + 1)).lib l ∧
          view l ((r.s (m' + 1)).view (arch lib Call Spawn) i) =
            view s' ((r.s (m' + 1)).view (arch lib Call Spawn) i) ∧
          ∀ q, ¬ Call.own (r.s (m' + 1)).lib q →
            ((r.s (m' + 1)).view (arch lib Call Spawn) i).get? q = l.data.dmem.get? q) := by
  obtain ⟨⟨⟨hn, hq, t, ht, htb, hr, hat⟩, hfr, ha⟩, hrd⟩ := hp
  have hG2 : Guard r i F₂ R Lg Inv m m (m + (M - m)) := by
    rw [show m + (M - m) = M by omega]
    exact hG.restart hF hq
  have hnr2 : Lift.NoReadOn r i F₂ W m m (m + (M - m)) := by
    rw [show m + (M - m) = M by omega]
    exact DrainWalk.noReadOn_restart r i n hF hnr hq
  -- until its step the thread stands at the call, a state of `Inv`
  have hsw : ∀ k, m ≤ k → (∀ j, m ≤ j → j < k → ¬ Lift.IS r i j) → StandsAt r i Inv k :=
    fun k h1 h2 ↦ stands_wait r i hG.onView ht hr hat hinv h1 h2
  rcases Lift.step_upto3 hsys hsp r i htr m n (R₀ := R) (R' := R) (Lg₂ := Lg) (fun _ _ h ↦ h) (fun _ _ h ↦ h)
      hS hA (fun hl g' hg₂ ↦ hRo hl g' hg₂) (M - m) m t
      (fun k h1 h2 hno ↦ ⟨hG.now k h1 (by omega) (hsw k h1 hno), hw k h1 (by omega) hno⟩)
      (fun k h1 h2 hno ↦ by
        have h := hG.next (k - 1) (by omega) (by omega) (hsw (k - 1) (by omega) fun j h1' h2' ↦ hno j h1' (by omega))
        rwa [show k - 1 + 1 = k by omega] at h)
      (fun k h1 h2 hno ↦ hG.now k h1 (by omega) (hsw k h1 hno))
      (Nat.le_refl _) hfr DrainWalk.quiet_nil ht htb hr hat
      (fun k h1 h2 hno hIS hq' ↦ hG2.keep k h1 h2 hIS hq' (hsw k h1 hno)) hnr2 with
    ⟨hte, hate, hqM, haM, hrM, hnoM⟩ |
      ⟨m', hm', hm'M, hIS, hno', hq1, ha1, hr1, htm, hatm, l, m₁, hl, -, hm₁, hag₁, heq₁⟩
  · rw [show m + (M - m) = M by omega] at hte hate hqM haM hrM hnoM
    have hstM := hsw M hmM hnoM
    exact .inl ⟨⟨DrainWalk.quiet_restart r i n hF hq hqM, ha.trans haM, t, hte, hr, fun hb ↦
        (Lift.can_step hsys hsp hte htb hr hate ⟨hG.now M hmM (Nat.le_refl _) hstM, hw M hmM (Nat.le_refl _) hnoM⟩
          (DrainWalk.stepA_anti hF ⟨hS, fun g d hg hd ↦ hA g d hg.1 hd⟩).1).1 (.inl hb)⟩,
      hrd.trans hrM, t, hte, by rw [at_pc hate]; exact hok⟩
  have hst : ∀ j, m ≤ j → j ≤ m' → StandsAt r i Inv j := fun j h1 h2 ↦
    hsw j h1 fun j' h1' h2' ↦ hno' j' h1' (by omega)
  -- the library's state just after the call
  have hgm : Lg (r.s (m' + 1)).lib := hG.next m' hm' (by omega) (hst m' hm' (Nat.le_refl _))
  -- the call kept `F₂` outside the library's bytes
  have h1 : ∀ q, F₂ q → ¬ Call.own (r.s (m' + 1)).lib q → ((r.s (m' + 1)).view (arch lib Call Spawn) i).get? q =
      ((r.s m').view (arch lib Call Spawn) i).get? q := fun q hqF ho ↦
    (hq1 m' hm' (by omega) hIS).1 q ⟨hqF, ho⟩
  -- the others kept `R` from `m` up to `m'`
  have hc : m < m' → R ((r.s m).view (arch lib Call Spawn) i) ((r.s m').view (arch lib Call Spawn) i) := fun hlt ↦ by
    have hk : Lift.KeepOn r i F₂ R m m m' := fun k h1 h2 hIS' hq' ↦
      hG2.keep k h1 (by omega) hIS' hq' (hst k h1 (by omega))
    have hc := Lift.keep_chain htr hk (Lift.Quiet.mono (c := m') hq1 (by omega)) (Nat.le_refl m)
      (m' - m - 1) (by omega) fun j h1 h2 ↦ hno' j h1 (by omega)
    rwa [show m + (m' - m - 1) + 1 = m' by omega] at hc
  -- the call's guarantee on the run's library states
  have hlp : lib s.pc → ∀ Q : G → G → MachineState → Prop,
      (∀ g d, Lg g → Lw g → R s.data.dmem d → Call.call tb g (view s d) (Q g)) →
      ∃ l', Q (r.s m').lib (r.s (m' + 1)).lib l' ∧
        view l' ((r.s (m' + 1)).view (arch lib Call Spawn) i) =
          view ⟨m₁, l.pc⟩ ((r.s (m' + 1)).view (arch lib Call Spawn) i) ∧
        ∀ q, ¬ Call.own (r.s (m' + 1)).lib q →
          ((r.s (m' + 1)).view (arch lib Call Spawn) i).get? q = l'.data.dmem.get? q := by
    intro hls Q hQ
    have hgm : Lg (r.s m').lib := hG.now m' hm' (by omega) (hst m' hm' (Nat.le_refl _))
    have hwm : Lw (r.s m').lib := hw m' hm' (by omega) hno'
    obtain ⟨-, hns, hS'⟩ := hS.resolve_left fun h ↦ h.1 hls
    have hv : view t.st ((r.s m').view (arch lib Call Spawn) i) = view s ((r.s m').view (arch lib Call Spawn) i) :=
      hatm.1
    have hpcs : t.st.pc = s.pc := at_pc hatm
    obtain ⟨l', hl'', hQ', hV⟩ := Lift.step_lib_post (Q := Q (r.s m').lib) hIS.2 htm hr (hpcs ▸ hls) (hpcs ▸ hns)
      (by rw [htb, hv]; exact (hS' _ _ ⟨hgm, hwm⟩ hatm.2).1) (by rw [htb, hv]; exact hQ _ _ hgm hwm hatm.2)
    obtain rfl : l = l' := congrArg Thr.st (Option.some.inj (hl.symm.trans hl''))
    exact ⟨l, hQ', congrArg (fun d : MachineData ↦ (⟨d, l.pc⟩ : MachineState)) heq₁, hV⟩
  refine .inr ⟨m', ⟨m₁, l.pc⟩, hm', by omega, hm₁,
    ⟨⟨⟨by omega, DrainWalk.quiet_restart r i n hF hq hq1, _, hl, htb, hr, Lift.at_end hag₁ heq₁⟩,
      Lift.Fresh.step (by omega) hIS, ha.trans ha1⟩, hrd.trans hr1⟩, hq1, fun q hqK hqF ↦ ?_,
    fun q hmR hnoq hqF hm ↦ ?_, hst, hno', hIS, hlp⟩
  · rw [h1 q hqF (hno _ hgm q hqK)]
    rcases Nat.eq_or_lt_of_le hm' with rfl | hlt
    · rfl
    · exact hK _ _ (hc hlt) q hqK
  · rw [h1 q hqF (hnoq _ hgm)]
    rcases Nat.eq_or_lt_of_le hm' with rfl | hlt
    · exact hm
    · exact hmR _ _ (hc hlt) hm

include hsys hsp in
/-- **A library call that changes the library's state, taken alone** (as `drain_safe` takes its `lock xadd`;
`call_upto_w` with no fact asked of the library's state but `Lg`, which the guard gives from `m` on: a call may ask more
of it than `StartSafe`'s `Lg`, as a live key that the call keeps, by `Guard.and`). -/
theorem call_upto (htr : ∀ a b c, R a b → R b c → R a c) {M : Nat} {Inv : MachineState → Prop}
    {F₂ K W Rd : BitVec 64 → Prop} (hF : ∀ q, F q → F₂ q)
    (hK : ∀ d d', R d d' → ∀ q, K q → d'.get? q = d.get? q) (hno : ∀ g, Lg g → ∀ q, K q → ¬ Call.own g q)
    {Ok : Int64 → Prop} {s : MachineState} {mid : MachineState → Prop}
    (hs : StepP lib Call Spawn tb F₂ W Rd R Lg Ok Inv s mid)
    (hRo : lib s.pc → ∀ g', Lg g' → ∀ d₁ d₂ d₃, R d₁ d₂ → (∀ q, ¬ Call.own g' q → d₃.get? q = d₂.get? q) →
      R d₁ d₃)
    {m : Nat} (hp : SPos r i n tb F Rd R s m) (hmM : m ≤ M)
    (hG : Guard r i F R Lg Inv n m M) (hnr : Lift.NoReadOn r i F W n m M) :
    RunsOk r i n F Rd Ok M ∨ ∃ m' s', m ≤ m' ∧ m' < M ∧ mid s' ∧ SPos r i n tb F Rd R s' (m' + 1) ∧
      Lift.Quiet r i F₂ m (m' + 1) ∧
      (∀ q, K q → F₂ q → ((r.s (m' + 1)).view (arch lib Call Spawn) i).get? q =
        ((r.s m).view (arch lib Call Spawn) i).get? q) ∧
      (∀ q, (∀ d d', R d d' → (d.get? q).isSome → (d'.get? q).isSome) → (∀ g, Lg g → ¬ Call.own g q) → F₂ q →
        (((r.s m).view (arch lib Call Spawn) i).get? q).isSome →
        (((r.s (m' + 1)).view (arch lib Call Spawn) i).get? q).isSome) ∧
      ∀ j, m ≤ j → j ≤ m' → StandsAt r i Inv j :=
  (call_upto_w hsys hsp r i n htr hF hK hno (Lw := fun _ ↦ True) (stepAt_true hs.1.1) hs.1.2 hs.2.1 hs.2.2 hRo hp
    hmM hG hnr fun _ _ _ _ ↦ trivial).imp_right
    fun ⟨m', s', h1, h2, h3, h4, h5, h6, h7, h8, _, _⟩ ↦ ⟨m', s', h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **Bytes that `R` keeps and thread `i`'s steps keep stay on its view** over a span: from `m` up to `b`, thread `i`
stands at states of `Inv` (`hst`), the others keep `R` there (the guard), and its steps keep `F₂` (`Quiet`); a byte of
`K` (which `R` keeps) and of `F₂`, never the library's (`hno`, the library's states after its steps from the guard),
is on the view at `m + e` as at `m`. -/
theorem kept_span {F₂ K : BitVec 64 → Prop} {Inv : MachineState → Prop}
    (hK : ∀ d d', R d d' → ∀ q, K q → d'.get? q = d.get? q) (hno : ∀ g, Lg g → ∀ q, K q → ¬ Call.own g q)
    {m b : Nat} (hG : Guard r i F₂ R Lg Inv m m b) (hq : Lift.Quiet r i F₂ m b)
    (hst : ∀ j, m ≤ j → j < b → StandsAt r i Inv j) :
    ∀ e, m + e ≤ b → ∀ q, K q → F₂ q →
      ((r.s (m + e)).view (arch lib Call Spawn) i).get? q = ((r.s m).view (arch lib Call Spawn) i).get? q
  | 0, _, _, _, _ => rfl
  | e + 1, hb, q, hqK, hqF => by
    rw [← kept_span hK hno hG hq hst e (by omega) q hqK hqF, show m + (e + 1) = m + e + 1 by omega]
    have hs := hst (m + e) (by omega) (by omega)
    by_cases hIS : Lift.IS r i (m + e)
    · exact (hq (m + e) (by omega) (by omega) hIS).1 q
        ⟨hqF, hno _ (hG.next (m + e) (by omega) (by omega) hs) q hqK⟩
    · exact hK _ _ (hG.keep (m + e) (by omega) (by omega) hIS (hq.mono (by omega)) hs) q hqK

include hsys hsp in
/-- **A run of the start up to `M`, keeping more** (`spos_upto` whose steps keep `F₂ ⊇ F`): it runs at `M` from a
place of `Ok`, or it reached the run's end at a fresh moment `m'` up to `M`, its steps from `m` keeping `F₂`, where
every byte of `K` (which `R` keeps, never the library's) and of `F₂` is on the view as at `m`, and thread `i` stood at
states of `Inv` from `m` up to `m'`. -/
theorem spos_keep (htr : ∀ a b c, R a b → R b c → R a c) {M : Nat} {Inv : MachineState → Prop}
    (hG : Guard r i F R Lg Inv n n M) {F₂ K W Rd : BitVec 64 → Prop} (hF : ∀ q, F q → F₂ q)
    (hK : ∀ d d', R d d' → ∀ q, K q → d'.get? q = d.get? q) (hno : ∀ g, Lg g → ∀ q, K q → ¬ Call.own g q)
    {Ok : Int64 → Prop} {Q : MachineState → Prop} {s : MachineState} {m : Nat}
    (h : Eventually (StepP lib Call Spawn tb F₂ W Rd R Lg Ok Inv) Q s) (hp : SPos r i n tb F Rd R s m) (hmM : m ≤ M)
    (hnr : Lift.NoReadOn r i F W n m M) :
    RunsOk r i n F Rd Ok M ∨ ∃ m' s', m ≤ m' ∧ m' ≤ M ∧ Q s' ∧ SPos r i n tb F Rd R s' m' ∧
      Lift.Quiet r i F₂ m m' ∧ (∀ q, K q → F₂ q → ((r.s m').view (arch lib Call Spawn) i).get? q =
        ((r.s m).view (arch lib Call Spawn) i).get? q) ∧ ∀ j, m ≤ j → j < m' → StandsAt r i Inv j := by
  obtain ⟨⟨⟨hn, hq, t, ht, htb, hr, hat⟩, hfr, ha⟩, hrd⟩ := hp
  have hG2 : Guard r i F₂ R Lg Inv m m M := (hG.mono hn (Nat.le_refl _)).restart hF hq
  have hnr2 : Lift.NoReadOn r i F₂ W m m M := DrainWalk.noReadOn_restart r i n hF hnr hq
  obtain ⟨k, hk, hkM, hqk, hak, hrk, hsk, t', s', ht', htb', hr', hat', ⟨hQ, hfk⟩ | ⟨rfl, hok, hinv, mid, hs⟩⟩ :=
    run_upto_pc hsys hsp r i htr m n h M m t (Nat.le_refl _) hmM hfr DrainWalk.quiet_nil ht htb hr hat hG2 hnr2
  · refine .inr ⟨k, s', hk, hkM, hQ, ⟨⟨⟨by omega, DrainWalk.quiet_restart r i n hF hq hqk, t', ht', htb', hr', hat'⟩,
      hfk, ha.trans hak⟩, hrd.trans hrk⟩, hqk, fun q hqK hqF ↦ ?_, hsk⟩
    have hs := kept_span r i hK hno (hG2.mono (Nat.le_refl _) hkM) hqk hsk (k - m) (by omega) q hqK hqF
    rwa [show m + (k - m) = k by omega] at hs
  · exact .inl (runsOk_of hsys hsp r i n hG (by omega) (DrainWalk.quiet_restart r i n hF hq hqk) (ha.trans hak)
      (hrd.trans hrk) ht' htb' hr' hat' hok hinv (DrainWalk.stepA_anti hF hs))

include hsys hsp in
/-- **A frame walk up to `M`, the kept bytes outside the frame carried** (`spos_keep` of `eventually_stepP_ok`): a
walk whose steps read and write only the `len` bytes at `b`, in the thread's stack (none of `F`), each at a place of
`Ok₀` (`FAcc`, `HAcc`, `OAcc`'s frame, `TAccB`), a state of `Inv` (`hinv`), from a position of the start reading
within `StartRd`. At the walk's end every byte the others keep (`Kp`, `KeptIn`) outside the frame is on the view as at
its start, the walk's steps kept every byte outside the frame (`Quiet`: the count's word among them, for
`count_keep`), and thread `i` stood at states of `Inv`. -/
theorem frame_keep {L : PoolLayout} {box tp dp p wp np : BitVec 64} {nl num : Nat}
    (hlib : TextOk lib) {Kp : BitVec 64 → Prop}
    (hy : StartHyp Call Lg R tp Kp (StartWr L i box tp wp num))
    {M : Nat} {Inv : MachineState → Prop} (hG : Guard r i F R Lg Inv n n M) {b : BitVec 64} {len : Nat}
    (hst : ∀ q, InRange b len q → StkOf L i q) (hF : ∀ q, F q → ¬ InRange b len q)
    (hD : ∀ q, InRange b len q → ¬ InRange (addrOf dtorsKeyLabel) 8 q) {Ok₀ Ok : Int64 → Prop}
    (hok : ∀ pc, Ok₀ pc → Ok pc) (hinv : ∀ s, Ok₀ s.pc → Inv s)
    {Q : MachineState → Prop} {s : MachineState} {m : Nat}
    (h : Eventually (fun s P ↦ Sym.step1Acc (InRange b len) (InRange b len) Host.exe s P ∧ Ok₀ s.pc) Q s)
    (hp : SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s m) (hmM : m ≤ M)
    (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) Ok M ∨
      ∃ m' s', m ≤ m' ∧ m' ≤ M ∧ Q s' ∧ SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s' m' ∧
        Lift.Quiet r i (fun q ↦ F q ∨ ¬ InRange b len q) m m' ∧
        (∀ q, Kp q → ¬ InRange b len q →
          ((r.s m').view (arch lib Call Spawn) i).get? q = ((r.s m).view (arch lib Call Spawn) i).get? q) ∧
        ∀ j, m ≤ j → j < m' → StandsAt r i Inv j := by
  have hr := spos_keep hsys hsp r i n hy.trans hG
    (F₂ := fun q ↦ F q ∨ ¬ InRange b len q) (fun _ h ↦ .inl h)
    hy.keep (fun g hg q hq ↦ hy.not_own hg hq)
    (Lift.eventually_rel (fun _ _ h ↦ h.mono (fun _ h ↦ h) (fun _ h ↦ h) (fun q h ↦ stk_rd (hst q h))
        (fun _ h ↦ h))
      (eventually_stepP_ok (W' := fun _ ↦ False) (wl := (List.range (2 ^ 64)).map (BitVec.ofNat 64)) hlib hy
        (fun q hq ↦ hKi.stk q (hst q (hq.elim id id))) (fun q hq ↦ .inl (hst q hq)) (.apart hD)
        (fun q _ ↦ List.mem_map.2 ⟨q.toNat, List.mem_range.2 q.isLt, by simp⟩)
        (fun q hq ↦ hq.elim (hF q) id) hok hinv h))
    hp hmM Lift.noReadOn_none
  exact hr.imp_right fun ⟨m', s', h1, h2, h3, h4, h5, h6, h7⟩ ↦
    ⟨m', s', h1, h2, h3, h4, h5, fun q hq hb ↦ h6 q hq (.inr hb), h7⟩

/-- **The handle's count along the start** (`CountOn`): from `a` to `a + e`, the count on thread `i`'s view is its own
`v` references plus the others' `o`, as long as thread `i`'s steps keep the count's 8 bytes (`F₂`, none of them the
library's): the others' moves change it by their change of `o` (`CountOn`), thread `i`'s own steps leave both. The
count's own steps (`lock incq`/`lock decq`) are taken apart, by `rmw_mem`. -/
theorem count_keep {tp : BitVec 64} {o : Nat → Nat} {M : Nat} (hc : CountOn r i F tp o n M)
    {F₂ : BitVec 64 → Prop} (hF₂ : ∀ q, InRange tp 8 q → F₂ q)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q) {a : Nat} (hna : n ≤ a) (v : Nat)
    (h : WordAt ((r.s a).view (arch lib Call Spawn) i) tp 8 (v + o a)) :
    ∀ e, a + e ≤ M → Lift.Quiet r i F n (a + e) → Lift.Quiet r i F₂ a (a + e) →
      WordAt ((r.s (a + e)).view (arch lib Call Spawn) i) tp 8 (v + o (a + e)) := by
  intro e
  induction e with
  | zero => exact fun _ _ _ ↦ h
  | succ e ih =>
    intro hM hq hq₂
    have ih' := ih (by omega) (hq.mono (by omega)) (hq₂.mono (by omega))
    have hk := hc (a + e) (by omega) (by omega) (hq.mono (by omega))
    by_cases hIS : Lift.IS r i (a + e)
    · rw [show a + (e + 1) = a + e + 1 by omega, hk.2.1 hIS]
      exact DrainWalk.wordAt_tr ih' fun x hx ↦ (hq₂ (a + e) (by omega) (by omega) hIS).1 _
        ⟨hF₂ _ (LibcWitness.inRange_ofNat hx (by decide)),
          hown _ _ (by omega) (LibcWitness.inRange_ofNat hx (by decide))⟩
    · exact hk.2.2 hIS v ih'

/-- **std's `DTORS` key, once set, stays set on the view** from `a` to `a + e`, as long as thread `i` stands at states
of `Inv` and its steps keep its 8 bytes (`F₂`): the others keep a set key (`StartHyp.dtors`, through the guard), and
thread `i`'s own steps leave the bytes, none of them the library's (`StartHyp.not_own_mapped`). -/
theorem dtors_keep {tp : BitVec 64} {K W : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp K W) {M : Nat}
    {Inv : MachineState → Prop} (hG : Guard r i F R Lg Inv n n M) {F₂ : BitVec 64 → Prop}
    (hF₂ : ∀ q, InRange (addrOf dtorsKeyLabel) 8 q → F₂ q) {a : Nat} (hna : n ≤ a)
    (h : ¬ WordAt ((r.s a).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) :
    ∀ e, a + e ≤ M → Lift.Quiet r i F n (a + e) → Lift.Quiet r i F₂ a (a + e) →
      (∀ j, a ≤ j → j < a + e → StandsAt r i Inv j) →
      ¬ WordAt ((r.s (a + e)).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 := by
  intro e
  induction e with
  | zero => exact fun _ _ _ _ ↦ h
  | succ e ih =>
    intro hM hq hq₂ hst
    have ih' := ih (by omega) (hq.mono (by omega)) (hq₂.mono (by omega)) fun j h1 h2 ↦ hst j h1 (by omega)
    have hs := hst (a + e) (by omega) (by omega)
    rw [show a + (e + 1) = a + e + 1 by omega]
    by_cases hIS : Lift.IS r i (a + e)
    · exact fun hw ↦ ih' (DrainWalk.wordAt_tr hw fun x hx ↦ ((hq₂ (a + e) (by omega) (by omega) hIS).1 _
        ⟨hF₂ _ (LibcWitness.inRange_ofNat hx (by decide)),
          hy.not_own_mapped (hG.next (a + e) (by omega) (by omega) hs)
            (.inl (LibcWitness.inRange_ofNat hx (by decide)))⟩).symm)
    · exact hy.dtors _ _ (hG.keep (a + e) (by omega) (by omega) hIS (hq.mono (by omega)) hs) ih'

include hsys hsp in
/-- **The count's `lock` step in the run, up to `M`** (`RmwStep` of `code` at `j`, the count's word at `a`, `rb` less
`po`; `step_upto_g` with `rmw_mem` and `count_keep`): thread `i`, standing at the step at the fresh moment `m` with the
count on its view its own `x` references plus the others' `o m`, runs at `M` from a place of `Ok`, or took the step
at some `m' < M`. Then it stands at the step's end (`mid`) at `m' + 1`; the memory `d` the step found (its view,
the store buffer being empty) held `x + o m'` in the word, the word on its view after is `v`'s value on `d`, the
others' references did not change at the step, the flags are the step's on `d`, no other byte changed, the thread
stood at the step, a state of `Inv`, from `m` to `m'`, and std's `DTORS` key, set on its view at `m`, is still set at
`m' + 1` (the others keep a set key, `StartHyp.dtors`, and the step writes only the word, apart from it), its bytes
kept by the step (`DKept`). -/
theorem rmw_upto (hlib : TextOk lib) {tp : BitVec 64} {K W' : BitVec 64 → Prop}
    (hy : StartHyp Call Lg R tp K W') {M : Nat} {Inv : MachineState → Prop} (hG : Guard r i F R Lg Inv n n M)
    {code : List Directive}
    {k j : Nat} {rb : Reg64} {po : Int} {v : Sym} (hp : Placed code k) {as ow op e}
    (hc : code[j]? = some (.instr (.regular as ow (.lock op e)))) (hrs : RmwStep code j rb po v) {a : BitVec 64}
    {W Rd : BitVec 64 → Prop} {Ok : Int64 → Prop} {s : MachineState} {mid : MachineState → Prop}
    (hs : StepP lib Call Spawn tb F W Rd R Lg Ok Inv s mid) (hpc : s.pc = Host.addrOf (k + j))
    (hb : reg s.data rb = a + BitVec.ofInt 64 po) (hnw : NoWrap a 8) (hmapR : ∀ d, R s.data.dmem d → Mapped d a 8)
    {m : Nat} (hps : SPos r i n tb F Rd R s m) (hmM : m ≤ M) (hnr : Lift.NoReadOn r i F W n m M) {o : Nat → Nat}
    (hcnt : CountOn r i F a o n M) (hown : ∀ k q, k < M → InRange a 8 q → ¬ Call.own (r.s (k + 1)).lib q) {x : Nat}
    (hx : WordAt ((r.s m).view (arch lib Call Spawn) i) a 8 (x + o m))
    (hDa : ∀ q, InRange a 8 q → ¬ InRange (addrOf dtorsKeyLabel) 8 q) :
    RunsOk r i n F Rd Ok M ∨ ∃ m' s', m ≤ m' ∧ m' < M ∧ mid s' ∧ SPos r i n tb F Rd R s' (m' + 1) ∧
      o (m' + 1) = o m' ∧ ∃ d : DataMem, WordAt d a 8 (x + o m') ∧
      WordAt ((r.s (m' + 1)).view (arch lib Call Spawn) i) a 8
        (v.eval (envF a 8 { s.data with dmem := d } 0)).toNat ∧
      Sym.FlagsOk (envF a 8 { s.data with dmem := d } 0) (nextOf code j (rmwAt rb po)).flags s'.data.status ∧
      SameOutside d ((r.s (m' + 1)).view (arch lib Call Spawn) i) (InRange a 8) ∧
      (∀ j, m ≤ j → j ≤ m' → StandsAt r i Inv j) ∧
      (¬ WordAt ((r.s m).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
        ¬ WordAt ((r.s (m' + 1)).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) ∧
      DKept r i m (m' + 1) := by
  have htr := hy.trans
  obtain ⟨⟨⟨hn, hq, t, ht, htb, hr, hat⟩, hfr, ha⟩, hrd⟩ := hps
  have hG' : Guard r i F R Lg Inv n m (m + (M - m)) := by
    rw [show m + (M - m) = M by omega]; exact hG.mono hn (Nat.le_refl _)
  have hnr' : Lift.NoReadOn r i F W n m (m + (M - m)) := by rw [show m + (M - m) = M by omega]; exact hnr
  rcases step_upto_g hsys hsp r i htr n n hs.1 hs.2.2 (M - m) m t hn hfr hq ht htb hr hat hG' hnr' with
    ⟨hte, hate, hqM, haM, hrM, -⟩ |
      ⟨m', hm', hm'M, hIS, hno', hq1, ha1, hr1, htm, hatm, l, m₁, hl, -, hm₁, hag₁, heq₁⟩
  · rw [show m + (M - m) = M by omega] at hte hate hqM haM hrM
    exact .inl (runsOk_of hsys hsp r i n hG (by omega) hqM (ha.trans haM) (hrd.trans hrM) hte htb hr hate hs.2.1
      hs.2.2 hs.1)
  -- the count before the step: the others' moves only, over the wait
  have hxm : WordAt ((r.s m').view (arch lib Call Spawn) i) a 8 (x + o m') := by
    have h := count_keep r i n hcnt (F₂ := InRange a 8) (fun _ h ↦ h) hown hn x hx (m' - m) (by omega)
      (hq1.mono (by omega)) fun j h1 h2 hj ↦ absurd hj (hno' j h1 (by omega))
    rwa [show m + (m' - m) = m' by omega] at h
  -- the step itself, on memory
  have hregs : ∀ g, reg t.st.data g = reg s.data g := fun g ↦ by
    have h := congrArg (fun st : MachineState ↦ reg st.data g) hatm.1
    exact h
  obtain ⟨hb0, hb1, l', hl', -, -, hfl, hw, hso⟩ := rmw_mem hsys hsp (libOffInstr_of hlib) hp hc hrs hIS.2 htm hr
    ((at_pc hatm).trans hpc) ((hregs rb).trans hb) (hmapR _ hatm.2) hnw
  obtain rfl : l = l' := congrArg Thr.st (Option.some.inj (hl.symm.trans hl'))
  have hv0 : (r.s m').view (arch lib Call Spawn) i = (r.s m').mem := by simp [Sys.view, Arch.view, hb0]
  have hv1 : (r.s (m' + 1)).view (arch lib Call Spawn) i = (r.s (m' + 1)).mem := by
    simp [Sys.view, Arch.view, hb1]
  have hde : { t.st.data with dmem := (r.s m').mem } = { s.data with dmem := (r.s m').mem } := by
    have := congrArg (fun st : MachineState ↦ st.data) hatm.1
    rwa [hv0] at this
  rw [hde] at hw hfl
  have hstw : ∀ j, m ≤ j → j ≤ m' → StandsAt r i Inv j := fun j h1 h2 ↦
    stands_wait r i hG.onView ht hr hat hs.2.2 h1 fun j' h1' h2' ↦ hno' j' h1' (by omega)
  -- `DTORS`: the others keep a set key over the wait, the step writes only the word
  have hdk : ¬ WordAt ((r.s m).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
      ¬ WordAt ((r.s (m' + 1)).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 := fun hd hw1 ↦ by
    have hd' : ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 := by
      rcases Nat.eq_or_lt_of_le hm' with rfl | hlt
      · exact hd
      · have hk : Lift.KeepOn r i F R n m m' := fun k h1 h2 hIS' hq' ↦
          hG.keep k (by omega) (by omega) hIS' hq' (hstw k h1 (by omega))
        have hc := Lift.keep_chain htr hk (Lift.Quiet.mono (c := m') hq1 (by omega)) (Nat.le_refl m)
          (m' - m - 1) (by omega) fun j h1 h2 ↦ hno' j h1 (by omega)
        rw [show m + (m' - m - 1) + 1 = m' by omega] at hc
        exact hy.dtors _ _ hc hd
    refine hd' (DrainWalk.wordAt_tr hw1 fun x hx ↦ ?_)
    rw [hv0, ← hso _ fun h ↦ hDa _ h (LibcWitness.inRange_ofNat hx (by decide)), ← hv1]
  refine .inr ⟨m', ⟨m₁, l.pc⟩, hm', by omega, hm₁,
    ⟨⟨⟨by omega, hq1, _, hl, htb, hr, Lift.at_end hag₁ heq₁⟩, Lift.Fresh.step (by omega) hIS, ha.trans ha1⟩,
      hrd.trans hr1⟩, ((hcnt m' (by omega) (by omega) (hq1.mono (by omega))).2.1 hIS), (r.s m').mem,
    by rw [← hv0]; exact hxm, by rw [hv1]; exact hw, ?_, by rw [hv1]; exact hso, hstw, hdk, fun k h1 h2 hISk q hq ↦ ?_⟩
  swap
  · obtain rfl : k = m' := by
      rcases Nat.lt_or_ge k m' with hk | hk
      · exact absurd hISk (hno' k h1 hk)
      · omega
    rw [hv1, hv0]
    exact hso q fun h ↦ hDa q h hq
  have hst := congrArg MachineData.status heq₁
  simp only at hst
  show Sym.FlagsOk _ _ m₁.status
  rw [← hst]
  exact hfl

include hsys hsp in
/-- **Thread `i`'s steps off the library's places keep the library's state** (`Lift.step_lib_nolib`): where it
stands at states off them from `a` up to `b`. -/
theorem nolib_keep {Inv : MachineState → Prop} (hInv : ∀ s, Inv s → ¬ lib s.pc) {a b : Nat}
    (hst : ∀ k, a ≤ k → k < b → StandsAt r i Inv k) :
    ∀ k, a ≤ k → k < b → Lift.IS r i k → (r.s (k + 1)).lib = (r.s k).lib := fun k h1 h2 hIS ↦
  let ⟨_, ht, hinv⟩ := hst k h1 h2
  Lift.step_lib_nolib hsys hsp hIS.2 ht (hInv _ hinv)

/-- **A key that thread `i`'s start made stays live over a span** (`KeysHeld` for the others' moves): the key `v`,
made live by thread `i`'s step at `j` (not live before it) and live since, up to `a`, is live up to `b` (at most `M`)
when each of thread `i`'s own steps from `a` up to `b` keeps it live. -/
theorem keys_span {K : G → Nat → Prop} {M : Nat} (hkh : KeysHeld r i K n M) {v j : Nat} (hnj : n ≤ j)
    (hISj : Lift.IS r i j) (hnot : ¬ K (r.s j).lib v) {a b : Nat} (hja : j < a) (hbM : b ≤ M)
    (hlive : ∀ j', j < j' → j' ≤ a → K (r.s j').lib v)
    (hown : ∀ k, a ≤ k → k < b → Lift.IS r i k → K (r.s k).lib v → K (r.s (k + 1)).lib v) :
    ∀ j', j < j' → j' ≤ b → K (r.s j').lib v := by
  have step : ∀ e, a + e ≤ b → ∀ j', j < j' → j' ≤ a + e → K (r.s j').lib v := by
    intro e
    induction e with
    | zero => exact fun _ ↦ hlive
    | succ e ih =>
      intro hb j' h1 h2
      rcases Nat.lt_or_ge j' (a + e + 1) with hj | hj
      · exact ih (by omega) j' h1 (by omega)
      obtain rfl : j' = a + e + 1 := by omega
      have hk : K (r.s (a + e)).lib v := ih (by omega) _ (by omega) (Nat.le_refl _)
      by_cases hIS : Lift.IS r i (a + e)
      · exact hown _ (by omega) (by omega) hIS hk
      · exact hkh _ (by omega) (by omega) hIS v
          ⟨j, hnj, by omega, hISj, hnot, fun j'' h1' h2' ↦ ih (by omega) j'' h1' h2'⟩
  intro j' h1 h2
  rcases Nat.lt_or_ge a j' with ha | ha
  · exact step (b - a) (by omega) j' h1 (by omega)
  · exact hlive j' h1 ha

include hsys hsp in
/-- **`lazy_init`'s install in the run, up to `M`** (`step_upto_g` with `cas_mem`): thread `i`, standing at the
`lock cmpxchgq` (30) at the fresh moment `m`, runs at `M` from a place of `Ok`, or took the step at some `m' < M`,
not stepping before it from `m`. Then it stands at the step's end (`mid`) at `m' + 1`, at 31 with the direction flag
kept, the library's state as it was, and its view changed only on `DTORS`: where `DTORS` held RAX on its view at
`m'` it now holds RDI, ZF set and the registers kept; where not, the view is as it was, RAX the word there, ZF clear
and the other registers kept. The thread stood at the step, a state of `Inv`, from `m` to `m'`, and the others kept
`R` on its view over that wait. -/
theorem cas_upto (hlib : TextOk lib) {tp : BitVec 64} {K W' : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp K W')
    {M : Nat}
    {Inv : MachineState → Prop} (hG : Guard r i F R Lg Inv n n M) {k : Nat}
    (hp : Placed ProverX64V3Clmul.Runtime.LazyKeyLazyInit.code k) {W Rd : BitVec 64 → Prop} {Ok : Int64 → Prop}
    {s : MachineState} {mid : MachineState → Prop} (hs : StepP lib Call Spawn tb F W Rd R Lg Ok Inv s mid)
    (hpc : s.pc = Host.addrOf (k + 30)) (hn : (addrOf dtorsKeyLabel).toNat + 8 ≤ 2 ^ 64)
    (hmapR : ∀ d, R s.data.dmem d → Mapped d (addrOf dtorsKeyLabel) 8)
    {m : Nat} (hps : SPos r i n tb F Rd R s m) (hmM : m ≤ M) (hnr : Lift.NoReadOn r i F W n m M) :
    RunsOk r i n F Rd Ok M ∨ ∃ m' s', m ≤ m' ∧ m' < M ∧ mid s' ∧ SPos r i n tb F Rd R s' (m' + 1) ∧
      (∀ j, m ≤ j → j ≤ m' → StandsAt r i Inv j) ∧ (∀ j, m ≤ j → j < m' → ¬ Lift.IS r i j) ∧
      R ((r.s m).view (arch lib Call Spawn) i) ((r.s m').view (arch lib Call Spawn) i) ∧ Lift.IS r i m' ∧
      (r.s (m' + 1)).lib = (r.s m').lib ∧ s'.pc = Host.addrOf (k + 30 + 1) ∧ s'.data.df = s.data.df ∧
      SameOutside ((r.s m').view (arch lib Call Spawn) i) ((r.s (m' + 1)).view (arch lib Call Spawn) i)
        (InRange (addrOf dtorsKeyLabel) 8) ∧
      ((wordOf ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 = (reg s.data .rax).toNat ∧
          s'.data.status.zf = true ∧ (∀ g, reg s'.data g = reg s.data g) ∧
          WordAt ((r.s (m' + 1)).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 (reg s.data .rdi).toNat) ∨
        (wordOf ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 ≠ (reg s.data .rax).toNat ∧
          s'.data.status.zf = false ∧
          (r.s (m' + 1)).view (arch lib Call Spawn) i = (r.s m').view (arch lib Call Spawn) i ∧
          reg s'.data .rax =
            BitVec.ofNat 64 (wordOf ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8) ∧
          ∀ g, g ≠ .rax → reg s'.data g = reg s.data g)) := by
  have htr := hy.trans
  obtain ⟨⟨⟨hn0, hq, t, ht, htb, hr, hat⟩, hfr, ha⟩, hrd⟩ := hps
  have hG' : Guard r i F R Lg Inv n m (m + (M - m)) := by
    rw [show m + (M - m) = M by omega]; exact hG.mono hn0 (Nat.le_refl _)
  have hnr' : Lift.NoReadOn r i F W n m (m + (M - m)) := by rw [show m + (M - m) = M by omega]; exact hnr
  rcases step_upto_g hsys hsp r i htr n n hs.1 hs.2.2 (M - m) m t hn0 hfr hq ht htb hr hat hG' hnr' with
    ⟨hte, hate, hqM, haM, hrM, -⟩ |
      ⟨m', hm', hm'M, hIS, hno', hq1, ha1, hr1, htm, hatm, l, m₁, hl, -, hm₁, hag₁, heq₁⟩
  · rw [show m + (M - m) = M by omega] at hte hate hqM haM hrM
    exact .inl (runsOk_of hsys hsp r i n hG (by omega) hqM (ha.trans haM) (hrd.trans hrM) hte htb hr hate hs.2.1
      hs.2.2 hs.1)
  have hregs : ∀ g, reg t.st.data g = reg s.data g := fun g ↦ by
    have h := congrArg (fun st : MachineState ↦ reg st.data g) hatm.1
    exact h
  have hdft : t.st.data.df = s.data.df := by
    have h := congrArg (fun st : MachineState ↦ st.data.df) hatm.1
    exact h
  have hpct : t.st.pc = Host.addrOf (k + 30) := (at_pc hatm).trans hpc
  have hnl : ¬ lib t.st.pc := by rw [hpct]; exact not_lib_at hlib hp LazyInit.casD_at
  obtain ⟨hb0, hb1, l', hl', hpc', hdf', hso, hc⟩ := cas_mem hsys hsp hlib hp hIS.2 htm hr hpct (hmapR _ hatm.2) hn
  obtain rfl : l = l' := congrArg Thr.st (Option.some.inj (hl.symm.trans hl'))
  have hv0 : (r.s m').view (arch lib Call Spawn) i = (r.s m').mem := by simp [Sys.view, Arch.view, hb0]
  have hv1 : (r.s (m' + 1)).view (arch lib Call Spawn) i = (r.s (m' + 1)).mem := by
    simp [Sys.view, Arch.view, hb1]
  have hreg₁ : ∀ g, reg m₁ g = reg l.data g := fun g ↦ by
    have h := congrArg (fun m : MachineData ↦ reg m g) heq₁
    exact h.symm
  have hzf₁ : m₁.status.zf = l.data.status.zf := by
    have h := congrArg (fun m : MachineData ↦ m.status.zf) heq₁
    exact h.symm
  have hdf₁ : m₁.df = l.data.df := by
    have h := congrArg (fun m : MachineData ↦ m.df) heq₁
    exact h.symm
  have hstw : ∀ j, m ≤ j → j ≤ m' → StandsAt r i Inv j := fun j h1 h2 ↦
    stands_wait r i hG.onView ht hr hat hs.2.2 h1 fun j' h1' h2' ↦ hno' j' h1' (by omega)
  -- the others kept `R` over the wait
  have hwait : R ((r.s m).view (arch lib Call Spawn) i) ((r.s m').view (arch lib Call Spawn) i) := by
    rcases Nat.eq_or_lt_of_le hm' with rfl | hlt
    · exact hy.refl _
    · have hk : Lift.KeepOn r i F R n m m' := fun k h1 h2 hIS' hq' ↦
        hG.keep k (by omega) (by omega) hIS' hq' (hstw k h1 (by omega))
      have hc := Lift.keep_chain htr hk (Lift.Quiet.mono (c := m') hq1 (by omega)) (Nat.le_refl m)
        (m' - m - 1) (by omega) fun j h1 h2 ↦ hno' j h1 (by omega)
      rwa [show m + (m' - m - 1) + 1 = m' by omega] at hc
  refine .inr ⟨m', ⟨m₁, l.pc⟩, hm', by omega, hm₁,
    ⟨⟨⟨by omega, hq1, _, hl, htb, hr, Lift.at_end hag₁ heq₁⟩, Lift.Fresh.step (by omega) hIS, ha.trans ha1⟩,
      hrd.trans hr1⟩, hstw, hno', hwait, hIS, Lift.step_lib_nolib hsys hsp hIS.2 htm hnl, hpc',
    hdf₁.trans (hdf'.trans hdft), by rw [hv0, hv1]; exact hso, ?_⟩
  rcases hc with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩
  · exact .inl ⟨by rw [hv0, ← hregs .rax]; exact h1, hzf₁.trans h2,
      fun g ↦ (hreg₁ g).trans ((h3 g).trans (hregs g)), by rw [hv1, ← hregs .rdi]; exact h4⟩
  · exact .inr ⟨by rw [hv0, ← hregs .rax]; exact h1, hzf₁.trans h2, by rw [hv0, hv1]; exact h3,
      (hreg₁ .rax).trans (by rw [hv0]; exact h4), fun g hg ↦ (hreg₁ g).trans ((h5 g hg).trans (hregs g))⟩

end

/-! ## What the start's own steps keep of the library's state

`DtorsOthers` and `BoxOthers` speak of the others' moves only. Thread `i`'s own steps keep `DtorsKey` and the box's
block by the start's code and its calls' contracts (`OwnOn`): a step off the library's places leaves the library's
state as it is (`nolib_keep`), and each call of the library keeps the live blocks and keys by its contract (`LiveKept`;
`lazy_init`'s `pthread_key_delete` a key it made and holds, `MadeHeld`). `dtorsKey_span` and `box_span` carry the two
across a piece of the start. -/

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)} {i : Nat} {K : G → Nat → Prop} {B : G → BitVec 64 → Nat → Prop}
  {box : BitVec 64} {n : Nat}

variable (r i K B box n) in
/-- **Thread `i`'s step at `k` keeps what the start needs of the library's state**: `DTORS`' 8 bytes on its view,
every key live at `k` but one it made live and has held since (`MadeHeld`: `lazy_init` deletes only those), and the
box's block (`B`). -/
def OwnStep (k : Nat) : Prop :=
  DKept r i k (k + 1) ∧ (∀ v, K (r.s k).lib v → ¬ MadeHeld r i K n k v → K (r.s (k + 1)).lib v) ∧
    (B (r.s k).lib box 24 → B (r.s (k + 1)).lib box 24)

variable (r i K B box n) in
/-- **Thread `i`'s steps from `a` up to `b` keep it** (`OwnStep`). -/
def OwnOn (a b : Nat) : Prop := ∀ k, a ≤ k → k < b → Lift.IS r i k → OwnStep r i K B box n k

theorem DKept.trans {a b c : Nat} (h₁ : DKept r i a b) (h₂ : DKept r i b c) : DKept r i a c := fun k h1 h2 hIS ↦
  (Nat.lt_or_ge k b).elim (fun h ↦ h₁ k h1 h hIS) fun h ↦ h₂ k h h2 hIS

theorem OwnOn.trans {a b c : Nat} (h₁ : OwnOn r i K B box n a b) (h₂ : OwnOn r i K B box n b c) :
    OwnOn r i K B box n a c := fun k h1 h2 hIS ↦
  (Nat.lt_or_ge k b).elim (fun h ↦ h₁ k h1 h hIS) fun h ↦ h₂ k h h2 hIS

/-- Fewer steps. -/
theorem OwnOn.le {a b b' : Nat} (h : OwnOn r i K B box n a b) (hb : b' ≤ b) : OwnOn r i K B box n a b' :=
  fun k h1 h2 ↦ h k h1 (by omega)

/-- No step of thread `i`, nothing to keep. -/
theorem OwnOn.of_wait {a b : Nat} (h : ∀ k, a ≤ k → k < b → ¬ Lift.IS r i k) : OwnOn r i K B box n a b :=
  fun k h1 h2 hIS ↦ absurd hIS (h k h1 h2)

/-- One more step, which keeps it. -/
theorem OwnOn.snoc {a b : Nat} (h : OwnOn r i K B box n a b) (hb : Lift.IS r i b → OwnStep r i K B box n b) :
    OwnOn r i K B box n a (b + 1) := fun k h1 h2 hIS ↦
  (Nat.lt_or_ge k b).elim (fun h' ↦ h k h1 h' hIS) fun h' ↦ by
    obtain rfl : k = b := by omega
    exact hb hIS

/-- **Steps that keep the library's state and `DTORS`' bytes keep it.** -/
theorem OwnOn.of_pure {a b : Nat} (hl : ∀ k, a ≤ k → k < b → Lift.IS r i k → (r.s (k + 1)).lib = (r.s k).lib)
    (hd : DKept r i a b) : OwnOn r i K B box n a b := fun k h1 h2 hIS ↦
  ⟨fun k' h1' h2' hIS' ↦ hd k' (by omega) (by omega) hIS', fun v hv _ ↦ by rw [hl k h1 h2 hIS]; exact hv,
    fun hb ↦ by rw [hl k h1 h2 hIS]; exact hb⟩

/-- **A step of the library that keeps the live blocks and keys but those it made and holds** (`LiveKept` but
`MadeHeld`), and `DTORS`' bytes, keeps it. -/
theorem ownStep_of_kept {k : Nat} {D : Nat → Prop} (hd : DKept r i k (k + 1))
    (hkept : LiveKept B K D (r.s k).lib (r.s (k + 1)).lib) (hD : ∀ v, D v → K (r.s k).lib v → MadeHeld r i K n k v) :
    OwnStep r i K B box n k :=
  ⟨hd, fun v hv hnm ↦ hkept.2 v hv fun hdv ↦ hnm (hD v hdv hv), hkept.1 box 24⟩

/-- **Steps that keep `F₂`, `DTORS`' bytes among them, keep `DTORS`' bytes** (`Quiet`), where thread `i` stood at
states of the guard's `Inv` (so the library's states after them are of `Lg`, none owning them:
`StartHyp.not_own_mapped`). -/
theorem dkept_of {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F F₂ : BitVec 64 → Prop} {tp : BitVec 64}
    {Kp W : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp Kp W) {Inv : MachineState → Prop} {n₀ a' b' : Nat}
    (hG : Guard r i F R Lg Inv n₀ a' b') (hF₂ : ∀ q, InRange (addrOf dtorsKeyLabel) 8 q → F₂ q) {a b : Nat}
    (ha : a' ≤ a) (hb : b ≤ b') (hq : Lift.Quiet r i F₂ a b) (hst : ∀ j, a ≤ j → j < b → StandsAt r i Inv j) :
    DKept r i a b := fun k h1 h2 hIS q hd ↦
  (hq k h1 h2 hIS).1 q
    ⟨hF₂ q hd, hy.not_own_mapped (hG.next k (by omega) (by omega) (hst k h1 h2)) (.inl hd)⟩

/-- **Thread `i`'s step keeps `DtorsKey`** (`OwnStep`): `DTORS` holds the word it held, and its key stays live, not
being one the thread made and holds. -/
theorem DtorsKey.own {k : Nat} (hIS : Lift.IS r i k) (hs : OwnStep r i K B box n k) (h : DtorsKey r i K n k) :
    DtorsKey r i K n (k + 1) := fun v hv hw ↦ by
  have hw' : WordAt ((r.s k).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 v :=
    DrainWalk.wordAt_tr hw fun x hx ↦
      (hs.1 k (Nat.le_refl _) (Nat.lt_succ_self k) hIS _ (LibcWitness.inRange_ofNat hx (by decide))).symm
  obtain ⟨hK, hnm⟩ := h v hv hw'
  refine ⟨hs.2.1 _ hK hnm, fun ⟨j, hj1, hj2, hISj, hnot, hheld⟩ ↦ ?_⟩
  rcases Nat.lt_or_ge j k with hjk | hjk
  · exact hnm ⟨j, hj1, hjk, hISj, hnot, fun j' h1 h2 ↦ hheld j' h1 (by omega)⟩
  · obtain rfl : j = k := by omega
    exact hnot hK

/-- **`DTORS`' key along the start** (`DtorsKey`, thread `i`'s view): from `a` up to `b` (at most `M`), the others keep
it and a nonzero `DTORS` word (`DtorsOthers`), and thread `i`'s steps keep it and `DTORS`' bytes (`OwnOn`). -/
theorem dtorsKey_span {F : BitVec 64 → Prop} {M : Nat} (hdo : DtorsOthers r i F K n M) {a b : Nat} (hna : n ≤ a)
    (hbM : b ≤ M) (hq : Lift.Quiet r i F n b) (hown : OwnOn r i K B box n a b) (h : DtorsKey r i K n a) :
    ∀ e, a + e ≤ b → DtorsKey r i K n (a + e) ∧
      ∀ v, v ≠ 0 → WordAt ((r.s a).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 v →
        WordAt ((r.s (a + e)).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 v
  | 0, _ => ⟨h, fun _ _ hw ↦ hw⟩
  | e + 1, hb => by
    obtain ⟨ih, ihw⟩ := dtorsKey_span hdo hna hbM hq hown h e (by omega)
    rw [show a + (e + 1) = a + e + 1 by omega]
    by_cases hIS : Lift.IS r i (a + e)
    · have hs := hown (a + e) (by omega) (by omega) hIS
      exact ⟨ih.own hIS hs, fun v hv hw ↦ DrainWalk.wordAt_tr (ihw v hv hw) fun x hx ↦
        hs.1 _ (Nat.le_refl _) (Nat.lt_succ_self _) hIS _ (LibcWitness.inRange_ofNat hx (by decide))⟩
    · obtain ⟨h1, h2⟩ := hdo.2 (a + e) (by omega) (by omega) (hq.mono (by omega)) hIS ih
      exact ⟨h1, fun v hv hw ↦ h2 v hv (ihw v hv hw)⟩

/-- **Thread `i`'s steps keep `F` across a wait** (none of them from `a` up to `b`). -/
theorem quiet_wait {F : BitVec 64 → Prop} {a b : Nat} (hq : Lift.Quiet r i F n a)
    (hno : ∀ j, a ≤ j → j < b → ¬ Lift.IS r i j) : Lift.Quiet r i F n b := fun j h1 h2 hj ↦
  (Nat.lt_or_ge j a).elim (fun h ↦ hq j h1 h hj) fun h ↦
    (Nat.lt_or_ge j b).elim (fun h' ↦ absurd hj (hno j h h')) fun h' ↦ absurd h2 (by omega)

/-- **The box's block along the start** (`B`): from `a` up to `b` (at most `M`), thread `i` standing where its box is
live, the others keep it (`BoxOthers`), and thread `i`'s steps keep it (as `OwnOn` does). -/
theorem box_span {F : BitVec 64 → Prop} {sp : BitVec 64} {M : Nat} (hbo : BoxOthers r i F sp box B n M) {a b : Nat}
    (hna : n ≤ a) (hbM : b ≤ M) (hq : Lift.Quiet r i F n b)
    (hown : ∀ k, a ≤ k → k < b → Lift.IS r i k → B (r.s k).lib box 24 → B (r.s (k + 1)).lib box 24)
    (hst : ∀ j, a ≤ j → j < b → StandsAt r i (BoxLive sp) j) (h : B (r.s a).lib box 24) :
    ∀ e, a + e ≤ b → B (r.s (a + e)).lib box 24
  | 0, _ => h
  | e + 1, hb => by
    have ih := box_span hbo hna hbM hq hown hst h e (by omega)
    rw [show a + (e + 1) = a + e + 1 by omega]
    by_cases hIS : Lift.IS r i (a + e)
    · exact hown (a + e) (by omega) (by omega) hIS ih
    · exact hbo.2 (a + e) (by omega) (by omega) (hq.mono (by omega)) hIS (hst (a + e) (by omega) (by omega)) ih

end

end ProverAsm.Threads.Start
