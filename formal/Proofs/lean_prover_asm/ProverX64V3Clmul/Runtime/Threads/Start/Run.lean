import ProverX64V3Clmul.Runtime.Threads.Start.Hyps
import ProverX64V3Clmul.Runtime.Threads.Start.WalkPc
import ProverX64V3Clmul.Runtime.Threads.Start.Count

/-!
# The start's run, piece by piece (threads, a thread's start)

`start_safe` composes the start's pieces at the run level, as `drain_safe_rd` composes `drain`'s. The pieces are of
two kinds (`HANDOFF.md`, worker `ThreadStart11`'s finding):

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
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Threads.Lift (StepA)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {tb : BitVec 64} {F : BitVec 64 → Prop}

variable (lib Call Spawn) in
/-- **A step of the start from a place `Ok`**: a step within `R` that reads atomically, only `Rd` (`StepA`), from a
state whose `pc` is a place of `Ok`. -/
def StepP (tb : BitVec 64) (F W Rd : BitVec 64 → Prop) (R : DataMem → DataMem → Prop) (Lg : G → Prop)
    (Ok : Int64 → Prop) (s : MachineState) (P : MachineState → Prop) : Prop :=
  StepA lib Call Spawn tb F W Rd R Lg s P ∧ Ok s.pc

/-- **Thread `i`'s start stands at `s` at the fresh moment `m`** (`PosA`), its steps from `n` having read only
`Rd`. -/
def SPos (r : Run (arch lib Call Spawn)) (i n : Nat) (tb : BitVec 64) (F Rd : BitVec 64 → Prop)
    (R : DataMem → DataMem → Prop) (s : MachineState) (m : Nat) : Prop :=
  DrainWalk.PosA r i n tb F R s m ∧ Lift.ReadOn r i Rd n m

omit [Host] in
/-- The thread's `pc` is the state's it stands at. -/
theorem at_pc {t : Thr MachineState} {d : DataMem} {s : MachineState} (h : Lift.At R t d s) : t.st.pc = s.pc :=
  congrArg (·.pc) h.1

/-- A place of the C library is a place of the start. -/
theorem place_lib {pc : Int64} (h : lib pc) : StartPlace lib pc := .inl h

/-- A directive of one of the start's functions is a place of the start. -/
theorem place_code {c : List Directive} (hc : c ∈ startCodes) {k j : Nat} (hp : Placed c k) (hj : j < c.length)
    {pc : Int64} (hpc : pc = Host.addrOf (k + j)) : StartPlace lib pc :=
  .inr (.inl ⟨c, hc, k, j, hp, hj, hpc⟩)

/-- A directive of the pool loop's head before the generation load is a place of the start. -/
theorem place_head {k j : Nat} (hp : Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code k) (hj : HeadPath j)
    {pc : Int64} (hpc : pc = Host.addrOf (k + j)) : StartPlace lib pc :=
  .inr (.inr ⟨k, j, hp, hj, hpc⟩)

/-- **A step of the start at a known place** (`StepP` from `StepA`). -/
theorem stepP_of {W Rd : BitVec 64 → Prop} {Ok : Int64 → Prop} {s : MachineState} {P : MachineState → Prop}
    (h : StepA lib Call Spawn tb F W Rd R Lg s P) (hok : Ok s.pc) : StepP lib Call Spawn tb F W Rd R Lg Ok s P :=
  ⟨h, hok⟩

/-- A directive of one of the start's functions is a place of the program. -/
theorem CodePc.prog {pc : Int64} (h : CodePc pc) : ProgPc pc :=
  let ⟨c, _, k, j, hp, hj, he⟩ := h
  ⟨c, k, j, hp, hj, he⟩

/-- **A walk of kept bytes, each step from a directive of the code, is a run of the start's steps from places
`Ok`** (`eventually_stepA_start` with `step1AccPc`): its steps read only `Rd` and write only `Wr`, which `R` keeps
(`K`), `Wr` written by the thread alone (`W`), none of `F`; every directive of `code` placed at `k` that is not a
cut is a place of `Ok` (`place_code` for the start's functions). -/
theorem eventually_stepP_start {tp : BitVec 64} {K W Rd Wr W' : BitVec 64 → Prop} {wl : List (BitVec 64)}
    {code : List Directive} {k : Nat} {cuts : List Nat} {Ok : Int64 → Prop}
    (hlib : LibOffProg lib) (hy : StartHyp Call Lg R tp K W)
    (hK : ∀ q, Rd q ∨ Wr q → K q) (hW : ∀ q, Wr q → W q) (hD : DtorsWhole Wr) (hwl : ∀ q, Wr q → q ∈ wl) (hF : ∀ q, F q → ¬ Wr q)
    (hp : Placed code k) (hok : ∀ j, j < code.length → j ∉ cuts → Ok (Host.addrOf (k + j)))
    {Q : MachineState → Prop} {s : MachineState} (h : Eventually (step1AccPc Rd Wr code k cuts) Q s) :
    Eventually (StepP lib Call Spawn tb F W' Rd R Lg Ok) Q s := by
  induction h with
  | done s hq => exact .done s hq
  | step s mid hs _ ih =>
    obtain ⟨hacc, j, hpc, -, hjc, hjl⟩ := hs
    have hl : ¬ lib s.pc := hpc ▸ hlib code k j hp hjl
    exact .step s mid ⟨Lift.stepA_of_acc (fun d₁ d₂ hR q hq ↦ (hy.keep d₁ d₂ hR q (hK q hq)).symm)
      (fun d₁ d₂ e₁ e₂ hR h₁ h₂ hag ↦ hy.wr Wr hW hD d₁ d₂ e₁ e₂ hR h₁ h₂ fun q hq ↦ (hag q (.inr hq)).symm)
      hwl hF hl hacc, hpc ▸ hok j hjl hjc⟩ ih

/-- **A walk of kept bytes whose steps stand at places `Ok₀` is a run of the start's steps from places `Ok`**
(`FAcc`, `HAcc`, `OAcc`, `CAcc` runs; `eventually_stepP_start` for `step1AccPc`): its steps read only `Rd` and write
only `Wr`, which `R` keeps (`K`), `Wr` written by the thread alone (`W`), none of `F`. Each place of `Ok₀` is one of
the program's (`hprog`), so none is the library's (`LibOffProg`). -/
theorem eventually_stepP_ok {tp : BitVec 64} {K W Rd Wr W' : BitVec 64 → Prop} {wl : List (BitVec 64)}
    {Ok₀ Ok : Int64 → Prop} (hlib : LibOffProg lib) (hprog : ∀ pc, Ok₀ pc → ProgPc pc)
    (hy : StartHyp Call Lg R tp K W) (hK : ∀ q, Rd q ∨ Wr q → K q) (hW : ∀ q, Wr q → W q) (hD : DtorsWhole Wr)
    (hwl : ∀ q, Wr q → q ∈ wl) (hF : ∀ q, F q → ¬ Wr q) (hok : ∀ pc, Ok₀ pc → Ok pc)
    {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (fun s P ↦ Sym.step1Acc Rd Wr Host.exe s P ∧ Ok₀ s.pc) Q s) :
    Eventually (StepP lib Call Spawn tb F W' Rd R Lg Ok) Q s :=
  Eventually.of_imp (fun _ _ hs ↦ ⟨Lift.stepA_of_acc (fun d₁ d₂ hR q hq ↦ (hy.keep d₁ d₂ hR q (hK q hq)).symm)
      (fun d₁ d₂ e₁ e₂ hR h₁ h₂ hag ↦ hy.wr Wr hW hD d₁ d₂ e₁ e₂ hR h₁ h₂ fun q hq ↦ (hag q (.inr hq)).symm)
      hwl hF (hlib.not_lib (hprog _ hs.2)) hs.1, hok _ hs.2⟩) h

/-- **A read-only access of kept bytes from places `Ok₀` is a run of the start's steps from places `Ok`**, for any
`F` (`ro_stepAt` with places: the box's reads, the handle's words, the GOT slots, the closure's data). -/
theorem ro_stepP {tp : BitVec 64} {K W Rd W' : BitVec 64 → Prop} {Ok₀ Ok : Int64 → Prop}
    (hlib : LibOffProg lib) (hprog : ∀ pc, Ok₀ pc → ProgPc pc) (hy : StartHyp Call Lg R tp K W)
    (hK : ∀ q, Rd q → K q) (hok : ∀ pc, Ok₀ pc → Ok pc) {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (fun s P ↦ Sym.step1Acc Rd (fun _ ↦ False) Host.exe s P ∧ Ok₀ s.pc) Q s) :
    Eventually (StepP lib Call Spawn tb F W' Rd R Lg Ok) Q s :=
  eventually_stepP_ok (wl := []) hlib hprog hy (fun q hq ↦ hq.elim (hK q) False.elim) (fun _ h ↦ h.elim)
    .none (fun _ h ↦ h.elim) (fun _ _ h ↦ h) hok h

/-- **An access of a word the thread alone writes and `R` keeps, from places `Ok₀`, is a run of the start's steps from
places `Ok`** (`word_stepAt` with places: the thread-locals, the record's `Once` word): it reads and writes only the
`n` bytes at `a`, kept (`K`), the thread's to write (`W`), none of `F`. -/
theorem word_stepP {tp : BitVec 64} {K W W' : BitVec 64 → Prop} {a : BitVec 64} {n : Nat} {Ok₀ Ok : Int64 → Prop}
    (hlib : LibOffProg lib) (hprog : ∀ pc, Ok₀ pc → ProgPc pc) (hy : StartHyp Call Lg R tp K W)
    (hK : ∀ q, InRange a n q → K q) (hW : ∀ q, InRange a n q → W q) (hF : ∀ q, F q → ¬ InRange a n q)
    (hD : ∀ q, InRange a n q → ¬ InRange (addrOf dtorsKeyLabel) 8 q) (hok : ∀ pc, Ok₀ pc → Ok pc) {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (fun s P ↦ Sym.step1Acc (InRange a n) (InRange a n) Host.exe s P ∧ Ok₀ s.pc) Q s) :
    Eventually (StepP lib Call Spawn tb F W' (InRange a n) R Lg Ok) Q s :=
  eventually_stepP_ok (wl := DrainWalk.bytesOf a n) hlib hprog hy (fun q hq ↦ hK q (hq.elim id id)) hW
    (.apart hD) (fun _ h ↦ DrainWalk.mem_bytesOf h) hF hok h

/-- A larger `W`, `Rd` and `Ok`, a smaller `F`. -/
theorem StepP.mono {F₁ W W' Rd Rd' : BitVec 64 → Prop} {Ok Ok' : Int64 → Prop} {s : MachineState}
    {P : MachineState → Prop} (hF : ∀ q, F₁ q → F q) (hW : ∀ q, W q → W' q) (hRd : ∀ q, Rd q → Rd' q)
    (hOk : ∀ pc, Ok pc → Ok' pc) (h : StepP lib Call Spawn tb F W Rd R Lg Ok s P) :
    StepP lib Call Spawn tb F₁ W' Rd' R Lg Ok' s P :=
  ⟨⟨(DrainWalk.stepA_anti hF h.1).1, Lift.AtomAt.mono hW hRd h.1.2⟩, hOk _ h.2⟩

/-- **A run of steps within `R` from places `Ok`** (`run_upto`, each step's place kept): thread `i`, standing where
the run starts at the fresh moment `m`, stands at some `k` up to `M` at an end of the run (`Q`) at a fresh moment, or
at `M` at a step of the run from a place of `Ok`. -/
theorem run_upto_pc (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) (r : Run (arch lib Call Spawn)) (i : Nat)
    {W Rd : BitVec 64 → Prop} {Ok : Int64 → Prop} (htr : ∀ a b c, R a b → R b c → R a c) (n₀ n : Nat)
    (hg : ∀ k, n₀ ≤ k → Lg (r.s k).lib) {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (StepP lib Call Spawn tb F W Rd R Lg Ok) Q s) :
    ∀ M m t, n₀ ≤ m → m ≤ M → Lift.Fresh r i n m → Lift.Quiet r i F n₀ m → (r.s m).thr i = some t → t.tb = tb →
      t.mode = .run → Lift.At R t ((r.s m).view (arch lib Call Spawn) i) s → Lift.KeepOn r i F R n₀ m M →
      Lift.NoReadOn r i F W n₀ m M →
      ∃ k, m ≤ k ∧ k ≤ M ∧ Lift.Quiet r i F n₀ k ∧ Lift.AtomOn r i n m k ∧ Lift.ReadOn r i Rd m k ∧ ∃ t' s',
        (r.s k).thr i = some t' ∧ t'.tb = tb ∧ t'.mode = .run ∧
        Lift.At R t' ((r.s k).view (arch lib Call Spawn) i) s' ∧
        ((Q s' ∧ Lift.Fresh r i n k) ∨ (k = M ∧ Ok s'.pc ∧ ∃ mid, StepA lib Call Spawn tb F W Rd R Lg s' mid)) := by
  induction h with
  | done s hQ =>
    exact fun _ m t _ hmM hfr hq ht htb hr hat _ _ ↦
      ⟨m, Nat.le_refl _, hmM, hq, Lift.AtomOn.nil, Lift.ReadOn.nil, t, s, ht, htb, hr, hat, .inl ⟨hQ, hfr⟩⟩
  | step s mid hs _ ih =>
    intro M m t hn hmM hfr hq ht htb hr hat hk hnr
    have hk' : Lift.KeepOn r i F R n₀ m (m + (M - m)) := by rw [show m + (M - m) = M by omega]; exact hk
    have hnr' : Lift.NoReadOn r i F W n₀ m (m + (M - m)) := by rw [show m + (M - m) = M by omega]; exact hnr
    rcases Lift.step_upto hsys hsp r i htr n₀ n hg hs.1 (M - m) m t hn hfr hq ht htb hr hat hk' hnr' with
      ⟨hte, hate, hqe, hae, hre, -⟩ | ⟨m', h1, h2, hIS, -, hqm, ham, hrm, -, -, l, m₁, hl, -, hm₁, hag₁, heq₁⟩
    · rw [show m + (M - m) = M by omega] at hte hate hqe hae hre
      exact ⟨M, hmM, Nat.le_refl _, hqe, hae, hre, t, s, hte, htb, hr, hate, .inr ⟨rfl, hs.2, mid, hs.1⟩⟩
    · obtain ⟨k, hk1, hk2, hqk, hak, hrk, rest⟩ := ih _ hm₁ M (m' + 1) _ (by omega) (by omega)
        (Lift.Fresh.step (by have := hfr.1; omega) hIS) hqm hl htb hr (Lift.at_end hag₁ heq₁)
        (hk.mono (by omega) (Nat.le_refl _)) (hnr.mono (by omega) (Nat.le_refl _))
      exact ⟨k, by omega, hk2, hqk, ham.trans hak, hrm.trans hrk, rest⟩

variable (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
  (r : Run (arch lib Call Spawn)) (i n : Nat) (hg : ∀ k, Lg (r.s k).lib)

/-- **The start runs at `M` from a place of `Ok`**: `RunsAt`, reading only `Rd` from `n`, at a place of `Ok`. -/
def RunsOk (F Rd : BitVec 64 → Prop) (Ok : Int64 → Prop) (M : Nat) : Prop :=
  DrainWalk.RunsAt r i n (F := F) M ∧ Lift.ReadOn r i Rd n M ∧ ∃ t', (r.s M).thr i = some t' ∧ Ok t'.st.pc

include hsys hsp hg in
/-- **A run of the start within `R`, up to `M`** (`pos_upto` with the reads and the places): it runs at `M` from a
place of `Ok`, or reached the run's end at a fresh moment up to `M`. The others do not read `W` meanwhile (`hnr`). -/
theorem spos_upto (htr : ∀ a b c, R a b → R b c → R a c) {M : Nat} (hkeep : Lift.KeepOn r i F R n n M)
    {W Rd : BitVec 64 → Prop} {Ok : Int64 → Prop} {Q : MachineState → Prop} {s : MachineState} {m : Nat}
    (h : Eventually (StepP lib Call Spawn tb F W Rd R Lg Ok) Q s) (hp : SPos r i n tb F Rd R s m) (hmM : m ≤ M)
    (hnr : Lift.NoReadOn r i F W n m M) :
    RunsOk r i n F Rd Ok M ∨ ∃ m' s', m ≤ m' ∧ m' ≤ M ∧ Q s' ∧ SPos r i n tb F Rd R s' m' := by
  obtain ⟨⟨⟨hn, hq, t, ht, htb, hr, hat⟩, hfr, ha⟩, hrd⟩ := hp
  obtain ⟨k, hk, hkM, hqk, hak, hrk, t', s', ht', htb', hr', hat', ⟨hQ, hfk⟩ | ⟨rfl, hok, mid, hs⟩⟩ :=
    run_upto_pc hsys hsp r i htr n n (fun k _ ↦ hg k) h M m t hn hmM hfr hq ht htb hr hat
      (hkeep.mono hn (Nat.le_refl _)) hnr
  · exact .inr ⟨k, s', hk, hkM, hQ, ⟨⟨by omega, hqk, t', ht', htb', hr', hat'⟩, hfk, ha.trans hak⟩, hrd.trans hrk⟩
  · exact .inl ⟨DrainWalk.runs_of hsys hsp r i n hg hqk (ha.trans hak) ht' htb' hr' hat' hs, hrd.trans hrk, t', ht',
      by rw [at_pc hat']; exact hok⟩

include hsys hsp in
/-- **A library call that changes the library's state, taken alone** (as `drain_safe` takes its `lock xadd`): the
call is a step within `R` that keeps `F₂`, larger than `F` (for the start: the kept bytes `K` that the call does not
write), from library states of `Lg`, which the run's are from `m` on (`hgm`: a call may ask more of the library's
state than `StartSafe`'s `Lg`, as a live key). Thread `i`, standing at it at the fresh moment `m`, runs at `M` from a
place of `Ok`, or took it at some `m' < M`: it stands at an end of the call (`mid`) at `m' + 1`, and every byte of `K`
and `F₂` is on its view as it was at `m`: the others kept `K` up to `m'` (`R` keeps it), the call kept `F₂` outside
the library's bytes (`Quiet`), and the library owns no byte of `K` (`hno`; `StartHyp.not_own` for `StartKeptB`). So
too a byte of `F₂` that `R` keeps mapped and no library state owns stays mapped on the view. -/
theorem call_upto (htr : ∀ a b c, R a b → R b c → R a c) {M : Nat} (hkeep : Lift.KeepOn r i F R n n M)
    {F₂ K W Rd : BitVec 64 → Prop} (hF : ∀ q, F q → F₂ q)
    (hK : ∀ d d', R d d' → ∀ q, K q → d'.get? q = d.get? q) (hno : ∀ g, Lg g → ∀ q, K q → ¬ Call.own g q)
    {Ok : Int64 → Prop} {s : MachineState} {mid : MachineState → Prop}
    (hs : StepP lib Call Spawn tb F₂ W Rd R Lg Ok s mid) {m : Nat} (hp : SPos r i n tb F Rd R s m) (hmM : m ≤ M)
    (hgm : ∀ k, m ≤ k → Lg (r.s k).lib) (hnr : Lift.NoReadOn r i F W n m M) :
    RunsOk r i n F Rd Ok M ∨ ∃ m' s', m ≤ m' ∧ m' < M ∧ mid s' ∧ SPos r i n tb F Rd R s' (m' + 1) ∧
      Lift.Quiet r i F₂ m (m' + 1) ∧
      (∀ q, K q → F₂ q → ((r.s (m' + 1)).view (arch lib Call Spawn) i).get? q =
        ((r.s m).view (arch lib Call Spawn) i).get? q) ∧
      ∀ q, (∀ d d', R d d' → (d.get? q).isSome → (d'.get? q).isSome) → (∀ g, Lg g → ¬ Call.own g q) → F₂ q →
        (((r.s m).view (arch lib Call Spawn) i).get? q).isSome →
        (((r.s (m' + 1)).view (arch lib Call Spawn) i).get? q).isSome := by
  obtain ⟨⟨⟨hn, hq, t, ht, htb, hr, hat⟩, hfr, ha⟩, hrd⟩ := hp
  have hk2 : Lift.KeepOn r i F₂ R m m (m + (M - m)) := by
    rw [show m + (M - m) = M by omega]
    exact DrainWalk.keepOn_restart r i n hF (hkeep.mono hn (Nat.le_refl _)) hq
  have hnr2 : Lift.NoReadOn r i F₂ W m m (m + (M - m)) := by
    rw [show m + (M - m) = M by omega]
    exact DrainWalk.noReadOn_restart r i n hF hnr hq
  rcases Lift.step_upto hsys hsp r i htr m n hgm hs.1 (M - m) m t (Nat.le_refl _) hfr
      DrainWalk.quiet_nil ht htb hr hat hk2 hnr2 with
    ⟨hte, hate, hqM, haM, hrM, -⟩ |
      ⟨m', hm', hm'M, hIS, hno', hq1, ha1, hr1, -, hatm, l, m₁, hl, -, hm₁, hag₁, heq₁⟩
  · rw [show m + (M - m) = M by omega] at hte hate hqM haM hrM
    exact .inl ⟨⟨DrainWalk.quiet_restart r i n hF hq hqM, ha.trans haM, t, hte, hr, fun hb ↦
        (Lift.can_step hsys hsp hte htb hr hate (hgm M hmM) (DrainWalk.stepA_anti hF hs.1).1).1 (.inl hb)⟩,
      hrd.trans hrM, t, hte, by rw [at_pc hate]; exact hs.2⟩
  -- the call kept `F₂` outside the library's bytes
  have h1 : ∀ q, F₂ q → ¬ Call.own (r.s (m' + 1)).lib q → ((r.s (m' + 1)).view (arch lib Call Spawn) i).get? q =
      ((r.s m').view (arch lib Call Spawn) i).get? q := fun q hqF ho ↦
    (hq1 m' hm' (by omega) hIS).1 q ⟨hqF, ho⟩
  -- the others kept `R` from `m` up to `m'`
  have hc : m < m' → R ((r.s m).view (arch lib Call Spawn) i) ((r.s m').view (arch lib Call Spawn) i) := fun hlt ↦ by
    have hc := Lift.keep_chain htr (Lift.KeepOn.mono (b' := m') hk2 (Nat.le_refl _) (by omega))
      (Lift.Quiet.mono (c := m') hq1 (by omega)) (Nat.le_refl m)
      (m' - m - 1) (by omega) fun j h1 h2 ↦ hno' j h1 (by omega)
    rwa [show m + (m' - m - 1) + 1 = m' by omega] at hc
  refine .inr ⟨m', ⟨m₁, l.pc⟩, hm', by omega, hm₁,
    ⟨⟨⟨by omega, DrainWalk.quiet_restart r i n hF hq hq1, _, hl, htb, hr, Lift.at_end hag₁ heq₁⟩,
      Lift.Fresh.step (by omega) hIS, ha.trans ha1⟩, hrd.trans hr1⟩, hq1, fun q hqK hqF ↦ ?_,
    fun q hmR hnoq hqF hm ↦ ?_⟩
  · rw [h1 q hqF (hno _ (hgm _ (by omega)) q hqK)]
    rcases Nat.eq_or_lt_of_le hm' with rfl | hlt
    · rfl
    · exact hK _ _ (hc hlt) q hqK
  · rw [h1 q hqF (hnoq _ (hgm _ (by omega)))]
    rcases Nat.eq_or_lt_of_le hm' with rfl | hlt
    · exact hm
    · exact hmR _ _ (hc hlt) hm

include hsys hsp hg in
/-- **A walk on a frame of the thread's stack, up to `M`** (`spos_upto` of `eventually_stepP_ok`): a walk whose steps
read and write only the `len` bytes at `b`, in the thread's stack (none of `F`), each at a place of `Ok₀` (`FAcc`,
`HAcc`, `OAcc`'s frame), from a position of the start reading within `StartRd`: the start runs at `M` from a place of
`Ok`, or it reached the walk's end at a fresh moment up to `M`. -/
theorem frame_upto {L : PoolLayout} {box tp dp p wp np : BitVec 64} {nl num : Nat}
    (hlib : LibOffProg lib)
    (hy : StartHyp Call Lg R tp (StartKeptB L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    {M : Nat} (hkeep : Lift.KeepOn r i F R n n M) {b : BitVec 64} {len : Nat}
    (hst : ∀ q, InRange b len q → StkOf L i q) (hF : ∀ q, F q → ¬ InRange b len q)
    (hD : ∀ q, InRange b len q → ¬ InRange (addrOf dtorsKeyLabel) 8 q) {Ok₀ Ok : Int64 → Prop}
    (hprog : ∀ pc, Ok₀ pc → ProgPc pc)
    (hok : ∀ pc, Ok₀ pc → Ok pc) {Q : MachineState → Prop} {s : MachineState} {m : Nat}
    (h : Eventually (fun s P ↦ Sym.step1Acc (InRange b len) (InRange b len) Host.exe s P ∧ Ok₀ s.pc) Q s)
    (hp : SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s m) (hmM : m ≤ M) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) Ok M ∨
      ∃ m' s', m ≤ m' ∧ m' ≤ M ∧ Q s' ∧ SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s' m' :=
  spos_upto hsys hsp r i n hg hy.trans hkeep
    (Lift.eventually_rel (fun _ _ h ↦ h.mono (fun _ h ↦ h) (fun _ h ↦ h) (fun q h ↦ stk_rd (hst q h))
        (fun _ h ↦ h))
      (eventually_stepP_ok (W' := fun _ ↦ False) (wl := (List.range (2 ^ 64)).map (BitVec.ofNat 64)) hlib hprog hy
        (fun q hq ↦ .inl (hst q (hq.elim id id))) (fun q hq ↦ .inl (hst q hq)) (.apart hD)
        (fun q _ ↦ List.mem_map.2 ⟨q.toNat, List.mem_range.2 q.isLt, by simp⟩) hF hok h))
    hp hmM Lift.noReadOn_none

/-- **Bytes that `R` keeps and thread `i`'s steps keep stay on its view** over a span: from `m` up to `b`, the others
keep `R` (`KeepOn`) and thread `i`'s steps keep `F₂` (`Quiet`); a byte of `K` (which `R` keeps) and of `F₂`, never the
library's, is on the view at `m + e` as at `m`. -/
theorem kept_span {F₂ K : BitVec 64 → Prop} (hK : ∀ d d', R d d' → ∀ q, K q → d'.get? q = d.get? q)
    (hno : ∀ j q, K q → ¬ Call.own (r.s (j + 1)).lib q) {m b : Nat} (hk : Lift.KeepOn r i F₂ R m m b)
    (hq : Lift.Quiet r i F₂ m b) :
    ∀ e, m + e ≤ b → ∀ q, K q → F₂ q →
      ((r.s (m + e)).view (arch lib Call Spawn) i).get? q = ((r.s m).view (arch lib Call Spawn) i).get? q
  | 0, _, _, _, _ => rfl
  | e + 1, hb, q, hqK, hqF => by
    rw [← kept_span hK hno hk hq e (by omega) q hqK hqF, show m + (e + 1) = m + e + 1 by omega]
    by_cases hIS : Lift.IS r i (m + e)
    · exact (hq (m + e) (by omega) (by omega) hIS).1 q ⟨hqF, hno _ q hqK⟩
    · exact hK _ _ (hk (m + e) (by omega) (by omega) hIS (hq.mono (by omega))) q hqK

include hsys hsp hg in
/-- **A run of the start up to `M`, keeping more** (`spos_upto` whose steps keep `F₂ ⊇ F`): it runs at `M` from a
place of `Ok`, or it reached the run's end at a fresh moment `m'` up to `M`, its steps from `m` keeping `F₂`, where
every byte of `K` (which `R` keeps, never the library's) and of `F₂` is on the view as at `m`. -/
theorem spos_keep (htr : ∀ a b c, R a b → R b c → R a c) {M : Nat} (hkeep : Lift.KeepOn r i F R n n M)
    {F₂ K W Rd : BitVec 64 → Prop} (hF : ∀ q, F q → F₂ q)
    (hK : ∀ d d', R d d' → ∀ q, K q → d'.get? q = d.get? q) (hno : ∀ g, Lg g → ∀ q, K q → ¬ Call.own g q)
    {Ok : Int64 → Prop} {Q : MachineState → Prop} {s : MachineState} {m : Nat}
    (h : Eventually (StepP lib Call Spawn tb F₂ W Rd R Lg Ok) Q s) (hp : SPos r i n tb F Rd R s m) (hmM : m ≤ M)
    (hnr : Lift.NoReadOn r i F W n m M) :
    RunsOk r i n F Rd Ok M ∨ ∃ m' s', m ≤ m' ∧ m' ≤ M ∧ Q s' ∧ SPos r i n tb F Rd R s' m' ∧
      Lift.Quiet r i F₂ m m' ∧ ∀ q, K q → F₂ q → ((r.s m').view (arch lib Call Spawn) i).get? q =
        ((r.s m).view (arch lib Call Spawn) i).get? q := by
  obtain ⟨⟨⟨hn, hq, t, ht, htb, hr, hat⟩, hfr, ha⟩, hrd⟩ := hp
  have hk2 : Lift.KeepOn r i F₂ R m m M :=
    DrainWalk.keepOn_restart r i n hF (hkeep.mono hn (Nat.le_refl _)) hq
  have hnr2 : Lift.NoReadOn r i F₂ W m m M := DrainWalk.noReadOn_restart r i n hF hnr hq
  obtain ⟨k, hk, hkM, hqk, hak, hrk, t', s', ht', htb', hr', hat', ⟨hQ, hfk⟩ | ⟨rfl, hok, mid, hs⟩⟩ :=
    run_upto_pc hsys hsp r i htr m n (fun k _ ↦ hg k) h M m t (Nat.le_refl _) hmM hfr DrainWalk.quiet_nil ht htb hr
      hat hk2 hnr2
  · refine .inr ⟨k, s', hk, hkM, hQ, ⟨⟨⟨by omega, DrainWalk.quiet_restart r i n hF hq hqk, t', ht', htb', hr', hat'⟩,
      hfk, ha.trans hak⟩, hrd.trans hrk⟩, hqk, fun q hqK hqF ↦ ?_⟩
    have hs := kept_span r i hK (fun j q hq ↦ hno _ (hg _) q hq) (hk2.mono (Nat.le_refl _) hkM) hqk (k - m)
      (by omega) q hqK hqF
    rwa [show m + (k - m) = k by omega] at hs
  · exact .inl ⟨DrainWalk.runs_of hsys hsp r i n hg (DrainWalk.quiet_restart r i n hF hq hqk) (ha.trans hak) ht'
      htb' hr' hat' (DrainWalk.stepA_anti hF hs), hrd.trans hrk, t', ht', by rw [at_pc hat']; exact hok⟩

include hsys hsp hg in
/-- **A frame walk up to `M`, the kept bytes outside the frame carried** (`frame_upto` by `spos_keep`): at the walk's
end, every byte of `StartKeptB` outside the frame is on the view as at its start, and the walk's steps kept every byte
outside the frame (`Quiet`: the count's word among them, for `count_keep`). -/
theorem frame_keep {L : PoolLayout} {box tp dp p wp np : BitVec 64} {nl num : Nat}
    (hlib : LibOffProg lib)
    (hy : StartHyp Call Lg R tp (StartKeptB L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    {M : Nat} (hkeep : Lift.KeepOn r i F R n n M) {b : BitVec 64} {len : Nat}
    (hst : ∀ q, InRange b len q → StkOf L i q) (hF : ∀ q, F q → ¬ InRange b len q)
    (hD : ∀ q, InRange b len q → ¬ InRange (addrOf dtorsKeyLabel) 8 q) {Ok₀ Ok : Int64 → Prop}
    (hprog : ∀ pc, Ok₀ pc → ProgPc pc)
    (hok : ∀ pc, Ok₀ pc → Ok pc) {Q : MachineState → Prop} {s : MachineState} {m : Nat}
    (h : Eventually (fun s P ↦ Sym.step1Acc (InRange b len) (InRange b len) Host.exe s P ∧ Ok₀ s.pc) Q s)
    (hp : SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s m) (hmM : m ≤ M) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) Ok M ∨
      ∃ m' s', m ≤ m' ∧ m' ≤ M ∧ Q s' ∧ SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s' m' ∧
        Lift.Quiet r i (fun q ↦ F q ∨ ¬ InRange b len q) m m' ∧
        ∀ q, StartKeptB L i box tp dp p wp np nl num q → ¬ InRange b len q →
          ((r.s m').view (arch lib Call Spawn) i).get? q = ((r.s m).view (arch lib Call Spawn) i).get? q := by
  have hr := spos_keep hsys hsp r i n hg hy.trans hkeep
    (F₂ := fun q ↦ F q ∨ ¬ InRange b len q) (fun _ h ↦ .inl h)
    hy.keep (fun g hg q hq ↦ hy.not_own hg hq)
    (Lift.eventually_rel (fun _ _ h ↦ h.mono (fun _ h ↦ h) (fun _ h ↦ h) (fun q h ↦ stk_rd (hst q h))
        (fun _ h ↦ h))
      (eventually_stepP_ok (W' := fun _ ↦ False) (wl := (List.range (2 ^ 64)).map (BitVec.ofNat 64)) hlib hprog hy
        (fun q hq ↦ .inl (hst q (hq.elim id id))) (fun q hq ↦ .inl (hst q hq)) (.apart hD)
        (fun q _ ↦ List.mem_map.2 ⟨q.toNat, List.mem_range.2 q.isLt, by simp⟩)
        (fun q hq ↦ hq.elim (hF q) id) hok h))
    hp hmM Lift.noReadOn_none
  exact hr.imp_right fun ⟨m', s', h1, h2, h3, h4, h5, h6⟩ ↦
    ⟨m', s', h1, h2, h3, h4, h5, fun q hq hb ↦ h6 q hq (.inr hb)⟩

/-- **The handle's count along the start** (`CountOn`): from `a` to `a + e`, the count on thread `i`'s view is its own
`v` references plus the others' `o`, as long as thread `i`'s steps keep the count's 8 bytes (`F₂`, none of them the
library's): the others' moves change it by their change of `o` (`CountOn`), thread `i`'s own steps leave both. The
count's own steps (`lock incq`/`lock decq`) are taken apart, by `rmw_mem`. -/
theorem count_keep {tp : BitVec 64} {o : Nat → Nat} {M : Nat} (hc : CountOn r i F tp o n M)
    {F₂ : BitVec 64 → Prop} (hF₂ : ∀ q, InRange tp 8 q → F₂ q)
    (hown : ∀ k q, InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q) {a : Nat} (hna : n ≤ a) (v : Nat)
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
        ⟨hF₂ _ (LibcWitness.inRange_ofNat hx (by decide)), hown _ _ (LibcWitness.inRange_ofNat hx (by decide))⟩
    · exact hk.2.2 hIS v ih'

include hg in
/-- **std's `DTORS` key, once set, stays set on the view** from `a` to `a + e`, as long as thread `i`'s steps keep
its 8 bytes (`F₂`): the others keep a set key (`StartHyp.dtors`, through `KeepOn`), and thread `i`'s own steps leave
the bytes, none of them the library's (`StartHyp.not_own_mapped`). -/
theorem dtors_keep {tp : BitVec 64} {K W : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp K W) {M : Nat}
    (hkeep : Lift.KeepOn r i F R n n M) {F₂ : BitVec 64 → Prop}
    (hF₂ : ∀ q, InRange (addrOf dtorsKeyLabel) 8 q → F₂ q) {a : Nat} (hna : n ≤ a)
    (h : ¬ WordAt ((r.s a).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) :
    ∀ e, a + e ≤ M → Lift.Quiet r i F n (a + e) → Lift.Quiet r i F₂ a (a + e) →
      ¬ WordAt ((r.s (a + e)).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 := by
  intro e
  induction e with
  | zero => exact fun _ _ _ ↦ h
  | succ e ih =>
    intro hM hq hq₂
    have ih' := ih (by omega) (hq.mono (by omega)) (hq₂.mono (by omega))
    rw [show a + (e + 1) = a + e + 1 by omega]
    by_cases hIS : Lift.IS r i (a + e)
    · exact fun hw ↦ ih' (DrainWalk.wordAt_tr hw fun x hx ↦ ((hq₂ (a + e) (by omega) (by omega) hIS).1 _
        ⟨hF₂ _ (LibcWitness.inRange_ofNat hx (by decide)),
          hy.not_own_mapped (hg _) (.inl (LibcWitness.inRange_ofNat hx (by decide)))⟩).symm)
    · exact hy.dtors _ _ (hkeep (a + e) (by omega) (by omega) hIS (hq.mono (by omega))) ih'

include hsys hsp hg in
/-- **The count's `lock` step in the run, up to `M`** (`RmwStep` of `code` at `j`, the count's word at `a`, `rb` less
`po`; `step_upto` with `rmw_mem` and `count_keep`): thread `i`, standing at the step at the fresh moment `m` with the
count on its view its own `x` references plus the others' `o m`, runs at `M` from a place of `Ok`, or took the step
at some `m' < M`. Then it stands at the step's end (`mid`) at `m' + 1`; the memory `d` the step found (its view,
the store buffer being empty) held `x + o m'` in the word, the word on its view after is `v`'s value on `d`, the
others' references did not change at the step, the flags are the step's on `d`, and no other byte changed. -/
theorem rmw_upto (hlib : LibOffProg lib)
    (htr : ∀ a b c, R a b → R b c → R a c) {M : Nat} (hkeep : Lift.KeepOn r i F R n n M) {code : List Directive}
    {k j : Nat} {rb : Reg64} {po : Int} {v : Sym} (hp : Placed code k) {as ow op e}
    (hc : code[j]? = some (.instr (.regular as ow (.lock op e)))) (hrs : RmwStep code j rb po v) {a : BitVec 64}
    {W Rd : BitVec 64 → Prop} {Ok : Int64 → Prop} {s : MachineState} {mid : MachineState → Prop}
    (hs : StepP lib Call Spawn tb F W Rd R Lg Ok s mid) (hpc : s.pc = Host.addrOf (k + j))
    (hb : reg s.data rb = a + BitVec.ofInt 64 po) (hnw : NoWrap a 8) (hmapR : ∀ d, R s.data.dmem d → Mapped d a 8)
    {m : Nat} (hps : SPos r i n tb F Rd R s m) (hmM : m ≤ M) (hnr : Lift.NoReadOn r i F W n m M) {o : Nat → Nat}
    (hcnt : CountOn r i F a o n M) (hown : ∀ k q, InRange a 8 q → ¬ Call.own (r.s (k + 1)).lib q) {x : Nat}
    (hx : WordAt ((r.s m).view (arch lib Call Spawn) i) a 8 (x + o m)) :
    RunsOk r i n F Rd Ok M ∨ ∃ m' s', m ≤ m' ∧ m' < M ∧ mid s' ∧ SPos r i n tb F Rd R s' (m' + 1) ∧
      o (m' + 1) = o m' ∧ ∃ d : DataMem, WordAt d a 8 (x + o m') ∧
      WordAt ((r.s (m' + 1)).view (arch lib Call Spawn) i) a 8
        (v.eval (envF a 8 { s.data with dmem := d } 0)).toNat ∧
      Sym.FlagsOk (envF a 8 { s.data with dmem := d } 0) (nextOf code j (rmwAt rb po)).flags s'.data.status ∧
      SameOutside d ((r.s (m' + 1)).view (arch lib Call Spawn) i) (InRange a 8) := by
  obtain ⟨⟨⟨hn, hq, t, ht, htb, hr, hat⟩, hfr, ha⟩, hrd⟩ := hps
  have hk' : Lift.KeepOn r i F R n m (m + (M - m)) := by
    rw [show m + (M - m) = M by omega]; exact hkeep.mono hn (Nat.le_refl _)
  have hnr' : Lift.NoReadOn r i F W n m (m + (M - m)) := by rw [show m + (M - m) = M by omega]; exact hnr
  rcases Lift.step_upto hsys hsp r i htr n n (fun k _ ↦ hg k) hs.1 (M - m) m t hn hfr hq ht htb hr hat hk' hnr' with
    ⟨hte, hate, hqM, haM, hrM, -⟩ |
      ⟨m', hm', hm'M, hIS, hno', hq1, ha1, hr1, htm, hatm, l, m₁, hl, -, hm₁, hag₁, heq₁⟩
  · rw [show m + (M - m) = M by omega] at hte hate hqM haM hrM
    exact .inl ⟨DrainWalk.runs_of hsys hsp r i n hg hqM (ha.trans haM) hte htb hr hate hs.1, hrd.trans hrM, t, hte,
      by rw [at_pc hate]; exact hs.2⟩
  -- the count before the step: the others' moves only, over the wait
  have hxm : WordAt ((r.s m').view (arch lib Call Spawn) i) a 8 (x + o m') := by
    have h := count_keep r i n hcnt (F₂ := InRange a 8) (fun _ h ↦ h) hown hn x hx (m' - m) (by omega)
      (hq1.mono (by omega)) fun j h1 h2 hj ↦ absurd hj (hno' j h1 (by omega))
    rwa [show m + (m' - m) = m' by omega] at h
  -- the step itself, on memory
  have hregs : ∀ g, reg t.st.data g = reg s.data g := fun g ↦ by
    have h := congrArg (fun st : MachineState ↦ reg st.data g) hatm.1
    exact h
  obtain ⟨hb0, hb1, l', hl', -, -, hfl, hw, hso⟩ := rmw_mem hsys hsp hlib hp hc hrs hIS.2 htm hr
    ((at_pc hatm).trans hpc) ((hregs rb).trans hb) (hmapR _ hatm.2) hnw
  obtain rfl : l = l' := congrArg Thr.st (Option.some.inj (hl.symm.trans hl'))
  have hv0 : (r.s m').view (arch lib Call Spawn) i = (r.s m').mem := by simp [Sys.view, Arch.view, hb0]
  have hv1 : (r.s (m' + 1)).view (arch lib Call Spawn) i = (r.s (m' + 1)).mem := by
    simp [Sys.view, Arch.view, hb1]
  have hde : { t.st.data with dmem := (r.s m').mem } = { s.data with dmem := (r.s m').mem } := by
    have := congrArg (fun st : MachineState ↦ st.data) hatm.1
    rwa [hv0] at this
  rw [hde] at hw hfl
  refine .inr ⟨m', ⟨m₁, l.pc⟩, hm', by omega, hm₁,
    ⟨⟨⟨by omega, hq1, _, hl, htb, hr, Lift.at_end hag₁ heq₁⟩, Lift.Fresh.step (by omega) hIS, ha.trans ha1⟩,
      hrd.trans hr1⟩, ((hcnt m' (by omega) (by omega) (hq1.mono (by omega))).2.1 hIS), (r.s m').mem,
    by rw [← hv0]; exact hxm, by rw [hv1]; exact hw, ?_, by rw [hv1]; exact hso⟩
  have hst := congrArg MachineData.status heq₁
  simp only at hst
  show Sym.FlagsOk _ _ m₁.status
  rw [← hst]
  exact hfl

end

end ProverAsm.Threads.Start
