import ProverX64V3Clmul.Runtime.Threads.Inv.Upto
import ProverX64V3Clmul.Runtime.Threads.Pool.Live

/-!
# WINDOW from the invariant: up to thread 0's first arrival at `out`

For a site whose x86 instance meets `X64Inst` and `WinInst` (the invariant at `S0` with the claims' sequential facts
published at thread 0's view there, `AtomFacts`, `LibFacts`, progress and `out`'s facts at the invariant's
states), in every run from `S0`:

- `win_safe`: each state reached before a stop or `out` is the invariant's, so a running thread with an empty
  buffer steps or stands at a stop or at `out`;
- `win_upto`: each move before `out` and before the first stop meets `Atomic` and `LibOff`;
- `win_atOut`, `win_avoid`: at the first arrival at `out` thread 0 is in `I`, the wait over, `Post` of its view;
  up to then at no place of `A`;
- `win_live`: in a fair run thread 0 reaches `out` or a thread ends the process.
-/

namespace ProverAsm.Threads.Inv

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.Pool ProverAsm.Threads.Site ProverAsm.Threads.DrainWalk ProverAsm.Threads.Start

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

local notation "A" => arch lib Call Spawn

variable (lib Call Spawn) in
/-- **The x86 instance's facts for WINDOW at a site's state `S0`**, beside `X64Inst`: the claims' sequential facts
(`Prog`, `Post`) for thread 0's view at `S0` (`claims`), the invariant at `S0` (`inv0`); what `Atomic` and `LibOff`
ask of the steps (`atom`, `Lg`, `libf`, `lg0`); at each state of the invariant, a running thread with an empty buffer
steps, ends the process or is thread 0 at `out` (`safe`), a woken one returns from its futex wait (`woke`), thread 0
at the place `out` is at the phase `out` (`outPh`), and there, with every claim's `Post`, in `I`, the wait over, `Post`
of its view (`atOut`); and no thread at a phase stands at a place of `A` (`avoid`). After `out` (`After.lean`): a
state of `Lg` is in order and owns no byte of `IdleW L` (`lgIdle`); a free worker's move from a state in order that
owns none keeps that (`keepIdle`: the allocator keeps live blocks, `AllocCalls`, and the pool's blocks are live), and
its steps off the library there touch no byte the library owns (`freeOff`); no byte a free worker may write is one of
the read-only words only the threads' code reads, and none of those is the entry word's (`ro`); the moves keep the
live blocks `Bk` (the allocator's, `AllocCalls`' `B`) but those the claimer holds (`live`, for
`Gen.others_keep_live`). A worker still in its start (the site's start predicate `St`, `start_move`'s prefix) is
owed its own facts, the `st*` fields (HANDOFF 4l (b)). -/
structure WinInst (L : PoolLayout) (S0 : Sys MachineState DataMem Ent G) (out : Int64) (I : MachineState → Prop)
    (Post : DataMem → Prop) (As : List Int64) (C : Gen.Cls MachineState) (P : Gen.Site)
    (Prog : Nat → BitVec 64 → MachineState → MachineState → DataMem → (BitVec 64 → Prop) → Prop → Prop)
    (PostC : Nat → DataMem → Prop) (Lg : G → Prop) (Bk : G → BitVec 64 → Nat → Prop)
    (St : Nat → (Nat → BitVec 64 → Prop) → Sys MachineState DataMem Ent G → Prop) : Prop where
  claims : Gen.Claims A x64Rd C P (S0.view A 0) Prog PostC Lg Call.own
  inv0 : Gen.Inv A x64Rd C P (S0.view A 0) Prog PostC Call.own St S0
  /-- A start's moves, before `out` (`Gen.Starts`) and after it (`Gen.StartsW`). -/
  starts : Gen.Starts A x64Rd C P (S0.view A 0) Prog PostC Call.own St Lg
  startsW : Gen.StartsW A x64Rd C P St
  /-- A start's moves are atomic and off the library. -/
  stAtom : ∀ r : Run A, r.s 0 = S0 → ∀ i k H, St i H (r.s k) → AtomicAt lib Call Spawn r i k
  stOff : ∀ r : Run A, r.s 0 = S0 → ∀ i k H, St i H (r.s k) → LibOffAt lib Call Spawn r i k
  /-- What a start reads is no other thread's private byte, no claim's output, held by no other thread. -/
  stReads : ∀ (S : Sys MachineState DataMem Ent G) H w t g q, St w H S → S.thr w = some t →
    Reads lib Call t.tb g t.st (S.view A w) q →
    (∀ tb', tb' ≠ t.tb → ¬ C.pv tb' q) ∧ (∀ c, P.Cl c → ¬ P.wr c q) ∧ ∀ k < P.T, k ≠ w → ¬ H k q
  /-- After `out`, a start running with an empty buffer steps or stops. -/
  stSafe : ∀ (S : Sys MachineState DataMem Ent G) i t H, St i H S → S.thr i = some t → t.mode = .run →
    S.buf i = [] → (∃ S', Step A i S S') ∨ EndStop lib t.st ∨ PanicStop lib t.st
  /-- A start's move gives the library no byte of `IdleW L` nor the array's pointer and length. -/
  stIdle : ∀ (S S' : Sys MachineState DataMem Ent G) i H, St i H S → Step A i S S' → Call.ok S.lib →
    NoOwn Call (IdleW L) S.lib → NoOwn Call (InRange (L.p + BitVec.ofNat 64 poolWorkers) 16) S.lib →
    NoOwn Call (IdleW L) S'.lib ∧ NoOwn Call (InRange (L.p + BitVec.ofNat 64 poolWorkers) 16) S'.lib
  /-- A start keeps off thread 0's bytes and off those it reads between dispatches (`IdleRo`): `KeepMine`'s
  clauses at it. -/
  stMine : ∀ r : Run A, r.s 0 = S0 → ∀ M : BitVec 64 → Prop,
    (M = (fun q ↦ InRange L.p 8 q ∨ InRange (L.p + BitVec.ofNat 64 poolEntry) 8 q ∨ ThreadRo q) ∨
      ∃ H n k', M = X64.Mine L (Held lib Call Spawn r H n k')) → ∀ k i H', i ≠ 0 → St i H' (r.s k) →
    (∀ e ∈ ((r.s k).buf i).flatten, ∀ x ∈ e.bytes, ¬ M x.1) ∧
    (r.who k = i → Step A i (r.s k) (r.s (k + 1)) →
      (∀ q, M q → ¬ Call.own (r.s (k + 1)).lib q → ((r.s (k + 1)).view A i).get? q = ((r.s k).view A i).get? q) ∧
      ∀ e ∈ ((r.s (k + 1)).buf i).flatten, e ∈ ((r.s k).buf i).flatten ∨ ∀ y ∈ e.bytes, ¬ M y.1)
  /-- In a fair run every start ends for good (to find: the start's walks reach `StartEnd` or a stop in a bounded
  number of its own steps, HANDOFF 4l). -/
  stEnds : ∀ r : Run A, r.s 0 = S0 → r.Fair → ∀ i, i < P.T → ∀ n, ∃ m, n ≤ m ∧ ∀ d H, ¬ St i H (r.s (m + d))
  atom : AtomFacts lib Call C P Prog
  libf : LibFacts lib Call C Prog Lg
  lg0 : Lg S0.lib
  lgIdle : ∀ g, Lg g → Call.ok g ∧ NoOwn Call (IdleW L) g
  keepIdle : ∀ (tb : BitVec 64) (g : G) (s : MachineState) (m : DataMem) (g' : G) (l : MachineState) (es : List Ent)
    (p : Gen.Ph), C.ph s = some p → p.free → Call.ok g → NoOwn Call (IdleW L) g → Moves A tb g (s, m) g' (l, es) →
    NoOwn Call (IdleW L) g'
  /-- A free worker's move gives the library none of the array's pointer and length. -/
  keepArr : ∀ (tb : BitVec 64) (g : G) (s : MachineState) (m : DataMem) (g' : G) (l : MachineState) (es : List Ent)
    (p : Gen.Ph), C.ph s = some p → p.free → Call.ok g →
    NoOwn Call (InRange (L.p + BitVec.ofNat 64 poolWorkers) 16) g → Moves A tb g (s, m) g' (l, es) →
    NoOwn Call (InRange (L.p + BitVec.ofNat 64 poolWorkers) 16) g'
  /-- A free worker's step off the library, at a view agreeing with its state (`SmAg`) and with the read-only
  values (`RoAg`), the library in order owning no byte of `IdleW L` nor the array's pointer and length, touches no
  byte the library owns. -/
  freeOff : ∀ (tb : BitVec 64) (g : G) (s : MachineState) (m : DataMem) (p : Gen.Ph), Call.ok g →
    NoOwn Call (IdleW L) g → NoOwn Call (InRange (L.p + BitVec.ofNat 64 poolWorkers) 16) g →
    C.ph s = some p → p.free → Gen.SmAg x64Rd C tb m s → Gen.RoAg x64Rd C (C.roOf p) m → ¬ lib s.pc →
    stepS Host.exe (view s m) fun _ rs ws ↦ ∀ sp ∈ rs ++ ws, ∀ a ∈ addrs sp, ¬ Call.own g a
  ro : (∀ tb x, C.own tb x → ¬ ThreadRo x) ∧ ∀ x, ThreadRo x → ¬ Gen.In8 P.ent x
  safe : ∀ S, Gen.Inv A x64Rd C P (S0.view A 0) Prog PostC Call.own St S → ∀ i t, S.thr i = some t → t.mode = .run →
    S.buf i = [] → (∃ S', Step A i S S') ∨ EndStop lib t.st ∨ C.ph t.st = some .out
  woke : ∀ S, Gen.Inv A x64Rd C P (S0.view A 0) Prog PostC Call.own St S → ∀ i t, S.thr i = some t →
    t.mode = .woken → ∃ S', Step A i S S'
  outPh : ∀ S t, Gen.Inv A x64Rd C P (S0.view A 0) Prog PostC Call.own St S → S.thr 0 = some t → t.st.pc = out →
    C.ph t.st = some .out
  atOut : ∀ S t, Gen.Inv A x64Rd C P (S0.view A 0) Prog PostC Call.own St S → S.thr 0 = some t →
    C.ph t.st = some .out →
    (∀ c, P.Cl c → PostC c (S.view A 0)) →
    I (view t.st (S.view A 0)) ∧ (∃ j < entryClosed, Waited L.p j (S.view A 0)) ∧ Post (S.view A 0)
  avoid : ∀ l p, C.ph l = some p → l.pc ∉ As
  /-- No state of a claim stands at a place of `As`. -/
  avoidC : ∀ c tb k s m H fl, Prog c tb k s m H fl → s.pc ∉ As
  /-- A measure falls at each move that stays at a phase (`Gen.Dec`) and at each claim's step but a shared word's
  waiter's (`Gen.DecC`). -/
  dec : ∃ μ, Gen.Dec A x64Rd C P μ ∧ Gen.DecC A x64Rd C P Prog μ
  /-- A move at a phase keeps every live block; a claimer's move every one whose first byte it does not hold
  (owed by `AllocCallIn`'s `others` and the other calls' `LiveKept`). -/
  live : Gen.LiveCls A x64Rd C Prog Lg Bk

end

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {L : PoolLayout} {S0 : Sys MachineState DataMem Ent G} {out : Int64} {I : MachineState → Prop}
  {Post : DataMem → Prop} {As : List Int64} {C : Gen.Cls MachineState} {P : Gen.Site}
  {Prog : Nat → BitVec 64 → MachineState → MachineState → DataMem → (BitVec 64 → Prop) → Prop → Prop} {PostC : Nat → DataMem → Prop} {Lg : G → Prop}
  {Bk : G → BitVec 64 → Nat → Prop} {St : Nat → (Nat → BitVec 64 → Prop) → Sys MachineState DataMem Ent G → Prop}
  (hX : X64Inst lib Call Spawn L C P out Lg)
  (hW : WinInst lib Call Spawn L S0 out I Post As C P Prog PostC Lg Bk St)
  {r : Run (arch lib Call Spawn)} (h0 : r.s 0 = S0)
include hX hW h0

local notation "A" => arch lib Call Spawn

/-- **Before thread 0's first arrival at `out`, the states are the invariant's**, with the library's state in
`Lg`. -/
theorem win_invL {n : Nat} (hn : NotOut lib Call Spawn r out 0 n) :
    ∀ k ≤ n, Gen.Inv A x64Rd C P (S0.view A 0) Prog PostC Call.own St (r.s k) ∧ Lg (r.s k).lib :=
  Gen.inv_upto hX.laws hW.claims hX.ok hX.cls hX.held hW.starts (h0 ▸ hW.inv0) (h0 ▸ hW.lg0)
    fun k hk t ht ho ↦ hn k (Nat.zero_le _) hk t ht (hX.out _ ho)

/-- **Before thread 0's first arrival at `out`, the states are the invariant's.** -/
theorem win_inv {n : Nat} (hn : NotOut lib Call Spawn r out 0 n) :
    ∀ k ≤ n, Gen.Inv A x64Rd C P (S0.view A 0) Prog PostC Call.own St (r.s k) :=
  fun k hk ↦ (win_invL hX hW h0 hn k hk).1

omit h0 in
/-- **`safe`**: a state reached before a stop or `out` is the invariant's. -/
theorem win_safe {S : Sys MachineState DataMem Ent G}
    (hS : ReachPre A (fun l ↦ EndStop lib l ∨ PanicStop lib l ∨ l.pc = out) S0 S) {i : Nat}
    {t : Thr MachineState} (ht : S.thr i = some t) (hr : t.mode = .run) (hb : S.buf i = []) :
    (∃ S', Step A i S S') ∨ EndStop lib t.st ∨ PanicStop lib t.st ∨ t.st.pc = out := by
  have hI := Gen.inv_reachPre hX.laws hW.claims hX.ok hX.cls hX.held hW.starts
    (Stp := fun l ↦ EndStop lib l ∨ PanicStop lib l)
    hW.inv0 hW.lg0 (Gen.reachPre_mono (fun l h ↦ by
      rcases h with (h | h) | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (hX.out l h))) hS) |>.1
  rcases hW.safe S hI i t ht hr hb with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr (hX.out _ h)))

/-- **`upto`**: each move before `out` and the first stop is atomic and off the library. -/
theorem win_upto (i j : Nat) (hn : NotOut lib Call Spawn r out 0 (j + 1)) :
    AtomicAt lib Call Spawn r i j ∧ LibOffAt lib Call Spawn r i j := by
  have hiv : ∀ m ≤ j, Gen.Inv A x64Rd C P (S0.view A 0) Prog PostC Call.own St (r.s m) ∧ Lg (r.s m).lib :=
    fun m hm ↦ win_invL hX hW h0 hn m (by omega)
  exact ⟨atomicAt_upto hX.laws hX.ok hX.cls hW.claims hX.held hW.starts hW.atom hiv
      (fun m hm t ht ho ↦ hn m (Nat.zero_le _) (by omega) t ht (hX.out _ ho)) (hW.stAtom r h0 i j) hW.stReads,
    libOffAt_of hW.libf (hiv j le_rfl).1 (hiv j le_rfl).2 (hW.stOff r h0 i j)⟩

/-- **`atOut`**: at the first arrival at `out`, thread 0 is in `I`, the wait over, `Post` of its view. -/
theorem win_atOut {n : Nat} {t : Thr MachineState} (hn : NotOut lib Call Spawn r out 0 n)
    (ht : (r.s n).thr 0 = some t) (hpc : t.st.pc = out) :
    I (view t.st ((r.s n).view A 0)) ∧ (∃ j < entryClosed, Waited L.p j ((r.s n).view A 0)) ∧
      Post ((r.s n).view A 0) := by
  have hI := win_inv hX hW h0 hn n le_rfl
  have hph := hW.outPh _ t hI ht hpc
  obtain ⟨-, -, -, -, -, -, -, -, -, hPost⟩ := Gen.inv_out hW.claims hX.laws hI ht hph
  exact hW.atOut _ t hI ht hph hPost

/-- **`avoid`**: up to the first arrival at `out`, thread 0 is at no place of `As`. -/
theorem win_avoid {k : Nat} {t : Thr MachineState} (hn : NotOut lib Call Spawn r out 0 k)
    (ht : (r.s k).thr 0 = some t) : t.st.pc ∉ As := by
  obtain ⟨Hb, fl, ls, ms, ps, jc, hthr, -, hph, hms, hbody, -⟩ := win_inv hX hW h0 hn k le_rfl
  rcases Gen.thr_cases hthr hph hms hbody (Gen.thr_ls hthr ht).1 ht with ⟨c, -, -, hprog⟩ | hs | ⟨-, hp, -⟩
  · exact hW.avoidC _ _ _ _ _ _ _ hprog
  · exact absurd rfl (Gen.start_ne0 hbody hs)
  · exact hW.avoid _ _ hp

/-- **`live`**: in a fair run thread 0 reaches `out` or a thread ends the process. -/
theorem win_live (hT : 0 < P.T) (hf : r.Fair) :
    ∃ n, (∃ t, (r.s n).thr 0 = some t ∧ t.st.pc = out) ∨ ∃ i t, (r.s n).thr i = some t ∧ EndStop lib t.st := by
  obtain ⟨μ, hdec, hdc⟩ := hW.dec
  obtain ⟨n, h | ⟨i, t, ht, h | h⟩⟩ := Gen.live_out hX.laws hW.claims hX.ok hX.cls hX.held hW.starts hdec hdc
    hX.sleep hT (Stp := fun l ↦ EndStop lib l ∨ C.ph l = some .out)
    (fun S hI i t ht hr hb ↦ (hW.safe S hI i t ht hr hb).imp_right id) hW.woke hf (h0 ▸ hW.inv0) (h0 ▸ hW.lg0)
    (hW.stEnds r h0 hf)
  · obtain ⟨t, ht, ho⟩ := h
    exact ⟨n, .inl ⟨t, ht, hX.out _ ho⟩⟩
  · exact ⟨n, .inr ⟨i, t, ht, h⟩⟩
  · by_cases hm : ∃ m ≤ n, ∃ t, (r.s m).thr 0 = some t ∧ t.st.pc = out
    · obtain ⟨m, -, hm⟩ := hm
      exact ⟨m, .inl hm⟩
    · have hn : NotOut lib Call Spawn r out 0 (n + 1) := fun m _ hm' t ht ho ↦ hm ⟨m, by omega, t, ht, ho⟩
      have hI := win_inv hX hW h0 hn n (by omega)
      by_cases hi0 : i = 0
      · subst hi0; exact absurd ⟨n, le_rfl, t, ht, hX.out _ h⟩ hm
      · exact absurd h (Gen.inv_no_out hW.claims hW.starts hI hi0 ht)

end

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

omit [Host] in
/-- **A spawn keeps the library in order** (`SpawnOk`'s last clause): `Pool.ok_run`'s `hsp`, so `Call.ok`
holds along every run from a state where it holds. -/
theorem spawn_ok {rt : Runtime} {L : PoolLayout} (hSO : SpawnOk Call Spawn rt L) :
    ∀ tb g st g' st' o, Spawn tb g st g' st' o → Call.ok g → Call.ok g' :=
  fun tb g st g' st' o hs ↦ (hSO tb g st g' st' o hs).2.2

/-- **The library is in order along every run** from a state where it is (`Pool.ok_run`, spawns by `spawn_ok`). -/
theorem ok_along {rt : Runtime} {L : PoolLayout} (hSO : SpawnOk Call Spawn rt L) (r : Run (arch lib Call Spawn))
    (h0 : Call.ok (r.s 0).lib) : ∀ m, Call.ok (r.s m).lib :=
  Pool.ok_run r h0 (spawn_ok hSO)

end

end ProverAsm.Threads.Inv
