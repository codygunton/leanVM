import ProverX64V3Clmul.Runtime.Threads.Pool.ParkL
import ProverX64V3Clmul.Runtime.Threads.Pool.Arrivals

/-!
# The footprint table at the pool's layout, its induction driven (threads, step 2)

`pool_feet` (`Pool/Table.lean`) asks, at each move `M` and from the footprints below `M`, where each worker stands
(`hpos`), what its paths not walked need from the run's start (`hOff`) and from each parking (`hPk`). At the pool's
layout `L` these come from the footprints below `M` themselves and from static premises:

- `hPk` is `offPark_at` at `ParkFeet … M` (`ParkFeet.up`: `ParkFeet` at horizon 0 and the footprints below `M`);
- `hOff` is `offHyp_at` at `ParkFeet … M`; a worker not in its start at moment 0 and not at a walked place with its
  words is on the parking path (`ParkStart0`);
- `hpos` is `wpos_zero` at `M = 0`, and `wpos_at` at `M = m + 1`: each worker's `OffHyp … M M` (`offHyp_at`; for a
  worker in its start at moment 0, its statement up to `m + 1` from `StartIn` with its rely up to `m`,
  `startRl_move` from the footprints below `M`) and `WorkerHyp … M` (`workerHyp_of` with the site's `DrainHyp`).

Each worker `j` of `L`: its loop RSP `sp0 j - 376`, `CURRENT` in its block `(L.tls j).1`, `q56` three times its number
`num j`, `CURRENT` holding its `Thread` `L.record j` plus 16 (`XAtL`); a worker in its start keeps `OffFs`, and its
count is at its `Thread`.

- `pool_feet_at`: the table at `L`, and the workers' joins counted at each horizon (`JoinsUpTo`, `joinsUpTo_of` at
  the workers' premises there, by strong induction: `drain`'s clauses at `M` see the joins below `M`); and at each
  `M` whose moments below lie within the horizon, given no stop before `M`, `GenSite` and `drain`'s clauses at `M`,
  the pool's invariant up to `M` (`PoolAt`) and where each worker stands (`WPos`): the next window's start, also at
  the moment just past the horizon (a window's `out`).
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.DrainWalk ProverAsm.Threads.Start
open ProverAsm.Threads.Lift (IS)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **The array word at a moment below the horizon** (`parkRun_of`'s `arr`): its value at the run's start, no
footprint below the horizon and no library state holding it. -/
theorem ParkFeet.arr {r : Run (arch lib Call Spawn)} {k : Nat} {L : PoolLayout} {rt : Runtime} {i num N : Nat}
    {sp0 : BitVec 64} {Wf : Nat → Nat → BitVec 64 → Prop} (P : ParkFeet Call k r L rt i num N sp0 Wf) {m : Nat}
    (hmN : m ≤ N) (hN : NoStopBefore r L.T m) : WordAt (Vw r i m) (L.p + BitVec.ofNat 64 576) 8 L.wp.toNat :=
  P.harr0.of_agree fun j hj ↦ keeps_run (fun m' hm' ↦ keeps_move_feet P.h0 (thr_some_run r P.hthr0 m')
    (P.hf _ m' (by omega)) (P.hapA _ m' (fun x hx ↦ hN x (by omega)) (by omega)) (P.hlibA m')) m
    (Nat.le_refl _) _ (LibcWitness.inRange_ofNat hj (by decide))

/-- **The footprint table at the pool's layout `L`** (`pool_feet` with `hpos`, `hOff`, `hPk` given), within the
horizon `Hz` (closed downwards, before the first stop; a site takes it up to the next opening). Per worker, with
nothing asked per move:
- `hPF0`: its parking premises at horizon 0 (`ParkFeet`: the layout, the library; `ParkFeet.up` gives them at each
  move from the footprints below it and their apartness, `hapS_of` … `hapCur_of` from the layout `hPA` and thread 0's
  footprint and `drain`'s writes apart from the workers' stacks, the array word, the counts and `CURRENT`: `h0S` …
  `hDU`);
- `hPS0`: not in its start at moment 0 and not at a walked place with its words there, it is on the parking path
  (`ParkStart0`);
- `hDr`, `hlw`: the site's `drain` clauses (`DrainHyp`) at each horizon `M` within `Hz`, from the footprints below
  `M` (`drain`'s rely up to `M` comes from them) and the workers' joins counted below `M` (`JoinsUpTo`: the counter's
  room counts the drains), and the pool's two words off the library (`WordsOff`);
- the workers' reads (`Ro`, thread 0's `R0`): in a start `hRs`, at a walked place `hRw`, on a path not walked `hrd`
  (the start's and the paths not walked' walks do not track reads);
- a worker in its start at moment 0 (`St`, `hS`): `StartIn` keeping `OffFs` with its count at its `Thread`
  `L.record j`, its frame among its kept bytes (`hfK`); its rely from the others' footprints as `pool_feet`'s
  (`hap0`, and `hapW_of` from `hPA`, the box `hKb` and `drain`'s writes apart, `hDw`);
and, at every moment, each worker's frame and generation mapped (`mapF`, `mapG`), a refused start (`refused`), its
buffer at the run's start naming only its frame and `Bo`, off the pool's words (`hb0e`: the run may start with a
worker on its way from `drain`'s exit to its parking), its parkings running with its block (`hpk`), the parking
path's writes in `Bo` (`hBo`), the words off its frame and the pool's words (`xF`); the pool's
invariant at the start, kept by thread 0 (`h0P`, `hsite`, `hgen`), fewer than `2 ^ 32` threads (`hT32`), each step by
a thread below `L.T` (`hT`). Thread 0's premises on the pool (`hgen` at each horizon `M`, `hsite` at each move `m`)
are asked within `Hz` and see the footprints below (up to the move `m` included): thread 0's steps in `drain` are
within `drain`'s footprint by the table. The rest is `pool_feet`'s. -/
theorem pool_feet_at {r : Run (arch lib Call Spawn)} {k : Nat} {L : PoolLayout} {rt : Runtime} {Hz : Nat → Prop}
    {N : Nat} (hHz : ∀ m, Hz m → NoStopBefore r L.T (m + 1)) (hHd : ∀ m, Hz (m + 1) → Hz m)
    (hHzN : ∀ m, Hz m → m < N)
    (hp : Placed Closure0Closure1Closure12.code k) (hlibP : LibOffProg lib) (hl201 : ¬ lib (Host.addrOf (k + 201)))
    (hl205 : ¬ lib (Host.addrOf (k + 205)))
    (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hst0 : LabelsAlone ProverX64V3Clmul.DispKit.stopLabels) (hnw : NoWrap L.p poolBytes)
    {sp0 : Nat → BitVec 64} {num : Nat → Nat} {Bo K : Nat → BitVec 64 → Prop}
    {Kb : Nat → Nat → BitVec 64 → Prop}
    {Dw : Nat → Nat → BitVec 64 → Prop} {W0 : Nat → BitVec 64 → Prop}
    {St : Nat → Prop} {In' : Nat → Nat → Prop} {Rl' : Nat → Nat → DataMem → DataMem → Prop}
    {Ro : Nat → Nat → BitVec 64 → Prop} {R0 : Nat → BitVec 64 → Prop} {Ex : Nat → Nat → Prop}
    (h0 : BufsOk (r.s 0))
    (hnone : ∀ j m, L.T ≤ j → ¬ IS r j m ∧ (r.s m).buf j = [])
    (hmapG : ∀ j m, 1 ≤ j → j < L.T → m ≤ N → Mapped (Vw r j m) (L.p + BitVec.ofNat 64 0) 8)
    (hmapE : ∀ j m, 1 ≤ j → j < L.T → m ≤ N → Mapped (Vw r j m) (L.p + BitVec.ofNat 64 256) 8)
    (hmapEm : ∀ m, m ≤ N → Mapped (r.s m).mem (entryAt L.p) 8)
    (hmapXm : ∀ m, m ≤ N → Mapped (r.s m).mem (exitedAt L.p) 8)
    (hT : ∀ m, Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1)) → r.who m < L.T)
    (hT32 : L.T < 2 ^ 32)
    (hgen : ∀ M, FeetBelow r Hz L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 Ro R0 Ex M → Hz M → GenSite r L.p M)
    (h0P : PoolAt r L.p L.T 0)
    (hsite : ∀ m, FeetBelow r Hz L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 Ro R0 Ex (m + 1) → Hz m →
      (∀ m' ≤ m, PoolAt r L.p L.T m') →
      (∀ m', m' < m → 1 ≤ r.who m' → Step (arch lib Call Spawn) (r.who m') (r.s m') (r.s (m' + 1)) →
        WStep k r L.p (r.who m') m') → r.who m = 0 →
      Step (arch lib Call Spawn) 0 (r.s m) (r.s (m + 1)) → PoolAt r L.p L.T (m + 1))
    -- the workers at `L`
    (hPF0 : ∀ j, 1 ≤ j → j < L.T →
      ParkFeet Call k r L rt j (num j) 0 (sp0 j) (PoolWf Hz L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0))
    (hPS0 : ∀ j, 1 ≤ j → j < L.T → ¬ St j →
      ¬ (Walked0 k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
        (BitVec.ofNat 64 (3 * num j)) j ∧ XAtL r L j 0) → ParkStart0 k r L rt j (num j) (sp0 j))
    (hDr : ∀ M, FeetBelow r Hz L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 Ro R0 Ex M → Hz M →
      (∀ m, m < M → JoinsUpTo r L.p L.T m) → ∀ j, 1 ≤ j → j < L.T →
      DrainHyp k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
        (BitVec.ofNat 64 (3 * num j)) (L.record j + 16#64) L.T j M)
    (hlw : ∀ j, 1 ≤ j → j < L.T → WordsOff r L.p j N)
    (mapF : ∀ j m, 1 ≤ j → j < L.T → m ≤ N → Mapped (Vw r j m) (wframe (sp0 j - 376#64)) 80)
    (refused : ∀ j, 1 ≤ j → j < L.T → RefusedOff k r j (OffFs L.p (sp0 j - 376#64) (Bo j)) N)
    (hb0e : ∀ j, 1 ≤ j → j < L.T → BufIn r j 0 fun q ↦ ¬ OffFs L.p (sp0 j - 376#64) (Bo j) q)
    (hpk : ∀ j, 1 ≤ j → j < L.T → ∀ n₀ t₀, n₀ ≤ N → (r.s n₀).thr j = some t₀ →
      ParkAt k (sp0 j - 376#64) L.p (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
        (BitVec.ofNat 64 (3 * num j)) t₀.st (Vw r j n₀) →
      t₀.mode = .run ∧ t₀.tb = (L.tls j).1)
    (hBo : ∀ j, 1 ≤ j → j < L.T → ∀ q, ParkWr ⟨sp0 j - 376#64, L.p,
      Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel), BitVec.ofNat 64 (3 * num j), 0#64⟩ rt (L.record j) L.wp
      (L.tls j).1 L.errnoOff q → Bo j q)
    (xF : ∀ j, 1 ≤ j → j < L.T →
      ∀ q, XB (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel)) (L.record j + 16#64) q →
        ¬ InRange (wframe (sp0 j - 376#64)) 80 q ∧ ¬ WordByte L.p q)
    -- the starts
    (hSt : ∀ j, St j → 1 ≤ j ∧ j < L.T) (hthr : ∀ j, St j → ((r.s 0).thr j).isSome)
    (hS : ∀ j, St j → StartIn k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
      (BitVec.ofNat 64 (3 * num j)) (L.record j) j (OffFs L.p (sp0 j - 376#64) (Bo j))
      (fun m ↦ StartRl (K j) (L.record j) (Kb j m)) N)
    (hfK : ∀ j, St j → ∀ q, InRange (wframe (sp0 j - 376#64)) 80 q → K j q)
    -- the workers' reads: in a start, at a walked place, on a path not walked (`pool_feet`'s)
    (hRs : ∀ j m, St j → Hz m → IS r j m → ∀ t, (r.s m).thr j = some t →
      ∀ q, Reads lib Call t.tb (r.s m).lib t.st ((r.s m).view (arch lib Call Spawn) j) q → Ro j m q)
    (hRw : ∀ j m, 1 ≤ j → j < L.T → Hz m → ∀ q, InRange (wframe (sp0 j - 376#64)) 80 q ∨
      InRange (L.p + BitVec.ofNat 64 0) 8 q ∨ InRange (L.p + BitVec.ofNat 64 256) 8 q → Ro j m q)
    (hrd : ∀ j m, 1 ≤ j → j < L.T → Hz m →
      (∃ n₀, n₀ ≤ m ∧ OffFrom k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
        (BitVec.ofNat 64 (3 * num j)) (L.record j + 16#64) (Bo j) j n₀ ∧ ∀ m', n₀ < m' → m' ≤ m → ¬ Back k r j m') →
      IS r j m → ∀ t, (r.s m).thr j = some t →
        ∀ q, Reads lib Call t.tb (r.s m).lib t.st ((r.s m).view (arch lib Call Spawn) j) q → Ro j m q)
    (hap0 : ∀ i m, St i → Hz m → i ≠ 0 → ∀ q, StartK (K i) (L.record i) q ∨ Kb i m q →
      ¬ W0 m q)
    -- the layout (`PoolApart`), and thread 0's footprint and `drain`'s writes apart from what the workers keep
    {box : Nat → BitVec 64} (hPA : PoolApart L L.p (fun j ↦ sp0 j - 376#64) Bo K (fun j ↦ L.record j) box)
    (hKb : ∀ i m q, Kb i m q → InRange (box i) 24 q)
    (hDw : ∀ i j m, St i → Hz m → j ≠ i → ∀ q, StartK (K i) (L.record i) q ∨ Kb i m q → ¬ Dw j m q)
    (h0S : ∀ i, 1 ≤ i → i < L.T → ∀ m q, Hz m → InRange (L.stack i).1 (L.stack i).2 q → ¬ W0 m q)
    (h0A : ∀ m q, Hz m → InRange (L.p + BitVec.ofNat 64 576) 8 q → ¬ W0 m q)
    (h0C : ∀ i, 1 ≤ i → i < L.T → ∀ m q, Hz m → InRange (L.record i) 8 q → ¬ W0 m q)
    (h0U : ∀ i, 1 ≤ i → i < L.T → ∀ m q, Hz m →
      InRange (Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) 8 q → ¬ W0 m q)
    (hDS : ∀ i, 1 ≤ i → i < L.T → ∀ j m q, Hz m → j ≠ i → InRange (L.stack i).1 (L.stack i).2 q → ¬ Dw j m q)
    (hDA : ∀ j m q, Hz m → InRange (L.p + BitVec.ofNat 64 576) 8 q → ¬ Dw j m q)
    (hDC : ∀ i, 1 ≤ i → i < L.T → ∀ j m q, Hz m → j ≠ i → InRange (L.record i) 8 q → ¬ Dw j m q)
    (hDU : ∀ i, 1 ≤ i → i < L.T → ∀ j m q, Hz m → j ≠ i →
      InRange (Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) 8 q → ¬ Dw j m q)
    (hlib : ∀ i m, St i → Hz m → ∀ q, (StartK (K i) (L.record i) q ∨ Kb i m q) ∨ DtorsB q →
      ¬ Call.own (r.s (m + 1)).lib q)
    (hD : ∀ i m, St i → Hz m → DtorsOnce r i m) (hmap : ∀ i m, St i → Hz m → DtorsMapped r i (m + 1))
    -- `drain`, the exit, thread 0
    (hdr : ∀ j m, 1 ≤ j → j < L.T → Hz m → (∃ n t₀, n ≤ m ∧ (r.s n).thr j = some t₀ ∧
      AtDrain k (sp0 j - 376#64) L.p (view t₀.st ((r.s n).view (arch lib Call Spawn) j)) ∧
        FirstArr k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
          (BitVec.ofNat 64 (3 * num j)) j n ∧
      ∀ n', n ≤ n' → n' ≤ m → ¬ Ended r j (view t₀.st ((r.s n).view (arch lib Call Spawn) j)).data AtStop n') →
      In' j m)
    (hret : ∀ j m, 1 ≤ j → j < L.T → Hz m →
      FeetBelow r Hz L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 Ro R0 Ex m →
      (∃ t, (r.s m).thr j = some t ∧ t.mode = .run ∧ WReg k (sp0 j - 376#64) L.p 205 t.st ∧
        RetFrom k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
          (BitVec.ofNat 64 (3 * num j)) j m) →
      FootAt r j m (fun q ↦ InRange (exitedAt L.p) 8 q ∨ Dw j m q) (Ro j m))
    (h0F : ∀ m, Hz m →
      FeetBelow r Hz L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 Ro R0 Ex m →
      ¬ In' 0 m → FootAt r 0 m (W0 m) (R0 m))
    (hEo : ∀ j m, ¬ In' j m → Ex j m)
    (hA : ∀ j M, (∀ m, m < M → In' j m → ¬ IS r j m →
        Rl' j m ((r.s m).view (arch lib Call Spawn) j) ((r.s (m + 1)).view (arch lib Call Spawn) j)) →
      ∀ m, m < M → FeetBelow r Hz L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 Ro R0 Ex m →
        In' j m → FootAt r j m (PoolWf Hz L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 j m) (PoolRd Hz L.T Ro R0 j m) ∧
          Ex j m)
    (hB : ∀ i m, FeetBelow r Hz L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 Ro R0 Ex m →
      (Hz m → JoinsUpTo r L.p L.T m) → In' i m → ¬ IS r i m →
      (r.who m ≠ i → FootAt r (r.who m) m (PoolWf Hz L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 (r.who m) m)
        (PoolRd Hz L.T Ro R0 (r.who m) m) ∧ Ex (r.who m) m) →
      Rl' i m ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i)) :
    (∀ j m, FootAt r j m (PoolWf Hz L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 j m) (PoolRd Hz L.T Ro R0 j m) ∧
      Ex j m) ∧ (∀ M, Hz M → JoinsUpTo r L.p L.T M) ∧
    ∀ M, (∀ m < M, Hz m) → NoStopBefore r L.T M → GenSite r L.p M →
      (∀ j, 1 ≤ j → j < L.T →
        DrainHyp k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
          (BitVec.ofNat 64 (3 * num j)) (L.record j + 16#64) L.T j M) →
      (∀ m ≤ M, PoolAt r L.p L.T m) ∧ (∀ j, 1 ≤ j → j < L.T →
      WPos (lib := lib) (Call := Call) (Spawn := Spawn) k r L.p (sp0 j - 376#64)
        (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel)) (BitVec.ofNat 64 (3 * num j)) (L.record j + 16#64)
        (Bo j) j M) ∧
      (∀ j, 1 ≤ j → j < L.T →
        ParkFeet Call k r L rt j (num j) M (sp0 j) (PoolWf Hz L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0)) ∧
      ∀ j, 1 ≤ j → j < L.T →
        OffBuf k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
          (BitVec.ofNat 64 (3 * num j)) (L.record j + 16#64) j (Bo j) L.T M := by
  have hapW := hapW_of hPA hKb hDw
  -- the pool's words mapped in memory up to a horizon `M ≤ N`
  have hEmB : ∀ M, M ≤ N → ∀ m, m ≤ M → Mapped (r.s m).mem (entryAt L.p) 8 :=
    fun _ hM m h ↦ hmapEm m (Nat.le_trans h hM)
  have hXmB : ∀ M, M ≤ N → ∀ m, m ≤ M → Mapped (r.s m).mem (exitedAt L.p) 8 :=
    fun _ hM m h ↦ hmapXm m (Nat.le_trans h hM)
  have hzb : ∀ M, Hz M → ∀ m < M, Hz m := fun M hM m h ↦ hz_le hHd hM h.le
  -- `ParkFeet` at the horizon `M`, its moments below within `Hz`, from the footprints below `M` and the layout
  have hPF : ∀ M, FeetBelow r Hz L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 Ro R0 Ex M → (∀ m < M, Hz m) →
      ∀ j, 1 ≤ j → j < L.T →
        ParkFeet Call k r L rt j (num j) M (sp0 j) (PoolWf Hz L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0) :=
    fun M hg hM j hj hjT ↦ (hPF0 j hj hjT).up (fun j' m' h ↦ (hg j' m' h).1.mono (fun _ h ↦ h) fun _ _ ↦ trivial)
      (fun j' m _ hmM ↦ hapS_of hPA (h0S j hj hjT) (hDS j hj hjT) j' m (hM m hmM))
      (fun j' m _ hmM ↦ hapA_of hPA h0A hDA j' m (hM m hmM))
      (fun j' m _ hmM ↦ hapC_of hPA (h0C j hj hjT) (hDC j hj hjT) j' m (hM m hmM))
      (fun j' m _ hmM ↦ hapCur_of hPA (h0U j hj hjT) (hDU j hj hjT) j' m (hM m hmM))
  -- `OffHyp` of worker `j` at the horizon `M`, the start's statement up to `Ns`
  have hH : ∀ M, FeetBelow r Hz L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 Ro R0 Ex M → (∀ m < M, Hz m) →
      ∀ j (hj : 1 ≤ j) (hjT : j < L.T) Ns, M ≤ Ns → Ns ≤ N → OffStartL k r L rt j (num j) (sp0 j) (Bo j) Ns →
      OffHyp (Call := Call) k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
        (BitVec.ofNat 64 (3 * num j)) (L.record j + 16#64) j (Bo j) (OffFs L.p (sp0 j - 376#64) (Bo j)) L.T M Ns :=
    fun M hg hM j hj hjT _ hNs hNsN hs ↦ offHyp_at (hPF M hg hM j hj hjT)
      (fun m h ↦ mapF j m hj hjT (by omega)) (fun m h ↦ hmapG j m hj hjT (by omega)) hs
      ((refused j hj hjT).mono hNsN) ((hb0e j hj hjT).mono offFs_out)
      (fun n₀ t₀ hn ↦ hpk j hj hjT n₀ t₀ (by omega)) (hBo j hj hjT) hNs (xF j hj hjT)
  -- where a worker not at a walked place at moment 0 is, up to `m + 1`: in its start, its statement from `StartIn`
  -- with its rely up to `m` from the footprints below `m + 1` (`startRl_move`); else on the parking path
  have hS1 : ∀ m, FeetBelow r Hz L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 Ro R0 Ex (m + 1) →
      Hz m → ∀ j, 1 ≤ j → j < L.T → OffStartL k r L rt j (num j) (sp0 j) (Bo j) (m + 1) := by
    intro m hg hN j hj hjT hW0
    by_cases hs : St j
    · obtain ⟨sp0', tb, wp, x0, num', hsp0, hcura, hq56, hx0, -, hto⟩ := hS j hs
      refine .inl ⟨sp0', tb, wp, L.record j, x0, num', 0, hto m (hHzN m hN) fun k' hk' hn ↦ ?_, Nat.zero_le _, hsp0,
        hcura, hq56, rfl, hx0⟩
      have hNk : Hz k' := hz_le hHd hN hk'
      exact startRl_move (Wf := PoolWf Hz L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0) (Rf := PoolRd Hz L.T Ro R0) h0
        (hthr j hs) hn
        (fun _ ↦ (hg _ k' (by omega)).1) (fun _ hw _ hq ↦ poolWf_startK hap0 hapW hs hNk hw hq) (hlib j k' hs hNk)
        (hD j k' hs hNk) (hmap j k' hs hNk)
    · exact .inr (hPS0 j hj hjT hs hW0)
  -- each worker's `OffHyp` and `WorkerHyp` at the horizon `m + 1`, `drain`'s clauses there given
  have hH1 : ∀ m, FeetBelow r Hz L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 Ro R0 Ex (m + 1) → (∀ m' < m + 1, Hz m') →
      ∀ j (hj : 1 ≤ j) (hjT : j < L.T),
      OffHyp (Call := Call) k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
        (BitVec.ofNat 64 (3 * num j)) (L.record j + 16#64) j (Bo j) (OffFs L.p (sp0 j - 376#64) (Bo j)) L.T (m + 1)
        (m + 1) :=
    fun m hg hM j hj hjT ↦ hH (m + 1) hg hM j hj hjT (m + 1) (Nat.le_refl _) (hHzN m (hM m (Nat.lt_succ_self m)))
      (hS1 m hg (hM m (Nat.lt_succ_self m)) j hj hjT)
  have hW1 : ∀ m (hg : FeetBelow r Hz L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 Ro R0 Ex (m + 1))
      (hM : ∀ m' < m + 1, Hz m'), (∀ j, 1 ≤ j → j < L.T →
        DrainHyp k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
          (BitVec.ofNat 64 (3 * num j)) (L.record j + 16#64) L.T j (m + 1)) → ∀ j (hj : 1 ≤ j) (hjT : j < L.T),
      WorkerHyp k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
        (BitVec.ofNat 64 (3 * num j)) (L.record j + 16#64) L.T j (m + 1) :=
    fun m hg hM hD1 j hj hjT ↦ workerHyp_of (hH1 m hg hM j hj hjT) (hPF0 j hj hjT).hY.apart
      (fun m' h ↦ hmapE j m' hj hjT (Nat.le_trans h (hHzN m (hM m (Nat.lt_succ_self m))))) (hD1 j hj hjT)
      ((hlw j hj hjT).mono (hHzN m (hM m (Nat.lt_succ_self m))))
  -- the pool's invariant up to `m + 1`, from the footprints below it, no stop before it, `GenSite` and `drain`'s
  -- clauses there
  have hpoolOf : ∀ m (hg : FeetBelow r Hz L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 Ro R0 Ex (m + 1))
      (hM : ∀ m' < m + 1, Hz m'), NoStopBefore r L.T (m + 1) → GenSite r L.p (m + 1) →
      (∀ j, 1 ≤ j → j < L.T →
        DrainHyp k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
          (BitVec.ofNat 64 (3 * num j)) (L.record j + 16#64) L.T j (m + 1)) → ∀ m' ≤ m + 1, PoolAt r L.p L.T m' :=
    fun m hg hM hN hG hD1 m' hm' ↦
      poolInv_run_gen hsys hsp hp hlibP hl201 hl205 hnw (hEmB _ (hHzN m (hM m (Nat.lt_succ_self m))))
        (hXmB _ (hHzN m (hM m (Nat.lt_succ_self m)))) hT (fun j ↦ sp0 j - 376#64)
        (fun j ↦ Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel)) (fun j ↦ BitVec.ofNat 64 (3 * num j))
        (fun j ↦ L.record j + 16#64) (hW1 m hg hM hD1) hT32
        (fun i h1 h2 ↦ parkBack_of_off (hH1 m hg hM i h1 h2)) hG h0P
        (fun m'' hm'' ↦ hsite m'' (fun j l h ↦ hg j l (by omega)) (hM m'' (by omega))) m'
        (fun x hx ↦ hN x (by omega)) hm'
  -- the joins counted at each horizon, by strong induction (`drain`'s clauses at `M` see those below `M`)
  have hFJ : ∀ M, FeetBelow r Hz L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 Ro R0 Ex M → Hz M →
      JoinsUpTo r L.p L.T M := by
    intro M
    induction M using Nat.strong_induction_on with
    | _ M ih =>
      cases M with
      | zero => exact fun _ _ ↦ joinsUpTo_zero
      | succ m =>
        intro hg hM
        have hF : ∀ m', m' < m + 1 → JoinsUpTo r L.p L.T m' := fun m' hm' ↦
          ih m' hm' (fun j m'' h ↦ hg j m'' (by omega)) (hz_le hHd hM hm'.le)
        have hW := hW1 m hg (hzb _ hM) (hDr (m + 1) hg hM hF)
        have hpool := hpoolOf m hg (hzb _ hM) (fun x hx ↦ hHz (m + 1) hM x (by omega)) (hgen (m + 1) hg hM)
          (hDr (m + 1) hg hM hF)
        exact joinsUpTo_of hsys hsp hp hlibP hl201 hl205 hnw (hEmB _ (hHzN _ hM).le) (hXmB _ (hHzN _ hM).le) hT
          (fun j ↦ sp0 j - 376#64)
          (fun j ↦ Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel)) (fun j ↦ BitVec.ofNat 64 (3 * num j))
          (fun j ↦ L.record j + 16#64) hW (fun i h1 h2 ↦ parkBack_of_off (hH1 m hg (hzb _ hM) i h1 h2))
          (hgen (m + 1) hg hM) hpool (hHz (m + 1) hM)
  have hbelow : ∀ M M', M' ≤ M → FeetBelow r Hz L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 Ro R0 Ex M →
      FeetBelow r Hz L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 Ro R0 Ex M' :=
    fun _ _ h hg j m hm ↦ hg j m (by omega)
  have htab : ∀ j m, FootAt r j m (PoolWf Hz L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 j m)
      (PoolRd Hz L.T Ro R0 j m) ∧ Ex j m := by
    refine pool_feet (cura := fun j ↦ Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
      (q56 := fun j ↦ BitVec.ofNat 64 (3 * num j)) (cv := fun j ↦ L.record j + 16#64)
      (F := fun j ↦ OffFs L.p (sp0 j - 376#64) (Bo j)) (tp := fun j ↦ L.record j)
      hHz hHd hHzN hp hlibP hl201 hsys hsp hst0 hnw h0 hnone ?_ hmapG hmapE ?_ ?_ hSt hthr hS
      (fun j hs ↦ (hPF0 j (hSt j hs).1 (hSt j hs).2).hY.nwF) hfK
      (fun j hs m hm ↦ mapF j m (hSt j hs).1 (hSt j hs).2 hm)
      (fun j hs ↦ have P := hPF0 j (hSt j hs).1 (hSt j hs).2; offFs_frame P.hY.apart (P.hY.lay 0#64).nwP P.hY.nwF)
      (fun _ _ ↦ offFs_out) hRs hRw hrd (fun j hs ↦ hb0e j (hSt j hs).1 (hSt j hs).2)
      hap0 hapW hlib hD hmap hdr hret h0F hEo hA
      (fun i m hg hin hn hmv ↦ hB i m hg (hFJ m hg) hin hn hmv)
    · -- `hpos`: `wpos_zero` at moment 0, `wpos_at` at the horizon `m + 1`
      intro M hg hM j hj hjT
      cases M with
      | zero => exact wpos_zero ((hb0e j hj hjT).mono offFs_out)
      | succ m =>
        have hm : Hz m := hHd m hM
        exact wpos_at hsys hsp hp hlibP hl201 hl205 hnw (hEmB _ (hHzN _ hM).le) (hXmB _ (hHzN _ hM).le) hT
          (hH1 m hg (hzb _ hM))
          (hW1 m hg (hzb _ hM) (hDr (m + 1) hg hM fun m' hm' ↦ hFJ m' (hbelow _ _ hm'.le hg) (hz_le hHd hM hm'.le)))
          hT32 (hgen (m + 1) hg hM) h0P
          (fun m'' hm'' ↦ hsite m'' (fun j' l h ↦ hg j' l (by omega)) (hz_le hHd hM (by omega))) (hHz m hm) j hj hjT
    · -- `hOff`: `offHyp_at` at the horizon `M`; a worker not in its start at moment 0 is on the parking path
      exact fun M hg hM j hj hjT hs ↦
        ⟨_, hH M hg (hzb _ hM) j hj hjT (M + 1) (Nat.le_succ M) (hHzN M hM) fun hW0 ↦ .inr (hPS0 j hj hjT hs hW0)⟩
    · -- `hPk`: `offPark_at` at the horizon `M`
      exact fun M hg hM j hj hjT ↦ offPark_at (hPF M hg (hzb _ hM) j hj hjT)
        (fun n₀ t₀ hn ↦ hpk j hj hjT n₀ t₀ (Nat.le_trans hn (hHzN M hM).le)) (hBo j hj hjT)
  have hgAll : ∀ M, FeetBelow r Hz L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 Ro R0 Ex M :=
    fun _ j m _ ↦ htab j m
  have hJ : ∀ M, Hz M → JoinsUpTo r L.p L.T M := fun M hM ↦ hFJ M (hgAll M) hM
  refine ⟨htab, hJ, fun M hM hN hG hD1 ↦ ?_⟩
  -- the parking premises at the horizon `M`
  have hPM := fun j hj hjT ↦ hPF M (hgAll M) hM j hj hjT
  cases M with
  | zero =>
    refine ⟨fun m hm ↦ ?_, fun j hj hjT ↦ wpos_zero ((hb0e j hj hjT).mono offFs_out), hPM,
      fun j hj hjT _ _ m _ _ _ _ hm0 ↦ ?_⟩
    · obtain rfl : m = 0 := by omega
      exact h0P
    · obtain rfl : m = 0 := by omega
      exact (hb0e j hj hjT).mono offFs_out
  | succ m =>
    exact ⟨hpoolOf m (hgAll _) hM hN hG hD1, wpos_at hsys hsp hp hlibP hl201 hl205 hnw
      (hEmB _ (hHzN m (hM m (Nat.lt_succ_self m)))) (hXmB _ (hHzN m (hM m (Nat.lt_succ_self m)))) hT
      (hH1 m (hgAll _) hM) (hW1 m (hgAll _) hM hD1) hT32 hG h0P
      (fun m'' hm'' ↦ hsite m'' (hgAll _) (hM m'' (by omega))) hN, hPM,
      fun j hj hjT ↦ off_foot (hH1 m (hgAll _) hM j hj hjT)⟩

end

end ProverAsm.Threads.Pool
