import ProverX64V3Clmul.Runtime.Threads.Pool.ParkL

/-!
# The footprint table at the pool's layout, its induction driven (threads, step 2)

`pool_feet` (`Pool/Table.lean`) asks, at each move `M` and from the footprints below `M`, where each worker stands
(`hpos`), what its paths not walked need from the run's start (`hOff`) and from each parking (`hPk`). At the pool's
layout `L` these come from the footprints below `M` themselves:

- `hPk` is `offPark_at` at `ParkFeet … M` (the parking path's premises from the footprints below `M`);
- `hOff` is `offHyp_at` at `ParkFeet … M`, the start's statement up to `M + 1` (`OffStartL`);
- `hpos` is `wpos_at` at the horizon `M`: each worker's `OffHyp … M M` (`offHyp_at`, the start's statement up to
  `M`) and `WorkerHyp … M`.

Each worker `j` of `L`: its loop RSP `sp0 j - 376`, `CURRENT` in its block `(L.tls j).1`, `q56` three times its number
`num j`, `CURRENT` holding its `Thread` `L.record j` plus 16 (`XAtL`).

- `pool_feet_at`: the table at `L`.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.DrainWalk ProverAsm.Threads.Start
open ProverAsm.Threads.Lift (IS)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **The footprint table at the pool's layout `L`** (`pool_feet` with `hpos`, `hOff`, `hPk` given): at each move `M`,
from the footprints below `M`,
- `hPF`: each worker's parking premises at the horizon `M` (`ParkFeet`: the layout, the library, the others'
  footprints below `M` and their apartness);
- `hS0`, `hS1`: where a worker not at a walked place at the run's start is (`OffStartL`): for every worker up to `M`
  (`hpos`), for one not in its start at moment 0 up to `M + 1` (`hOff`);
- `hW`: each worker's `WorkerHyp … M` (`workerHyp_of` from its `OffHyp` and the site's `drain` clauses);
and, at every moment, each worker's frame and generation mapped (`mapF`, `mapG`), a refused start (`refused`), its
buffer empty at the run's start (`hb0e`), its parkings running with its block (`hpk`), the parking path's writes in
`Bo` (`hBo`), the words at a walked place at moment 0 (`x0w`) and off its frame and the pool's words (`xF`); the pool's
invariant at the start, kept by thread 0 (`h0P`, `hsite`, `hgen`), fewer than `2 ^ 32` threads (`hT32`), each step by
a thread below `L.T` (`hT`). The rest is `pool_feet`'s. -/
theorem pool_feet_at {r : Run (arch lib Call Spawn)} {k : Nat} {L : PoolLayout} {rt : Runtime}
    (hp : Placed Closure0Closure1Closure12.code k) (hlibP : LibOffProg lib) (hl201 : ¬ lib (Host.addrOf (k + 201)))
    (hl205 : ¬ lib (Host.addrOf (k + 205)))
    (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hst0 : LabelsAlone ProverX64V3Clmul.DispKit.stopLabels) (hnw : NoWrap L.p poolBytes)
    {sp0 : Nat → BitVec 64} {num : Nat → Nat} {Bo F K : Nat → BitVec 64 → Prop}
    {Kb : Nat → Nat → BitVec 64 → Prop}
    {tp : Nat → BitVec 64} {Dw : Nat → Nat → BitVec 64 → Prop} {W0 : Nat → BitVec 64 → Prop}
    {St : Nat → Prop} {In' : Nat → Nat → Prop} {Rl' : Nat → Nat → DataMem → DataMem → Prop}
    (h0 : BufsOk (r.s 0))
    (hnone : ∀ j m, L.T ≤ j → ¬ IS r j m ∧ (r.s m).buf j = [])
    (hmapG : ∀ j m, 1 ≤ j → j < L.T → Mapped (Vw r j m) (L.p + BitVec.ofNat 64 0) 8)
    (hmapE : ∀ j m, 1 ≤ j → j < L.T → Mapped (Vw r j m) (L.p + BitVec.ofNat 64 256) 8)
    (hmapEm : ∀ m, Mapped (r.s m).mem (entryAt L.p) 8) (hmapXm : ∀ m, Mapped (r.s m).mem (exitedAt L.p) 8)
    (hT : ∀ m, Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1)) → r.who m < L.T)
    (hT32 : L.T < 2 ^ 32) (hgen : GenSite r L.p) (h0P : PoolAt r L.p L.T 0)
    (hsite : ∀ m, (∀ m' ≤ m, PoolAt r L.p L.T m') → r.who m = 0 →
      Step (arch lib Call Spawn) 0 (r.s m) (r.s (m + 1)) → PoolAt r L.p L.T (m + 1))
    -- the workers at `L`, from the footprints below each move
    (hPF : ∀ M, (∀ j' m', m' < M → FootAt r j' m'
        (PoolWf r L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 j' m') (fun _ ↦ True)) →
      ∀ j, 1 ≤ j → j < L.T →
        ParkFeet Call k r L rt j (num j) M (sp0 j) (PoolWf r L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0))
    (hS0 : ∀ M, (∀ j' m', m' < M → FootAt r j' m'
        (PoolWf r L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 j' m') (fun _ ↦ True)) →
      ∀ j, 1 ≤ j → j < L.T → OffStartL k r L rt j (num j) (sp0 j) (Bo j) M)
    (hS1 : ∀ M, (∀ j' m', m' < M → FootAt r j' m'
        (PoolWf r L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 j' m') (fun _ ↦ True)) →
      ∀ j, 1 ≤ j → j < L.T → ¬ St j → OffStartL k r L rt j (num j) (sp0 j) (Bo j) (M + 1))
    (hW : ∀ M, (∀ j' m', m' < M → FootAt r j' m'
        (PoolWf r L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 j' m') (fun _ ↦ True)) →
      ∀ j, 1 ≤ j → j < L.T →
        WorkerHyp k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
          (BitVec.ofNat 64 (3 * num j)) (L.record j + 16#64) L.T j M)
    (mapF : ∀ j m, 1 ≤ j → j < L.T → Mapped (Vw r j m) (wframe (sp0 j - 376#64)) 80)
    (refused : ∀ j, 1 ≤ j → j < L.T → RefusedOff k r j (OffFs L.p (sp0 j - 376#64) (Bo j)))
    (hb0e : ∀ j, 1 ≤ j → j < L.T → (r.s 0).buf j = [])
    (hpk : ∀ j, 1 ≤ j → j < L.T → ∀ n₀ t₀, (r.s n₀).thr j = some t₀ →
      ParkAt k (sp0 j - 376#64) L.p (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
        (BitVec.ofNat 64 (3 * num j)) t₀.st (Vw r j n₀) →
      t₀.mode = .run ∧ t₀.tb = (L.tls j).1)
    (hBo : ∀ j, 1 ≤ j → j < L.T → ∀ q, ParkWr ⟨sp0 j - 376#64, L.p,
      Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel), BitVec.ofNat 64 (3 * num j), 0#64⟩ rt (L.record j) L.wp
      (L.tls j).1 L.errnoOff q → Bo j q)
    (x0w : ∀ j, 1 ≤ j → j < L.T →
      Walked0 k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
        (BitVec.ofNat 64 (3 * num j)) j → XAtL r L j 0)
    (xF : ∀ j, 1 ≤ j → j < L.T →
      ∀ q, XB (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel)) (L.record j + 16#64) q →
        ¬ InRange (wframe (sp0 j - 376#64)) 80 q ∧ ¬ WordByte L.p q)
    -- the starts
    (hSt : ∀ j, St j → 1 ≤ j ∧ j < L.T) (hthr : ∀ j, St j → ((r.s 0).thr j).isSome)
    (hS : ∀ j, St j → StartIn k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
      (BitVec.ofNat 64 (3 * num j)) j (F j) fun m ↦ StartRl (K j) (tp j) (Kb j m))
    (hnf : ∀ j, St j → (wframe (sp0 j - 376#64)).toNat + 80 ≤ 2 ^ 64)
    (hfK : ∀ j, St j → ∀ q, InRange (wframe (sp0 j - 376#64)) 80 q → K j q)
    (hFf : ∀ j, St j → ∀ q, F j q → ¬ InRange (wframe (sp0 j - 376#64)) 80 q)
    (hFB : ∀ j, St j → ∀ q, ¬ F j q → InRange (wframe (sp0 j - 376#64)) 80 q ∨ Bo j q)
    (hb0 : ∀ j, St j → BufIn r j 0 fun q ↦ ¬ F j q)
    (hap0 : ∀ i m, St i → NoStopBefore r L.T (m + 1) → i ≠ 0 → ∀ q, StartK (K i) (tp i) q ∨ Kb i m q → ¬ W0 m q)
    (hapW : ∀ i j m, St i → NoStopBefore r L.T (m + 1) → j ≠ i → 1 ≤ j → j < L.T →
      ∀ q, StartK (K i) (tp i) q ∨ Kb i m q → ¬ WorkerFoot L.p (sp0 j - 376#64) (Bo j) (Dw j m) q)
    (hlib : ∀ i m, St i → NoStopBefore r L.T (m + 1) → ∀ q, (StartK (K i) (tp i) q ∨ Kb i m q) ∨ DtorsB q →
      ¬ Call.own (r.s (m + 1)).lib q)
    (hD : ∀ i m, St i → DtorsOnce r i m) (hmap : ∀ i m, St i → DtorsMapped r i m)
    -- `drain`, the exit, thread 0
    (hdr : ∀ j m, 1 ≤ j → j < L.T → NoStopBefore r L.T (m + 1) → (∃ n t₀, n ≤ m ∧ (r.s n).thr j = some t₀ ∧
      AtDrain k (sp0 j - 376#64) L.p (view t₀.st ((r.s n).view (arch lib Call Spawn) j)) ∧
      ∀ n', n ≤ n' → n' ≤ m → ¬ Ended r j (view t₀.st ((r.s n).view (arch lib Call Spawn) j)).data AtStop n') →
      In' j m)
    (hret : ∀ j m, 1 ≤ j → j < L.T → NoStopBefore r L.T (m + 1) →
      (∀ j' m', m' < m → FootAt r j' m' (PoolWf r L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 j' m')
        (fun _ ↦ True)) →
      (∃ t, (r.s m).thr j = some t ∧ t.mode = .run ∧ WReg k (sp0 j - 376#64) L.p 205 t.st) →
      FootAt r j m (fun q ↦ InRange (exitedAt L.p) 8 q ∨ Dw j m q) (fun _ ↦ True))
    (h0F : ∀ m, NoStopBefore r L.T (m + 1) →
      (∀ j' m', m' < m → FootAt r j' m' (PoolWf r L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 j' m')
        (fun _ ↦ True)) →
      ¬ In' 0 m → FootAt r 0 m (W0 m) (fun _ ↦ True))
    (hA : ∀ j M, (∀ m, m < M → In' j m → ¬ IS r j m →
        Rl' j m ((r.s m).view (arch lib Call Spawn) j) ((r.s (m + 1)).view (arch lib Call Spawn) j)) →
      ∀ m, m < M → (∀ j' m', m' < m → FootAt r j' m' (PoolWf r L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 j' m')
          (fun _ ↦ True)) →
        In' j m → FootAt r j m (PoolWf r L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 j m) (fun _ ↦ True))
    (hB : ∀ i m, (∀ j' m', m' < m → FootAt r j' m' (PoolWf r L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 j' m')
        (fun _ ↦ True)) →
      In' i m → ¬ IS r i m →
      (r.who m ≠ i → FootAt r (r.who m) m (PoolWf r L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 (r.who m) m)
        (fun _ ↦ True)) →
      Rl' i m ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i)) :
    ∀ j m, FootAt r j m (PoolWf r L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 j m) (fun _ ↦ True) := by
  -- `OffHyp` of worker `j` at the horizon `M`, the start's statement up to `Ns`
  have hH : ∀ M hg j (hj : 1 ≤ j) (hjT : j < L.T) Ns, M ≤ Ns → OffStartL k r L rt j (num j) (sp0 j) (Bo j) Ns →
      OffHyp (Call := Call) k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
        (BitVec.ofNat 64 (3 * num j)) (L.record j + 16#64) j (Bo j) (OffFs L.p (sp0 j - 376#64) (Bo j)) L.T M Ns :=
    fun M hg j hj hjT _ hNs hs ↦ offHyp_at (hPF M hg j hj hjT) (mapF j · hj hjT) (hmapG j · hj hjT) hs
      (refused j hj hjT) (hb0e j hj hjT) (hpk j hj hjT) (hBo j hj hjT) hNs (x0w j hj hjT) (xF j hj hjT)
  refine pool_feet (cura := fun j ↦ Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
    (q56 := fun j ↦ BitVec.ofNat 64 (3 * num j)) (cv := fun j ↦ L.record j + 16#64)
    hp hlibP hl201 hsys hsp hst0 hnw h0 hnone ?_ hmapG hmapE ?_ ?_ hSt hthr hS hnf hfK (fun j hs m ↦ mapF j m
      (hSt j hs).1 (hSt j hs).2) hFf hFB hb0 hap0 hapW hlib hD hmap hdr hret h0F hA hB
  · -- `hpos`: `wpos_at` at the horizon `M`
    intro M hg hN j hj hjT
    exact wpos_at hsys hsp hp hlibP hl201 hl205 hnw hmapEm hmapXm hT
      (fun j hj hjT ↦ hH M hg j hj hjT M (Nat.le_refl _) (hS0 M hg j hj hjT)) (hW M hg) hT32 hgen h0P hsite
      (fun x hx ↦ hN x (by omega)) j hj hjT
  · -- `hOff`: `offHyp_at` at the horizon `M`, the start's statement up to `M + 1`
    exact fun M hg j hj hjT hs ↦ ⟨_, hH M hg j hj hjT (M + 1) (Nat.le_succ M) (hS1 M hg j hj hjT hs)⟩
  · -- `hPk`: `offPark_at` at the horizon `M`
    exact fun M hg j hj hjT ↦ offPark_at (hPF M hg j hj hjT) (hpk j hj hjT) (hBo j hj hjT)

end

end ProverAsm.Threads.Pool
