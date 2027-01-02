import ProverX64V3Clmul.Runtime.Threads.Pool.StartFeet

/-!
# The footprint table over the run (threads, step 2: POOL-INV's table as one theorem)

`drafts/live/POOL-INV.md`'s table gives each thread a footprint at each move, chosen by where it stands. Here it is
one theorem over the run, `pool_feet`: every thread is within its footprint `PoolWf` at every move within a horizon
`Hz` (before the first stop entry of a worker, `NoStopBefore`: the invariant is claimed only before the first stop,
S1 (a); a site's horizon also ends at the next opening); past it the footprint is every byte.

- thread 0: `W0 m` (inside a dispatch `Site0`/`JointSite`'s, outside `Thread0Off`'s: premise `h0F`, or its phases
  with their own rely, `In'`);
- a worker `1 ≤ j < T`: `WorkerFoot`, the union of its places' footprints: its loop frame and `Bo j` (a walked place,
  `wpos_foot`; a path not walked, `off_footAt` and `off_foot_park`; its start, `worker_off_start_to`), the entry word
  (the join), `exited` and `Dw j m` (`drain`'s writes and what its buffer holds of them after: `ret_foot`, `drain`'s
  phase `In'`);
- a thread from `T` on takes no step and holds no buffer.

A worker in its start at moment 0 (`St j`, `StartIn`) keeps its start's footprint until it first comes back to its
loop (`NoEnd`): its steps are quiet on `F j` given its rely (`StartRl`) up to the move (`start_quiet_to`, the start's
statement up to the move: `StartOffTo`), and its rely comes from the others' footprints (`feet_starts`).

- `OffPark`, `off_foot_park`: the footprint on a path not walked from a parking, which needs only `OffHyp.park`;
- `StartIn`, `start_quiet_to`, `startIn_of_safe`: a worker in its start at moment 0, quiet up to each move;
- `WorkerFoot`, `PoolWf`, `pool_feet`: the table.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.DrainWalk ProverAsm.Threads.Start
open ProverAsm.Threads.Lift (IS)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **What the paths not walked from a parking need** (`OffHyp.park`): at each parking, where `ParkAt` holds and the
words hold (`XAt`, `CURRENT` holding `cv`), the worker runs and `ParkHyp` (at the `T` threads and the horizon `N`)
holds with bytes `Fp` holding the pool's two words, the generation and every byte outside the frame and `Bo`. -/
def OffPark (k : Nat) (r : Run (arch lib Call Spawn)) (p sp cura q56 cv : BitVec 64) (i : Nat)
    (Bo : BitVec 64 → Prop) (T N : Nat) : Prop :=
  ∀ n₀ t₀, n₀ ≤ N → (r.s n₀).thr i = some t₀ → ParkAt k sp p cura q56 t₀.st (Vw r i n₀) → XAt r i cura cv n₀ →
    t₀.mode = .run ∧
    ∃ rt cur wp off Fp, ParkHyp Call k r i ⟨sp, p, cura, q56, reg t₀.st.data .r13⟩ rt cur wp t₀.tb off Fp n₀ T N ∧
      (∀ q, WordByte p q → Fp q) ∧ (∀ q, InRange p 8 q → Fp q) ∧ (∀ q, ¬ Fp q → InRange (wframe sp) 80 q ∨ Bo q)

/-- **On a path not walked from a parking, the worker is within its frame and `Bo`** (`off_quiet`, `off_foot` from
a parking), before the first stop entry of a worker (`hN`): `park_run` keeps `Fp`, whose outside is the frame and
`Bo`, and `park_buf` leaves only them buffered. -/
theorem off_foot_park {k : Nat} {r : Run (arch lib Call Spawn)} {p sp cura q56 cv : BitVec 64} {i T N : Nat}
    {Bo : BitVec 64 → Prop} (H : OffPark (Call := Call) k r p sp cura q56 cv i Bo T N) {n₀ m : Nat} (hm : n₀ ≤ m)
    {t₀ : Thr MachineState} (ht₀ : (r.s n₀).thr i = some t₀) (hw : WReg k sp p 69 t₀.st)
    (hR : WRegs sp cura q56 t₀.st (Vw r i n₀)) (h64 : W64 sp t₀.st (Vw r i n₀)) (hX : XAt r i cura cv n₀)
    (hb0 : BufIn r i n₀ (fun q ↦ InRange (wframe sp) 80 q ∨ Bo q))
    (hbk : ∀ m', n₀ < m' → m' ≤ m → ¬ Back k r i m') (hst : ∀ m', n₀ ≤ m' → m' ≤ m → ¬ StopAt r i m')
    (hN : NoStopBefore r T (m + 1)) (hmN : m ≤ N) :
    FootAt r i m (fun q ↦ InRange (wframe sp) 80 q ∨ Bo q) (fun _ ↦ True) := by
  have hpark := offFrom_park (r := r) hw hR h64
  obtain ⟨hr₀, rt, cur, wp, off, Fp, HP, -, -, hB⟩ := H n₀ t₀ (Nat.le_trans hm hmN) ht₀ hpark hX
  refine ⟨fun hIS ↦ ?_, fun _ _ _ _ _ ↦ trivial, ?_⟩
  · exact quietAt_anti (fun q hq ↦ Classical.byContradiction fun h' ↦ hq (hB q h'))
      (park_quiet (f := ⟨sp, p, cura, q56, reg t₀.st.data .r13⟩) HP ht₀ hr₀ rfl hpark rfl m hm hst hbk hN hmN hIS)
  · exact park_buf (f := ⟨sp, p, cura, q56, reg t₀.st.data .r13⟩) HP hB ht₀ hr₀ rfl hpark rfl hb0 m hm
      (fun m' h1 h2 ↦ hbk m' h1 (by omega)) (fun m' h1 h2 ↦ hst m' h1 (by omega)) (fun m' h ↦ hN m' (by omega))
      hmN

/-- **A worker in its start at moment 0**, with its loop's RSP `sp` and frame words `cura`, `q56`, its `Thread` `t`,
keeping `F`, its rely at each move `Rs`: its start's data (RSP `sp0 = sp + 376`, thread-local block `tb`, `cura`
`CURRENT`'s address there, `q56` three times its number, the others' references `x0` with room `x0 + 5 < 2 ^ 63`, the
pool line's own), a refused start `RefusedOff`, and, given its rely at each move up to `m`, its start's statement up
to `m + 1` (`StartOffTo`; from `StartSafe`: `startIn_of_safe`). -/
def StartIn (k : Nat) (r : Run (arch lib Call Spawn)) (p sp cura q56 t : BitVec 64) (i : Nat) (F : BitVec 64 → Prop)
    (Rs : Nat → DataMem → DataMem → Prop) (N : Nat) : Prop :=
  ∃ sp0 tb wp : BitVec 64, ∃ x0 num : Nat, sp0 - 376#64 = sp ∧
    cura = Start.blockOf tb (addrOf currentDtpoffLabel) ∧ q56.toNat = 3 * num ∧ x0 + 5 < 2 ^ 63 ∧
    RefusedOff k r i F N ∧
    ∀ m, m < N → (∀ k', k' ≤ m → ¬ IS r i k' → Rs k' (Vw r i k') (Vw r i (k' + 1))) →
      StartOffTo r F p i sp0 tb wp t x0 num 0 (m + 1)

/-- **A worker in its start at moment 0 is quiet on `F` up to `m + 1`**, given its rely up to `m`, while it has not
come back to its loop and met no stop entry up to `m`, before the first stop entry of a worker of the `T` threads
(`worker_off_start_to`). Its loop frame is its own by its rely (`hRW`: the rely keeps the frame). -/
theorem start_quiet_to {k : Nat} {r : Run (arch lib Call Spawn)} {i T : Nat} {p sp cura q56 : BitVec 64}
    (hp : Placed Closure0Closure1Closure12.code k) (hlib : LibOffProg lib)
    (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hnw : NoWrap p poolBytes) (hnf : (wframe sp).toNat + 80 ≤ 2 ^ 64) {F : BitVec 64 → Prop}
    (hFf : ∀ q, F q → ¬ InRange (wframe sp) 80 q)
    {m N : Nat} (hmN : m < N) (hmapF : ∀ m', m' ≤ m + 1 → Mapped (Vw r i m') (wframe sp) 80)
    (hmapG : ∀ m', m' ≤ m + 1 → Mapped (Vw r i m') (p + BitVec.ofNat 64 0) 8)
    (hst0 : LabelsAlone ProverX64V3Clmul.DispKit.stopLabels) {Rs : Nat → DataMem → DataMem → Prop}
    (hRW : ∀ k' d d', Rs k' d d' → RW sp d d') {t : BitVec 64}
    (hS : StartIn k r p sp cura q56 t i F Rs N)
    (hR : ∀ k', k' ≤ m → ¬ IS r i k' → Rs k' (Vw r i k') (Vw r i (k' + 1)))
    (hbk : ∀ m', 0 < m' → m' ≤ m → ¬ Back k r i m') (hst : ∀ m', m' ≤ m → ¬ StopAt r i m')
    (hN : NoStopBefore r T (m + 1)) :
    Lift.Quiet r i F 0 (m + 1) := by
  obtain ⟨sp0, tb, wp, x0, num, hsp0, hcura, hq56, -, href, hto⟩ := hS
  intro k' _ hk' hIS
  exact (worker_off_start_to (T := T) (Nf := m + 1) hp hlib hsys hsp hnw hnf hFf
    (fun k'' _ h hn ↦ hRW k'' _ _ (hR k'' (by omega) hn)) hmapF hmapG hst0 (hto m hmN hR) (Nat.zero_le _) hsp0
    (href.mono hmN) hcura hq56 k' (by omega) (fun m' h1 h2 ↦ hbk m' h1 (by omega)) (fun m' h ↦ hst m' (by omega))
    (fun x hx ↦ hN x (by omega)) (by omega)).1 hIS

/-- **The box's bytes kept at `m`** (`StartRl`'s `Kb`): the box's 24 bytes while worker `i`'s start at `m` is where
the box is live (`BoxLive`, on its pc and RSP only). -/
def BoxKb (r : Run (arch lib Call Spawn)) (i : Nat) (sp box : BitVec 64) (m : Nat) (q : BitVec 64) : Prop :=
  (∃ t, (r.s m).thr i = some t ∧ BoxLive sp t.st) ∧ InRange box 24 q

/-- **`StartIn` from the start's statement `StartSafe`**, at the rely `StartRl` of its kept bytes `StartKept`, its
count and the box while it is live (`BoxKb`): the rely up to `m` gives `KeepOn … 0 0 M`, `CountOn … 0 M` (a constant
count `x0`, K3) and `BoxOn … 0 M` for every `M ≤ m + 1`; no library state owns a byte of the box while it is live
(`hboxL`, from `AllocCalls` at the setup). The room `x0 + 5 < 2 ^ 63` is two more than `StartSafe` asks: the pool
line's, for the count after the start's end (`start_words`, the words' room 3, `XAt`). -/
theorem startIn_of_safe {r : Run (arch lib Call Spawn)} {rt : Runtime} {L : PoolLayout}
    {S0 : Sys MachineState DataMem Ent G} {Lg : G → Prop} {F : BitVec 64 → Prop} {i : Nat}
    {box tp dp p wp np : BitVec 64} {num nl : Nat}
    (hS : Start.StartSafe lib Call Spawn rt L S0 Lg (StartR (StartKept L i box tp dp p wp np nl num) tp) F)
    (hTA : ThreadsAt lib Call Spawn L S0) (hLM : LibModel rt Call lib L.errnoOff) (hOA : OwnApart Call (ThreadsOwn L))
    (hSO : SpawnOk Call Spawn rt L) (hr0 : r.s 0 = S0) (hlg : ∀ k, Lg (r.s k).lib)
    (hown : ∀ g, Lg g → ∀ q, StartKept L i box tp dp p wp np nl num q ∨ DtorsB q ∨ InRange tp 8 q → ¬ Call.own g q)
    {t0 : Thr MachineState} {sp : BitVec 64} {x0 : Nat}
    (hF : ∀ q, Start.StartWr L i box tp wp num q → ¬ F q) (hx0 : x0 + 5 < 2 ^ 63)
    (hal : (addrOf dtorsKeyLabel).toNat % 8 = 0) (ht0 : (r.s 0).thr i = some t0) (hrun : t0.mode = .run)
    (hstk : Start.StartStackIn L i rt sp) (htls : Start.StartTlsIn L i t0.tb)
    (hsa : Start.StartStackApart L i rt sp box tp dp p wp np nl num)
    (hca : Start.StartCountApart L i box tp dp p wp np nl num) (hba : Start.StartBoxApart box dp p np nl)
    (hwa : Start.StartWordsApart L i t0.tb box tp dp p wp np nl num)
    (hmid : Start.StartMid rt sp t0.tb box tp dp p wp np num nl x0 (view t0.st (Vw r i 0)) (Vw r i 0))
    {k : Nat} {cura q56 : BitVec 64} (hcura : cura = Start.blockOf t0.tb (addrOf currentDtpoffLabel))
    (hq56 : q56.toNat = 3 * num) {N : Nat} (href : RefusedOff k r i F N)
    (hboxL : ∀ M, Start.BoxNotLib r i sp box 0 M) (hstop : ∀ j, NoStop (EndStop lib) (r.s j)) :
    StartIn k r p (sp - 376#64) cura q56 tp i F
      (fun m ↦ StartRl (StartKept L i box tp dp p wp np nl num) tp (BoxKb r i sp box m)) N :=
  ⟨sp, t0.tb, wp, x0, num, rfl, hcura, hq56, hx0, href, fun m _ hR ↦
    ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), fun M _ hM ↦
      Start.startSafeAt_upto (N := M) (fun M' hM' hs he ↦
        hS hTA hLM hOA hSO r hr0 i M' t0 sp box tp dp p wp np x0 num nl (fun _ ↦ x0) (fun k _ ↦ hlg k)
        (startR_hyp hown) hF (by omega) hal ht0 hrun hstk htls hsa hca hba hwa hmid hs he
        (fun k' _ hk hn _ ↦ (hR k' (by omega) hn).1) (Nat.le_refl _)
        (countOn_of_keeps fun k' hk hn q hq ↦ (hR k' (by omega) hn).2 q (.inl (.inr hq)))
        (fun k' _ hk _ hn hlive q hq ↦ (hR k' (by omega) hn).2 q (.inr ⟨hlive, hq⟩)) (hboxL M'))
        (fun j _ ↦ hstop j) M (Nat.le_refl _)⟩⟩

/-- **A worker's footprint, over all its places**: its loop frame, `Bo` (its start's writes and its parking path's
accesses, `PoolBo`), the entry word (the join), `exited` (the exit) and `Dw` (what `drain` writes at this move and
what its buffer holds of `drain`'s writes). -/
def WorkerFoot (p sp : BitVec 64) (Bo Dw : BitVec 64 → Prop) (q : BitVec 64) : Prop :=
  InRange (wframe sp) 80 q ∨ Bo q ∨ InRange (entryAt p) 8 q ∨ InRange (exitedAt p) 8 q ∨ Dw q

/-- **The table** (POOL-INV): at a move `m` within the horizon `Hz` (before the first stop entry of a worker, and before
whatever else ends what is claimed, as the next opening), thread 0 within `W0 m`, a worker `1 ≤ j < T` within
`WorkerFoot`, a thread from `T` on within nothing; past the horizon, every byte. -/
def PoolWf (Hz : Nat → Prop) (T : Nat) (p : BitVec 64) (sp : Nat → BitVec 64)
    (Bo : Nat → BitVec 64 → Prop) (Dw : Nat → Nat → BitVec 64 → Prop) (W0 : Nat → BitVec 64 → Prop) (j m : Nat)
    (q : BitVec 64) : Prop :=
  ¬ Hz m ∨ (j = 0 ∧ W0 m q) ∨ (1 ≤ j ∧ j < T ∧ WorkerFoot p (sp j) (Bo j) (Dw j m) q)

/-- **What the table lets a thread read** at a move `m` within the horizon `Hz`: thread 0 `R0 m`, a worker
`1 ≤ j < T` `Ro j m`, a thread from `T` on nothing; past the horizon, every byte. -/
def PoolRd (Hz : Nat → Prop) (T : Nat) (Ro : Nat → Nat → BitVec 64 → Prop) (R0 : Nat → BitVec 64 → Prop)
    (j m : Nat) (q : BitVec 64) : Prop :=
  ¬ Hz m ∨ (j = 0 ∧ R0 m q) ∨ (1 ≤ j ∧ j < T ∧ Ro j m q)

omit [Host] in
/-- A worker within `WorkerFoot` is within the table. -/
theorem poolWf_worker {Hz : Nat → Prop} {T : Nat} {p : BitVec 64} {sp : Nat → BitVec 64}
    {Bo : Nat → BitVec 64 → Prop} {Dw : Nat → Nat → BitVec 64 → Prop} {W0 : Nat → BitVec 64 → Prop} {j m : Nat}
    (h1 : 1 ≤ j) (h2 : j < T) {q : BitVec 64} (h : WorkerFoot p (sp j) (Bo j) (Dw j m) q) :
    PoolWf Hz T p sp Bo Dw W0 j m q :=
  .inr (.inr ⟨h1, h2, h⟩)

/-! ## The layout's apartness the table asks (POOL-INV; `hapW`, `hapS`, `hapA`) -/

/-- **A worker's own footprint**, without `drain`'s: its loop frame, `Bo`, the entry word and `exited`. -/
def WorkerOwn (p sp : BitVec 64) (Bo : BitVec 64 → Prop) (q : BitVec 64) : Prop :=
  InRange (wframe sp) 80 q ∨ Bo q ∨ InRange (entryAt p) 8 q ∨ InRange (exitedAt p) 8 q

omit [Host] in
/-- A worker's footprint is its own or `drain`'s. -/
theorem workerFoot_cases {p sp : BitVec 64} {Bo Dw : BitVec 64 → Prop} {q : BitVec 64}
    (h : WorkerFoot p sp Bo Dw q) : WorkerOwn p sp Bo q ∨ Dw q := by
  unfold WorkerFoot at h; unfold WorkerOwn
  rcases h with h | h | h | h | h
  exacts [.inl (.inl h), .inl (.inr (.inl h)), .inl (.inr (.inr (.inl h))), .inl (.inr (.inr (.inr h))), .inr h]

/-- **The layout's apartness the footprint table asks, one obligation of the end theorem** on the pool's layout `L`
and the data the setup fixes for each worker (its loop RSP `sp`, its `Bo`, its start's kept bytes `K`, its `Thread`
`tp`, its box `box`), beside `ParkLayAt` and `Thread0Off` (a): each worker's own footprint (`WorkerOwn`) is apart
- from every other worker's kept bytes, count and box (`kept`: `pool_feet`'s `hapW`, with `hapW_of`);
- from every other worker's stack (`stack`: `parkRun_of`'s `hapS`, `hapS_of`);
- from the pool's array word (`arr`: `parkRun_of`'s `hapA`, `hapA_of`);
- from every other worker's `Thread`'s count (`cnt`: `parkRun_of`'s `hapC`, `hapC_of`) and its `CURRENT` (`cur`:
  `parkRun_of`'s `hapCur`, `hapCur_of`).
What `drain` writes (`Dw`) and thread 0's footprint (`W0`) are not layout: the sites' obligations and `Thread0Off`
give their apartness. -/
structure PoolApart (L : PoolLayout) (p : BitVec 64) (sp : Nat → BitVec 64) (Bo K : Nat → BitVec 64 → Prop)
    (tp box : Nat → BitVec 64) : Prop where
  kept : ∀ i j, j ≠ i → 1 ≤ j → j < L.T → ∀ q, StartK (K i) (tp i) q ∨ InRange (box i) 24 q →
    ¬ WorkerOwn p (sp j) (Bo j) q
  stack : ∀ i j, j ≠ i → 1 ≤ j → j < L.T → ∀ q, InRange (L.stack i).1 (L.stack i).2 q →
    ¬ WorkerOwn p (sp j) (Bo j) q
  arr : ∀ j, 1 ≤ j → j < L.T → ∀ q, InRange (p + BitVec.ofNat 64 576) 8 q → ¬ WorkerOwn p (sp j) (Bo j) q
  cnt : ∀ i j, j ≠ i → 1 ≤ j → j < L.T → ∀ q, InRange (L.record i) 8 q → ¬ WorkerOwn p (sp j) (Bo j) q
  cur : ∀ i j, j ≠ i → 1 ≤ j → j < L.T → ∀ q, InRange (Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) 8 q →
    ¬ WorkerOwn p (sp j) (Bo j) q

/-- **`pool_feet`'s `hapW` from `PoolApart`**: the start's bytes kept at `m` beyond `StartK` are the box's (`hKb`),
and `drain`'s writes are apart from them (`hDw`, the sites' obligation). -/
theorem hapW_of {Hz : Nat → Prop} {L : PoolLayout} {p : BitVec 64} {sp : Nat → BitVec 64}
    {Bo K : Nat → BitVec 64 → Prop} {tp box : Nat → BitVec 64} (A : PoolApart L p sp Bo K tp box) {St : Nat → Prop}
    {Kb : Nat → Nat → BitVec 64 → Prop} {Dw : Nat → Nat → BitVec 64 → Prop}
    (hKb : ∀ i m q, Kb i m q → InRange (box i) 24 q)
    (hDw : ∀ i j m, St i → Hz m → j ≠ i → ∀ q, StartK (K i) (tp i) q ∨ Kb i m q →
      ¬ Dw j m q) :
    ∀ i j m, St i → Hz m → j ≠ i → 1 ≤ j → j < L.T → ∀ q, StartK (K i) (tp i) q ∨ Kb i m q →
      ¬ WorkerFoot p (sp j) (Bo j) (Dw j m) q := fun i j m hs hm hji h1 h2 q hq hw ↦
  (workerFoot_cases hw).elim (A.kept i j hji h1 h2 q (hq.imp_right (hKb i m q))) (hDw i j m hs hm hji q hq)

/-- **`parkRun_of`'s `hapS` within the horizon, from `PoolApart`**: thread 0's footprint and `drain`'s writes apart
from the stack (`h0S`, `hDS`). -/
theorem hapS_of {Hz : Nat → Prop} {L : PoolLayout} {p : BitVec 64} {sp : Nat → BitVec 64}
    {Bo K : Nat → BitVec 64 → Prop} {tp box : Nat → BitVec 64} (A : PoolApart L p sp Bo K tp box)
    {Dw : Nat → Nat → BitVec 64 → Prop} {W0 : Nat → BitVec 64 → Prop} {i : Nat}
    (h0S : ∀ m q, Hz m → InRange (L.stack i).1 (L.stack i).2 q → ¬ W0 m q)
    (hDS : ∀ j m q, Hz m → j ≠ i → InRange (L.stack i).1 (L.stack i).2 q → ¬ Dw j m q) :
    ∀ j m, Hz m → j ≠ i → ∀ q, InRange (L.stack i).1 (L.stack i).2 q →
      ¬ PoolWf Hz L.T p sp Bo Dw W0 j m q := by
  rintro j m hm hji q hq (hM | ⟨rfl, hw⟩ | ⟨h1, h2, hw⟩)
  · exact hM hm
  · exact h0S m q hm hq hw
  · exact (workerFoot_cases hw).elim (A.stack i j hji h1 h2 q hq) (hDS j m q hm hji hq)

/-- **`parkRun_of`'s `hapA` within the horizon, from `PoolApart`**: thread 0's footprint and `drain`'s writes apart
from the array word (`h0A`, `hDA`). -/
theorem hapA_of {Hz : Nat → Prop} {L : PoolLayout} {p : BitVec 64} {sp : Nat → BitVec 64}
    {Bo K : Nat → BitVec 64 → Prop} {tp box : Nat → BitVec 64} (A : PoolApart L p sp Bo K tp box)
    {Dw : Nat → Nat → BitVec 64 → Prop} {W0 : Nat → BitVec 64 → Prop}
    (h0A : ∀ m q, Hz m → InRange (p + BitVec.ofNat 64 576) 8 q → ¬ W0 m q)
    (hDA : ∀ j m q, Hz m → InRange (p + BitVec.ofNat 64 576) 8 q → ¬ Dw j m q) :
    ∀ j m, Hz m → ∀ q, InRange (p + BitVec.ofNat 64 576) 8 q →
      ¬ PoolWf Hz L.T p sp Bo Dw W0 j m q := by
  rintro j m hm q hq (hM | ⟨rfl, hw⟩ | ⟨h1, h2, hw⟩)
  · exact hM hm
  · exact h0A m q hm hq hw
  · exact (workerFoot_cases hw).elim (A.arr j h1 h2 q hq) (hDA j m q hm hq)

/-- **`parkRun_of`'s `hapC` within the horizon, from `PoolApart`**: thread 0's footprint and `drain`'s writes apart
from worker `i`'s `Thread`'s count (`h0C`, `hDC`). -/
theorem hapC_of {Hz : Nat → Prop} {L : PoolLayout} {p : BitVec 64} {sp : Nat → BitVec 64}
    {Bo K : Nat → BitVec 64 → Prop} {tp box : Nat → BitVec 64} (A : PoolApart L p sp Bo K tp box)
    {Dw : Nat → Nat → BitVec 64 → Prop} {W0 : Nat → BitVec 64 → Prop} {i : Nat}
    (h0C : ∀ m q, Hz m → InRange (L.record i) 8 q → ¬ W0 m q)
    (hDC : ∀ j m q, Hz m → j ≠ i → InRange (L.record i) 8 q → ¬ Dw j m q) :
    ∀ j m, Hz m → j ≠ i → ∀ q, InRange (L.record i) 8 q →
      ¬ PoolWf Hz L.T p sp Bo Dw W0 j m q := by
  rintro j m hm hji q hq (hM | ⟨rfl, hw⟩ | ⟨h1, h2, hw⟩)
  · exact hM hm
  · exact h0C m q hm hq hw
  · exact (workerFoot_cases hw).elim (A.cnt i j hji h1 h2 q hq) (hDC j m q hm hji hq)

/-- **`parkRun_of`'s `hapCur` within the horizon, from `PoolApart`**: thread 0's footprint and `drain`'s writes
apart from worker `i`'s `CURRENT` (`h0U`, `hDU`). -/
theorem hapCur_of {Hz : Nat → Prop} {L : PoolLayout} {p : BitVec 64} {sp : Nat → BitVec 64}
    {Bo K : Nat → BitVec 64 → Prop} {tp box : Nat → BitVec 64} (A : PoolApart L p sp Bo K tp box)
    {Dw : Nat → Nat → BitVec 64 → Prop} {W0 : Nat → BitVec 64 → Prop} {i : Nat}
    (h0U : ∀ m q, Hz m →
      InRange (Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) 8 q → ¬ W0 m q)
    (hDU : ∀ j m q, Hz m → j ≠ i →
      InRange (Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) 8 q → ¬ Dw j m q) :
    ∀ j m, Hz m → j ≠ i →
      ∀ q, InRange (Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) 8 q →
      ¬ PoolWf Hz L.T p sp Bo Dw W0 j m q := by
  rintro j m hm hji q hq (hM | ⟨rfl, hw⟩ | ⟨h1, h2, hw⟩)
  · exact hM hm
  · exact h0U m q hm hq hw
  · exact (workerFoot_cases hw).elim (A.cur i j hji h1 h2 q hq) (hDU j m q hm hji hq)

omit [Host] in
/-- **The table is apart from a starting worker's kept bytes** within the horizon: thread 0's footprint by `hap0`,
another worker's by `hapW`. -/
theorem poolWf_startK {Hz : Nat → Prop} {T : Nat} {p : BitVec 64} {sp : Nat → BitVec 64}
    {Bo K : Nat → BitVec 64 → Prop} {Kb Dw : Nat → Nat → BitVec 64 → Prop} {W0 : Nat → BitVec 64 → Prop}
    {tp : Nat → BitVec 64} {St : Nat → Prop}
    (hap0 : ∀ i m, St i → Hz m → i ≠ 0 → ∀ q, StartK (K i) (tp i) q ∨ Kb i m q → ¬ W0 m q)
    (hapW : ∀ i j m, St i → Hz m → j ≠ i → 1 ≤ j → j < T →
      ∀ q, StartK (K i) (tp i) q ∨ Kb i m q → ¬ WorkerFoot p (sp j) (Bo j) (Dw j m) q)
    {i j m : Nat} (hs : St i) (hN : Hz m) (hji : j ≠ i) {q : BitVec 64}
    (hq : StartK (K i) (tp i) q ∨ Kb i m q) : ¬ PoolWf Hz T p sp Bo Dw W0 j m q := by
  rintro (hM | ⟨rfl, hw⟩ | ⟨h1, h2, hw⟩)
  · exact hM hN
  · exact hap0 i m hs hN (Ne.symm hji) q hq hw
  · exact hapW i j m hs hN hji h1 h2 q hq hw

/-- **Where the workers stand at the horizon `M`** (`pool_feet`'s `hpos`): each worker's premises at the horizon `M`
(`WorkerHyp … M`, with `workerHyp_of` from its `OffHyp … M M`), what its paths not walked leave buffered (`off_foot`)
and its buffer at the run's start (`OffHyp.buf0`) give where it stands at every moment up to `M` (`wpos_upto`), the
pool's invariant holding up to `M` (`poolInv_run_gen` at the horizon `M`, the parking path's `ParkBack` from
`OffHyp`), before the first stop entry of a worker. -/
theorem wpos_at (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) {k : Nat}
    (hp : Placed Closure0Closure1Closure12.code k) (hlib : LibOffProg lib)
    (hl201 : ¬ lib (Host.addrOf (k + 201))) (hl205 : ¬ lib (Host.addrOf (k + 205))) {r : Run (arch lib Call Spawn)}
    {p : BitVec 64} {T M : Nat} (hnw : NoWrap p poolBytes) (hmapE : ∀ m, m ≤ M → Mapped (r.s m).mem (entryAt p) 8)
    (hmapX : ∀ m, m ≤ M → Mapped (r.s m).mem (exitedAt p) 8)
    (hT : ∀ m, Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1)) → r.who m < T)
    {sp cura q56 cv : Nat → BitVec 64} {Bo F : Nat → BitVec 64 → Prop}
    (H : ∀ j, 1 ≤ j → j < T → OffHyp (Call := Call) k r p (sp j) (cura j) (q56 j) (cv j) j (Bo j) (F j) T M M)
    (hW : ∀ j, 1 ≤ j → j < T → WorkerHyp k r p (sp j) (cura j) (q56 j) (cv j) T j M)
    (hT32 : T < 2 ^ 32) (hgen : GenSite r p M) (h0 : PoolAt r p T 0)
    (hsite : ∀ m, m < M → (∀ m' ≤ m, PoolAt r p T m') →
      (∀ m', m' < m → 1 ≤ r.who m' → Step (arch lib Call Spawn) (r.who m') (r.s m') (r.s (m' + 1)) →
        WStep k r p (r.who m') m') → r.who m = 0 →
      Step (arch lib Call Spawn) 0 (r.s m) (r.s (m + 1)) → PoolAt r p T (m + 1))
    (hN : NoStopBefore r T M) :
    ∀ j, 1 ≤ j → j < T →
      WPos (lib := lib) (Call := Call) (Spawn := Spawn) k r p (sp j) (cura j) (q56 j) (cv j) (Bo j) j M := by
  intro j hj hjT
  have hpool : ∀ m' ≤ M, PoolAt r p T m' := fun m' hm' ↦
    poolInv_run_gen hsys hsp hp hlib hl201 hl205 hnw hmapE hmapX hT sp cura q56 cv hW hT32
      (fun i h1 h2 ↦ parkBack_of_off (H i h1 h2)) hgen h0 hsite m' (fun x hx ↦ hN x (by omega)) hm'
  exact wpos_upto hsys hsp hp hlib hnw (hW j hj hjT) (off_foot (H j hj hjT)) (H j hj hjT).buf0
    hl201 hl205 hmapE hmapX hj hjT hpool hN (Nat.le_refl _) M (Nat.le_refl _)

omit [Host] in
/-- A horizon closed downwards holds at every earlier moment. -/
theorem hz_le {Hz : Nat → Prop} (hHd : ∀ m, Hz (m + 1) → Hz m) {m k : Nat} (h : Hz m) (hk : k ≤ m) : Hz k := by
  induction m with
  | zero => obtain rfl := Nat.le_zero.mp hk; exact h
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hk with hk | rfl
    · exact ih (hHd m h) (by omega)
    · exact h

/-- **The table's footprints below `M`**, each with the fact `Ex` carried beside (`pool_feet`'s induction
hypothesis). -/
def FeetBelow (r : Run (arch lib Call Spawn)) (Hz : Nat → Prop) (T : Nat) (p : BitVec 64) (sp : Nat → BitVec 64)
    (Bo : Nat → BitVec 64 → Prop) (Dw : Nat → Nat → BitVec 64 → Prop) (W0 : Nat → BitVec 64 → Prop)
    (Ro : Nat → Nat → BitVec 64 → Prop) (R0 : Nat → BitVec 64 → Prop) (Ex : Nat → Nat → Prop) (M : Nat) : Prop :=
  ∀ j m, m < M → FootAt r j m (PoolWf Hz T p sp Bo Dw W0 j m) (PoolRd Hz T Ro R0 j m) ∧ Ex j m

/-- **The footprint table as one theorem over the run** (POOL-INV): every thread is within `PoolWf` at every move.
Within the horizon `Hz` (closed downwards, `hHd`, and before the first stop entry of a worker, `hHz`; a site takes it
up to the next opening, after which a worker's `drain` runs a job that is not the site's):

- **thread 0** out of its phases with their own rely (`In' 0`) within `W0` (`h0F`: `Site0`/`JointSite` in a
  dispatch, `Thread0Off` outside);
- **a worker** stands at a place of its loop (`hpos`: `wpos_upto` with the pool's invariant up to the move, from
  the footprints before it): at a walked place within its frame, `Bo` and the entry word (`wpos_foot`, with the
  generation and the entry word mapped: `hmapG`, `hmapE`); in `drain`, a phase with its own rely (`hdr`); at its exit
  within `exited` and `Dw` (`hret`: `ret_foot` in the dispatch's window); on a path not walked within its frame and
  `Bo` (`off_footAt` from the run's start for a worker not in its start there, `hOff`;
  `off_foot_park` from a parking, `hPk`), their premises asked at the horizon `M` from the footprints below `M`
  only (the joint induction over time: the parking path's frame and words kept come from the others' footprints);
- **a worker in its start at moment 0** (`St`, `hS`), until it comes back to its loop (`NoEnd`): within what `F j`
  leaves out (`hFB`), quiet on `F j` given its rely (`start_quiet_to`; its frame among its kept bytes, so its own by
  its rely: `hfK`; mapped: `hmapF`; its buffer at moment 0: `hb0`), its rely from the others' footprints apart from
  its kept bytes, count
  and `Kb` (the layout, `hap0` for thread 0 and `hapW` for the workers), the library owning none of them (`hlib`,
  K4), `DTORS` changing only from `0` (`hD`, K1) and mapped (`hmap`, K2);
- **the phases with their own rely** (`In'`, `Rl'`: `drain`, thread 0 at its site's code) by `hA`, `hB`
  (a site's: `site_feet`);
- **a fact `Ex j m` of each thread and move, carried beside** (`FeetBelow`): given by `hA` in those phases, by `hEo`
  out of them (a site's: a thread in `drain` within `drain`'s own footprint, so that the premises below the move
  can hold the counter's bound);
- **a thread from `T` on** takes no step and holds no buffer (`hnone`).

At each move each buffer is within its place's footprint; at moment 0 that is `hb0` for a start, `WPos`'s for the
others (buffers at moment 0 need not be empty: a later dispatch's opening). Each thread reads within `PoolRd`: thread
0 `R0` (`h0F`), a worker `Ro`: at a walked place its loop frame and the pool's two words (`wpos_foot`, `hRw`), in a
start `hRs` and on a path not walked `hrd` (their walks do not track reads: named), at its exit `hret`'s, in `drain`
`hA`'s. -/
theorem pool_feet {r : Run (arch lib Call Spawn)} {k T : Nat} {p : BitVec 64} {Hz : Nat → Prop} {N : Nat}
    (hHz : ∀ m, Hz m → NoStopBefore r T (m + 1)) (hHd : ∀ m, Hz (m + 1) → Hz m) (hHzN : ∀ m, Hz m → m < N)
    (hp : Placed Closure0Closure1Closure12.code k) (hlibP : LibOffProg lib) (hl201 : ¬ lib (Host.addrOf (k + 201)))
    (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hst0 : LabelsAlone ProverX64V3Clmul.DispKit.stopLabels) (hnw : NoWrap p poolBytes)
    {sp cura q56 cv : Nat → BitVec 64} {Bo F K : Nat → BitVec 64 → Prop} {Kb : Nat → Nat → BitVec 64 → Prop}
    {tp : Nat → BitVec 64} {Dw : Nat → Nat → BitVec 64 → Prop} {W0 : Nat → BitVec 64 → Prop}
    {St : Nat → Prop} {In' : Nat → Nat → Prop} {Rl' : Nat → Nat → DataMem → DataMem → Prop}
    {Ro : Nat → Nat → BitVec 64 → Prop} {R0 : Nat → BitVec 64 → Prop} {Ex : Nat → Nat → Prop}
    (h0 : BufsOk (r.s 0))
    (hnone : ∀ j m, T ≤ j → ¬ IS r j m ∧ (r.s m).buf j = [])
    (hpos : ∀ M, FeetBelow r Hz T p sp Bo Dw W0 Ro R0 Ex M →
      Hz M →
      ∀ j, 1 ≤ j → j < T →
        WPos (lib := lib) (Call := Call) (Spawn := Spawn) k r p (sp j) (cura j) (q56 j) (cv j) (Bo j) j M)
    (hmapG : ∀ j m, 1 ≤ j → j < T → m ≤ N → Mapped (Vw r j m) (p + BitVec.ofNat 64 0) 8)
    (hmapE : ∀ j m, 1 ≤ j → j < T → m ≤ N → Mapped (Vw r j m) (p + BitVec.ofNat 64 256) 8)
    -- the paths not walked
    (hOff : ∀ M, FeetBelow r Hz T p sp Bo Dw W0 Ro R0 Ex M → Hz M →
      ∀ j, 1 ≤ j → j < T → ¬ St j →
        ∃ F', OffHyp (Call := Call) k r p (sp j) (cura j) (q56 j) (cv j) j (Bo j) F' T M (M + 1))
    (hPk : ∀ M, FeetBelow r Hz T p sp Bo Dw W0 Ro R0 Ex M → Hz M →
      ∀ j, 1 ≤ j → j < T → OffPark (Call := Call) k r p (sp j) (cura j) (q56 j) (cv j) j (Bo j) T M)
    -- the starts
    (hSt : ∀ j, St j → 1 ≤ j ∧ j < T) (hthr : ∀ j, St j → ((r.s 0).thr j).isSome)
    (hS : ∀ j, St j → StartIn k r p (sp j) (cura j) (q56 j) (tp j) j (F j) (fun m ↦ StartRl (K j) (tp j) (Kb j m)) N)
    (hnf : ∀ j, St j → (wframe (sp j)).toNat + 80 ≤ 2 ^ 64)
    (hfK : ∀ j, St j → ∀ q, InRange (wframe (sp j)) 80 q → K j q)
    (hmapF : ∀ j, St j → ∀ m, m ≤ N → Mapped (Vw r j m) (wframe (sp j)) 80)
    (hFf : ∀ j, St j → ∀ q, F j q → ¬ InRange (wframe (sp j)) 80 q)
    (hFB : ∀ j, St j → ∀ q, ¬ F j q → InRange (wframe (sp j)) 80 q ∨ Bo j q)
    -- the workers' reads: in a start (not tracked by its walks), at a walked place, on a path not walked (not
    -- tracked by its walks)
    (hRs : ∀ j m, St j → Hz m → IS r j m → ∀ t, (r.s m).thr j = some t →
      ∀ q, Reads lib Call t.tb (r.s m).lib t.st ((r.s m).view (arch lib Call Spawn) j) q → Ro j m q)
    (hRw : ∀ j m, 1 ≤ j → j < T → Hz m → ∀ q, InRange (wframe (sp j)) 80 q ∨ InRange (p + BitVec.ofNat 64 0) 8 q ∨
      InRange (p + BitVec.ofNat 64 256) 8 q → Ro j m q)
    (hrd : ∀ j m, 1 ≤ j → j < T → Hz m →
      (∃ n₀, n₀ ≤ m ∧ OffFrom k r p (sp j) (cura j) (q56 j) (cv j) (Bo j) j n₀ ∧
        ∀ m', n₀ < m' → m' ≤ m → ¬ Back k r j m') →
      IS r j m → ∀ t, (r.s m).thr j = some t →
        ∀ q, Reads lib Call t.tb (r.s m).lib t.st ((r.s m).view (arch lib Call Spawn) j) q → Ro j m q)
    (hb0 : ∀ j, St j → BufIn r j 0 fun q ↦ ¬ F j q)
    (hap0 : ∀ i m, St i → Hz m → i ≠ 0 → ∀ q, StartK (K i) (tp i) q ∨ Kb i m q → ¬ W0 m q)
    (hapW : ∀ i j m, St i → Hz m → j ≠ i → 1 ≤ j → j < T →
      ∀ q, StartK (K i) (tp i) q ∨ Kb i m q → ¬ WorkerFoot p (sp j) (Bo j) (Dw j m) q)
    (hlib : ∀ i m, St i → Hz m → ∀ q, (StartK (K i) (tp i) q ∨ Kb i m q) ∨ DtorsB q →
      ¬ Call.own (r.s (m + 1)).lib q)
    (hD : ∀ i m, St i → Hz m → DtorsOnce r i m) (hmap : ∀ i m, St i → Hz m → DtorsMapped r i (m + 1))
    -- `drain`, the exit, thread 0
    (hdr : ∀ j m, 1 ≤ j → j < T → Hz m → (∃ n t₀, n ≤ m ∧ (r.s n).thr j = some t₀ ∧
      AtDrain k (sp j) p (view t₀.st ((r.s n).view (arch lib Call Spawn) j)) ∧
        FirstArr k r p (sp j) (cura j) (q56 j) j n ∧
      ∀ n', n ≤ n' → n' ≤ m → ¬ Ended r j (view t₀.st ((r.s n).view (arch lib Call Spawn) j)).data AtStop n') →
      In' j m)
    (hret : ∀ j m, 1 ≤ j → j < T → Hz m → FeetBelow r Hz T p sp Bo Dw W0 Ro R0 Ex m →
      (∃ t, (r.s m).thr j = some t ∧ t.mode = .run ∧ WReg k (sp j) p 205 t.st ∧
        RetFrom k r p (sp j) (cura j) (q56 j) j m) →
      FootAt r j m (fun q ↦ InRange (exitedAt p) 8 q ∨ Dw j m q) (Ro j m))
    (h0F : ∀ m, Hz m → FeetBelow r Hz T p sp Bo Dw W0 Ro R0 Ex m → ¬ In' 0 m → FootAt r 0 m (W0 m) (R0 m))
    (hEo : ∀ j m, ¬ In' j m → Ex j m)
    (hA : ∀ j M, (∀ m, m < M → In' j m → ¬ IS r j m →
        Rl' j m ((r.s m).view (arch lib Call Spawn) j) ((r.s (m + 1)).view (arch lib Call Spawn) j)) →
      ∀ m, m < M → FeetBelow r Hz T p sp Bo Dw W0 Ro R0 Ex m → In' j m →
        FootAt r j m (PoolWf Hz T p sp Bo Dw W0 j m) (PoolRd Hz T Ro R0 j m) ∧ Ex j m)
    (hB : ∀ i m, FeetBelow r Hz T p sp Bo Dw W0 Ro R0 Ex m → In' i m → ¬ IS r i m →
      (r.who m ≠ i → FootAt r (r.who m) m (PoolWf Hz T p sp Bo Dw W0 (r.who m) m)
        (PoolRd Hz T Ro R0 (r.who m) m) ∧ Ex (r.who m) m) →
      Rl' i m ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i)) :
    ∀ j m, FootAt r j m (PoolWf Hz T p sp Bo Dw W0 j m) (PoolRd Hz T Ro R0 j m) ∧ Ex j m := by
  -- a worker in its start keeps its start's footprint until it first comes back to its loop, before the first stop
  have hall := feet_starts (r := r) (St := St)
    (NoEnd := fun j m ↦ Hz m ∧ ∀ m', 0 < m' → m' ≤ m → ¬ Back k r j m') (K := K) (F := F)
    (Kb := Kb) (tp := tp) (Wf := PoolWf Hz T p sp Bo Dw W0) (Rf := PoolRd Hz T Ro R0) (In' := In') (Rl' := Rl')
    (Gm := FeetBelow r Hz T p sp Bo Dw W0 Ro R0 Ex) h0 hthr
    (fun j m k' h hk ↦ ⟨hz_le hHd h.1 hk, fun m' h1 h2 ↦ h.2 m' h1 (by omega)⟩)
    (fun j m hs hne hR ↦ start_quiet_to hp hlibP hsys hsp hnw (hnf j hs) (hFf j hs) (hHzN m hne.1)
      (fun m' h ↦ hmapF j hs m' (Nat.le_trans h (hHzN m hne.1)))
      (fun m' h ↦ hmapG j m' (hSt j hs).1 (hSt j hs).2 (Nat.le_trans h (hHzN m hne.1))) hst0
      (fun _ _ _ h q hq ↦ (h.1.1 q (hfK j hs q (hq.elim id id))).symm) (hS j hs) hR hne.2
      (fun m' h ↦ hHz m hne.1 m' (by omega) j (hSt j hs).1 (hSt j hs).2) (hHz m hne.1))
    hb0
    (fun j m hs hne q hq ↦ poolWf_worker (hSt j hs).1 (hSt j hs).2
      ((hFB j hs q hq).elim .inl fun h ↦ .inr (.inl h))) (fun j m _ _ hi ↦ hEo j m hi)
    (fun j m hs hne hIS t ht q hq ↦ .inr (.inr ⟨(hSt j hs).1, (hSt j hs).2, hRs j m hs hne.1 hIS t ht q hq⟩))
    (fun i j m hs hne hji q hq ↦ poolWf_startK hap0 hapW hs hne.1 hji hq)
    (fun i m hs hne ↦ hlib i m hs hne.1) (fun i m hs hne ↦ hD i m hs hne.1) (fun i m hs hne ↦ hmap i m hs hne.1)
    (fun _ h ↦ h) hA ?_ hB
  · exact fun j m ↦ hall (m + 1) j m (Nat.lt_succ_self m)
  -- `hC`: a thread out of its start and of the phases with their own rely
  intro j m hg hnS hnIn
  refine ⟨?_, hEo j m hnIn⟩
  by_cases hm : Hz m
  swap
  · -- past the horizon the footprint is every byte
    exact ⟨fun _ ↦ ⟨fun q hq ↦ (hq.1 (.inl hm)).elim, fun _ _ ↦ .inr fun _ _ h ↦ h (.inl hm)⟩,
      fun _ _ _ _ _ ↦ .inl hm, fun _ _ _ _ ↦ .inl hm⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact (h0F m hm hg hnIn).mono (fun q h ↦ .inr (.inl ⟨rfl, h⟩)) fun _ h ↦ .inr (.inl ⟨rfl, h⟩)
  by_cases hjT : j < T
  swap
  · obtain ⟨hnis, hbe⟩ := hnone j m (by omega)
    exact ⟨fun h ↦ absurd h hnis, fun h ↦ absurd h hnis, fun e he ↦ by simp [hbe] at he⟩
  have hW : ∀ {Wr : BitVec 64 → Prop}, (∀ q, Wr q → WorkerFoot p (sp j) (Bo j) (Dw j m) q) →
      FootAt r j m Wr (Ro j m) → FootAt r j m (PoolWf Hz T p sp Bo Dw W0 j m) (PoolRd Hz T Ro R0 j m) :=
    fun hWr h ↦ h.mono (fun q hq ↦ poolWf_worker hj hjT (hWr q hq)) fun _ h ↦ .inr (.inr ⟨hj, hjT, h⟩)
  have hst : ∀ n₀, n₀ ≤ m → ¬ StopAt r j n₀ := fun n₀ hn ↦ hHz m hm n₀ (by omega) j hj hjT
  rcases wpos_foot hsys hsp hp hlibP hl201 hnw (hmapG j m hj hjT (hHzN m hm).le) (hmapE j m hj hjT (hHzN m hm).le)
      (hpos m hg hm j hj hjT) with h | h | h | ⟨n₀, hle, hs⟩ | ⟨n₀, hle, hfrom, hnb⟩
  · -- a walked place
    exact hW (Wr := fun q ↦ InRange (wframe (sp j)) 80 q ∨ Bo j q ∨ InRange (entryAt p) 8 q)
      (fun q hq ↦ hq.elim .inl fun h ↦ h.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl h)))
      (h.mono (fun _ h ↦ h) (hRw j m hj hjT hm))
  · exact absurd (hdr j m hj hjT hm h) hnIn
  · exact hW (Wr := fun q ↦ InRange (exitedAt p) 8 q ∨ Dw j m q)
      (fun q hq ↦ hq.elim (fun h ↦ .inr (.inr (.inr (.inl h)))) fun h ↦ .inr (.inr (.inr (.inr h))))
      (hret j m hj hjT hm hg h)
  · exact absurd hs (hst n₀ hle)
  · -- a path not walked
    rcases hfrom with ⟨rfl, hW0⟩ | ⟨t₀, ht₀, hw, hR, h64, hb, hX⟩
    · by_cases hs : St j
      · exact (hnS ⟨hs, hm, hnb⟩).elim
      obtain ⟨F', H⟩ := hOff m hg hm j hj hjT hs
      exact hW (Wr := fun q ↦ InRange (wframe (sp j)) 80 q ∨ Bo j q) (fun q hq ↦ hq.elim .inl fun h ↦ .inr (.inl h))
        (off_footAt (Wo := fun q ↦ InRange (wframe (sp j)) 80 q ∨ Bo j q) (Ro := Ro j m) H (fun _ h ↦ h)
          (fun ⟨n₀, h1, h2⟩ ↦ hst n₀ h1 h2) (hHz m hm) (Nat.le_refl m) (Nat.lt_succ_self m)
          (hrd j m hj hjT hm ⟨0, Nat.zero_le _, .inl ⟨rfl, hW0⟩, hnb⟩) ⟨0, Nat.zero_le _, .inl ⟨rfl, hW0⟩, hnb⟩)
    · have hf := off_foot_park (hPk m hg hm j hj hjT) hle ht₀ hw hR h64 hX hb hnb (fun m' _ h ↦ hst m' h)
        (hHz m hm) (Nat.le_refl m)
      exact hW (Wr := fun q ↦ InRange (wframe (sp j)) 80 q ∨ Bo j q) (fun q hq ↦ hq.elim .inl fun h ↦ .inr (.inl h))
        ⟨hf.wr, hrd j m hj hjT hm ⟨n₀, hle, .inr ⟨t₀, ht₀, hw, hR, h64, hb, hX⟩, hnb⟩, hf.buf⟩

end

end ProverAsm.Threads.Pool
