import ProverX64V3Clmul.Runtime.Threads.Pool.StartFeet
import ProverX64V3Clmul.Runtime.Threads.Pool.Mapped
import ProverX64V3Clmul.Runtime.Threads.Pool.Table

/-!
# The parking path's premises at the pool's layout `L` (threads, step 2: POOL-INV items (b) and (c))

`OffHyp.park` asks, at each parking of worker `i`, `ParkPool`: `ParkRun` (the library and the run) and its layout
`ParkLay` (`ParkRun.pool`). Here both at the pool's layout `L` (`cur := L.record i`, `wp := L.wp`,
`tb := (L.tls i).1`, `off := L.errnoOff`, the stack's region `L.stack i`):

- (c) `ParkLayAt L rt i num sp0`: `ParkLay` at the loop's data that `L` fixes (RSP `sp0 - 376`, the pool `L.p`,
  `CURRENT`'s address in the worker's block, `q56 = 3 * num`). It is layout: an obligation of the end theorem on `L`,
  as `IdleView.idle`, proved with `L` fixed by the setup's real layout. `parkPool_at`: with `ParkRun` it gives
  `ParkPool` at any remembered generation.
- (b) `parkRun_of`: `ParkRun` from
  - the library's contracts (`LibModel` at `L.errnoOff`: `FutexCalls`, `ErrnoCalls`);
  - the library owning none of the threads' own bytes (`OwnApart (ThreadsOwn L)`, so `ParkLg`), its states in
    order;
  - the whole pool's footprints (POOL-INV): the other threads' footprints off the worker's stack, so the loop frame
    is its own (`frame`); off the `Thread`'s count, so the others keep it (`kc`, K3); and no footprint and no library
    state holding the pool's array word, so it keeps its value (`arr`);
  - the count's base at the parking (`cnt0`, K7: the array's handle and `CURRENT`'s reference) and no library state
    owning the count (K4). Along the parking path the count is then that base plus the clone the path holds, by the
    path's own steps (`Pool/Off.lean`'s `PPos`, `cut_step`: its `lock incq` at 83 and `lock decq` at 89);
  - `CURRENT` the `Thread` plus 16 at the parking (`hc0`), the other threads' footprints off it (`hapCur`: only the
    worker writes its `CURRENT`, in its start) and no library state owning it (it is in the worker's thread-local
    block, `hcT`, so `OwnApart`); the path's own steps only load it (`ParkHyp.curF`);
  - a named clause of the whole pool's invariant (`ParkInv`): the parking path's bytes mapped before the first stop
    (K2, `parkInv_of` from `Pool/Mapped.lean`'s `mapInv_run`).
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.Lift (IS)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)}

/-! ## (c) the layout at `L` -/

/-- **The parking path's layout at the pool's layout `L`** (POOL-INV (c)), for worker `i` with number `num` whose
start was entered with RSP `sp0`: `ParkLay` at its loop's RSP `sp0 - 376`, the pool `L.p`, `CURRENT`'s address in its
block `(L.tls i).1`, `q56 = 3 * num`, its `Thread` `L.record i`, the array `L.wp`, its `errno` word `L.errnoOff`
from its block, its stack `L.stack i`. It does not read the remembered generation. An obligation of the end theorem
on `L`, as `IdleView.idle`. -/
def ParkLayAt (L : PoolLayout) (rt : Runtime) (i num : Nat) (sp0 : BitVec 64) : Prop :=
  ParkLay ⟨sp0 - 376#64, L.p, Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel), BitVec.ofNat 64 (3 * num), 0#64⟩
    rt (L.record i) L.wp (L.tls i).1 L.errnoOff (L.stack i)

/-- **`ParkPool` at `L`** (POOL-INV (c) with (b)): `ParkRun` at the loop's data that `L` fixes, at any remembered
generation `w64`, and `ParkLayAt`. -/
theorem parkPool_at {k : Nat} {L : PoolLayout} {rt : Runtime} {i num n₀ T N : Nat} {sp0 w64 : BitVec 64}
    (P : ParkRun Call k r i ⟨sp0 - 376#64, L.p, Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel),
      BitVec.ofNat 64 (3 * num), w64⟩ rt (L.record i) L.wp (L.tls i).1 L.errnoOff n₀ T N)
    (Y : ParkLayAt L rt i num sp0) :
    ParkPool Call k r i ⟨sp0 - 376#64, L.p, Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel),
      BitVec.ofNat 64 (3 * num), w64⟩ rt (L.record i) L.wp (L.tls i).1 L.errnoOff n₀ T N := by
  unfold ParkLayAt at Y
  exact P.pool (s := L.stack i) ⟨Y.nwP, Y.nwS, Y.stack, Y.pool, Y.aFlag, Y.aCura, Y.aCount, Y.aPark, Y.aErrno,
    Y.palign, Y.cur2, Y.al, Y.cnt, Y.cur⟩

/-! ## (b) the run at `L` -/

omit [Host] in
/-- **The stack at a parking lies in the stack's region `s`** (`StackIn`). -/
theorem stackR_in {f : PF} {rt : Runtime} {s : BitVec 64 × Nat} (hs : StackIn f rt s)
    {q : BitVec 64} (h : StackR f rt q) : InRange s.1 s.2 q := by
  unfold StackIn at hs
  have hb : (BitVec.ofNat 64 rt.budget).toNat = rt.budget := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hsub : (wframe f.sp - BitVec.ofNat 64 rt.budget).toNat = (wframe f.sp).toNat - rt.budget := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hb]; omega), hb]
  unfold StackR at h
  generalize wframe f.sp - BitVec.ofNat 64 rt.budget = b at h hsub
  generalize wframe f.sp = w at hs hsub
  simp only [InRange] at h ⊢
  bv_omega

/-- **A move keeps `X` on worker `i`'s view** when the mover's footprint at it is apart from `X` and the library after
it owns no byte of `X`: thread `i`'s own step by its `FootAt`, another move by `keep_other_any`. -/
theorem keeps_move_feet (h0 : BufsOk (r.s 0)) {i m : Nat} (hthr : ((r.s m).thr i).isSome)
    {X Wr Rd : BitVec 64 → Prop} (hf : FootAt r (r.who m) m Wr Rd) (hX : ∀ q, X q → ¬ Wr q)
    (hlib : ∀ q, X q → ¬ Call.own (r.s (m + 1)).lib q) :
    Lift.Keeps X ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i) := by
  by_cases hIS : IS r i m
  · obtain ⟨hw, hs⟩ := hIS
    subst hw
    exact fun q hq ↦ (hf.wr ⟨rfl, hs⟩).1 q ⟨hX q hq, hlib q hq⟩
  · exact keep_other_any hthr hIS (fun _ hs q hq ↦ (hf.wr ⟨rfl, hs⟩).1 q ⟨hX q hq, hlib q hq⟩) (fun _ ↦ hlib)
      (fun _ e he y hy hq ↦ hX _ hq (hf.buf e he y hy)) fun _ hfl ↦ self_keeps h0 hfl

/-- Bytes kept at every move before `M` are kept from the run's start up to `M`. -/
theorem keeps_run {i M : Nat} {X : BitVec 64 → Prop}
    (h : ∀ m, m < M →
      Lift.Keeps X ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i)) :
    ∀ m, m ≤ M → Lift.Keeps X ((r.s 0).view (arch lib Call Spawn) i) ((r.s m).view (arch lib Call Spawn) i)
  | 0, _ => fun _ _ ↦ rfl
  | m + 1, hm => fun q hq ↦ (h m (by omega) q hq).trans (keeps_run h m (by omega) q hq)

variable (Call) in
/-- **The whole pool's invariant on worker `i`'s parking bytes** (POOL-INV, named clauses): the parking path's bytes
mapped on its view at every moment before the first stop entry of a worker of the `T` threads (K2: the loop frame
and the stack budget below it, the pool's length and generation, the parked flag, `CURRENT`, the `Thread`'s count
and parker, the `errno` word; nothing is said after the first stop, where a thread may call the library outside
its contracts). `CURRENT` and the count are not here: the parking path carries them (`Pool/Off.lean`'s `ppos_run`,
`Cnt`). -/
structure ParkInv (r : Run (arch lib Call Spawn)) (i : Nat) (f : PF) (rt : Runtime) (cur wp tb off : BitVec 64)
    (T : Nat) : Prop where
  mapF : ∀ m, NoStopBefore r T m → Mapped (Vw r i m) (wframe f.sp) 80
  len : ∀ m, NoStopBefore r T m → Mapped (Vw r i m) (f.p + BitVec.ofNat 64 584) 8
  gen : ∀ m, NoStopBefore r T m → Mapped (Vw r i m) (f.p + BitVec.ofNat 64 0) 8
  mFlag : ∀ m, NoStopBefore r T m → Mapped (Vw r i m) (wp + f.q56 * 8#64 + 16#64) 1
  mCura : ∀ m, NoStopBefore r T m → Mapped (Vw r i m) f.cura 8
  mCount : ∀ m, NoStopBefore r T m → Mapped (Vw r i m) cur 8
  mPark : ∀ m, NoStopBefore r T m → Mapped (Vw r i m) (cur + 40#64) 4
  mErrno : ∀ m, NoStopBefore r T m → Mapped (Vw r i m) (tb + off) 4
  stk : ∀ m, NoStopBefore r T m → Mapped (Vw r i m) (wframe f.sp - BitVec.ofNat 64 rt.budget) rt.budget

/-! ## `ParkInv` from the pool's clauses: K2 (mappings) and `CURRENT` from the parking on -/

/-- **K2 on worker `i`'s view, before the first stop**: the `n` bytes at `a`, all of `X`, are mapped at `m`, when `X`
is mapped in memory at the run's start with no buffered entry unmapping it (`MapInv`), the library owns none of it
in any state (the stack and the thread-local block by `OwnApart (ThreadsOwn L)`; the pool, the array and the
`Thread` are live blocks, never freed, so not the allocator's by `AllocCalls`), and each library step before the
first stop keeps it mapped (`LibKeepsAt`: each thread calls the library only under its contracts, which keep data
memory, `Pool/Mapped.lean`). -/
theorem mapped_upto {X : BitVec 64 → Prop} {T : Nat} (h0 : MapInv X (r.s 0))
    (hown : ∀ m q, X q → ¬ Call.own (r.s m).lib q)
    (hL : ∀ m, NoStopBefore r T (m + 1) → LibKeepsAt lib Call Spawn r X m) {i m : Nat} (hN : NoStopBefore r T m)
    {a : BitVec 64} {n : Nat} (hn : n ≤ 2 ^ 64) (hX : ∀ q, InRange a n q → X q) : Mapped (Vw r i m) a n :=
  fun j hj ↦ (mapInv_run h0 (fun m' _ ↦ hown (m' + 1)) (fun m' hm' ↦ hL m' fun x hx ↦ hN x (by omega)) m
    (Nat.le_refl _)).view i (hX _ (LibcWitness.inRange_ofNat hj hn))

/-- **The parking path's bytes that `ParkInv` asks mapped**: the loop frame, the pool's length and generation, the
parked flag, `CURRENT`, the `Thread`'s count and parker, the `errno` word and the stack budget below the frame. -/
def ParkMapB (f : PF) (rt : Runtime) (cur wp tb off q : BitVec 64) : Prop :=
  InRange (wframe f.sp) 80 q ∨ InRange (f.p + BitVec.ofNat 64 584) 8 q ∨ InRange (f.p + BitVec.ofNat 64 0) 8 q ∨
    InRange (wp + f.q56 * 8#64 + 16#64) 1 q ∨ InRange f.cura 8 q ∨ InRange cur 8 q ∨ InRange (cur + 40#64) 4 q ∨
    InRange (tb + off) 4 q ∨ InRange (wframe f.sp - BitVec.ofNat 64 rt.budget) rt.budget q

variable (Call) in
/-- **`ParkInv` from the pool's clauses**: the mappings (K2, `mapped_upto`) from the parking bytes mapped in memory
at the run's start with no buffered entry unmapping them (`h0`), none of them the library's (`hown`), each library
step before the first stop keeping them mapped (`hL`). -/
theorem parkInv_of {i T : Nat} {f : PF} {rt : Runtime} {cur wp tb off : BitVec 64}
    (h0 : MapInv (ParkMapB f rt cur wp tb off) (r.s 0))
    (hown : ∀ m q, ParkMapB f rt cur wp tb off q → ¬ Call.own (r.s m).lib q)
    (hL : ∀ m, NoStopBefore r T (m + 1) → LibKeepsAt lib Call Spawn r (ParkMapB f rt cur wp tb off) m)
    (hb : rt.budget ≤ 2 ^ 64) : ParkInv Call r i f rt cur wp tb off T where
  mapF _ hN := mapped_upto h0 hown hL hN (by decide) fun _ h ↦ .inl h
  len _ hN := mapped_upto h0 hown hL hN (by decide) fun _ h ↦ .inr (.inl h)
  gen _ hN := mapped_upto h0 hown hL hN (by decide) fun _ h ↦ .inr (.inr (.inl h))
  mFlag _ hN := mapped_upto h0 hown hL hN (by decide) fun _ h ↦ .inr (.inr (.inr (.inl h)))
  mCura _ hN := mapped_upto h0 hown hL hN (by decide) fun _ h ↦ .inr (.inr (.inr (.inr (.inl h))))
  mCount _ hN := mapped_upto h0 hown hL hN (by decide) fun _ h ↦ .inr (.inr (.inr (.inr (.inr (.inl h)))))
  mPark _ hN := mapped_upto h0 hown hL hN (by decide) fun _ h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
  mErrno _ hN := mapped_upto h0 hown hL hN (by decide) fun _ h ↦
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
  stk _ hN := mapped_upto h0 hown hL hN hb fun _ h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))

/-- **`ParkRun` at the pool's layout `L`** (POOL-INV (b)): the library's contracts from `LibModel` (`FutexCalls`,
`ErrnoCalls` at `L.errnoOff`); `ParkLg` from `OwnApart (ThreadsOwn L)`, the stack at a parking being in `L.stack i`
(`ParkLay`'s `StackIn`) and the library's states in order; the loop frame its own from the other threads' footprints
off `L.stack i` (`hapS`); the count kept by the others, no footprint and no library state holding it (`hapC`,
`hcown`, K3 and K4), and its base at the parking (`hcnt0`, K7); the array word's value from its value at the run's
start, no footprint and no library state holding it (`hapA`, `hlibA`); the rest from `ParkInv`. The footprints and
their apartness are asked only
before the first stop entry of a worker (`NoStopBefore r L.T`) and below the horizon `N` (the joint induction knows
them only below the move it is at), as `pool_feet` gives them (`PoolWf`, with `hapS_of`, `hapA_of`, `hapC_of` and
`hapCur_of`). `CURRENT` from its value at the parking (`hc0`), kept by the others
(`hapCur`), in the worker's thread-local block (`hcT`), so no library state owns it. -/
theorem parkRun_of {k : Nat} {L : PoolLayout} {rt : Runtime} {i n₀ N : Nat} {f : PF} {cur : BitVec 64}
    (hp : Placed Closure0Closure1Closure12.code k) (hlib : LibOffProg lib) (hsys : lib (Kraken.label! "syscall"))
    (herr : lib (Kraken.label! "__errno_location"))
    (hne : Kraken.label! "__errno_location" ≠ Kraken.label! "syscall")
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hns : ∀ tb g st g' st' o, Spawn tb g st g' st' o →
      st.pc ≠ Kraken.label! "syscall" ∧ st.pc ≠ Kraken.label! "__errno_location")
    (stops : LabelsAlone ProverX64V3Clmul.DispKit.stopLabels)
    (hLM : LibModel rt Call lib L.errnoOff) (hOA : OwnApart Call (ThreadsOwn L)) (hok : ∀ m, Call.ok (r.s m).lib)
    (hiT : i < L.T) (hY : ParkLay f rt cur L.wp (L.tls i).1 L.errnoOff (L.stack i))
    (h0 : BufsOk (r.s 0)) (hthr0 : ((r.s 0).thr i).isSome)
    {Wf : Nat → Nat → BitVec 64 → Prop} (hf : ∀ j m, m < N → FootAt r j m (Wf j m) (fun _ ↦ True))
    (hapS : ∀ j m, NoStopBefore r L.T (m + 1) → m < N → j ≠ i → ∀ q, InRange (L.stack i).1 (L.stack i).2 q →
      ¬ Wf j m q)
    (hapA : ∀ j m, NoStopBefore r L.T (m + 1) → m < N → ∀ q, InRange (f.p + BitVec.ofNat 64 576) 8 q →
      ¬ Wf j m q)
    (hlibA : ∀ m q, InRange (f.p + BitVec.ofNat 64 576) 8 q → ¬ Call.own (r.s (m + 1)).lib q)
    (harr0 : WordAt (Vw r i 0) (f.p + BitVec.ofNat 64 576) 8 L.wp.toNat)
    (hapC : ∀ j m, NoStopBefore r L.T (m + 1) → m < N → j ≠ i → ∀ q, InRange cur 8 q → ¬ Wf j m q)
    (hcown : ∀ m q, InRange cur 8 q → ¬ Call.own (r.s m).lib q)
    (hcnt0 : ∃ x, WordAt (Vw r i n₀) cur 8 x ∧ 2 ≤ x ∧ x + 2 < 2 ^ 63)
    (hc0 : WordAt (Vw r i n₀) f.cura 8 (cur + 16#64).toNat)
    (hapCur : ∀ j m, NoStopBefore r L.T (m + 1) → m < N → j ≠ i → ∀ q, InRange f.cura 8 q → ¬ Wf j m q)
    (hcT : ∀ q, InRange f.cura 8 q → InRange (L.tls i).1 (L.tls i).2 q)
    (I : ParkInv Call r i f rt cur L.wp (L.tls i).1 L.errnoOff L.T) :
    ParkRun Call k r i f rt cur L.wp (L.tls i).1 L.errnoOff n₀ L.T N := by
  obtain ⟨_, _, hC⟩ := hLM
  have hnf : (wframe f.sp).toNat + 80 ≤ 2 ^ 64 := by
    have := hY.stack.2; have := hY.nwS; unfold NoWrap at *; omega
  have hstk : ∀ q, StackR f rt q → InRange (L.stack i).1 (L.stack i).2 q := fun _ h ↦ stackR_in hY.stack h
  have hfr : ∀ q, InRange (wframe f.sp) 80 q → InRange (L.stack i).1 (L.stack i).2 q :=
    fun q h ↦ hstk q (stackR_of hnf (.inr h))
  have hown : ∀ g q, InRange (L.stack i).1 (L.stack i).2 q → ¬ Call.own g q :=
    fun g q h ↦ hOA g q ⟨i, hiT, .inl h⟩
  have hcurown : ∀ g q, InRange f.cura 8 q → ¬ Call.own g q := fun g q h ↦ hOA g q ⟨i, hiT, .inr (.inl (hcT q h))⟩
  exact {
    hp, hlib, hsys, herr, hne, hsp, hns, stops
    FC := hC.futex
    EC := hC.errno
    mapF := I.mapF
    frame := fun m hN hmN hn q hq ↦ by
      have hq' : InRange (wframe f.sp) 80 q := hq.elim id id
      refine (keep_other_any (thr_some_run r hthr0 m) hn
        (fun hw hs q' hq' ↦ ((hf _ m hmN).wr ⟨rfl, hs⟩).1 q'
          ⟨hapS _ m hN hmN hw q' (hfr q' hq'), hown _ q' (hfr q' hq')⟩)
        (fun _ q' hq' ↦ hown _ q' (hfr q' hq'))
        (fun hw e he y hy hq' ↦ hapS _ m hN hmN hw _ (hfr _ hq') ((hf _ m hmN).buf e he y hy))
        (fun _ hfl ↦ self_keeps h0 hfl) q hq').symm
    lg := fun m ↦ ⟨hok m, fun q hq ↦ hq.elim (fun h ↦ hown _ q (hstk q h))
      fun h ↦ hOA _ q ⟨i, hiT, .inr (.inr h)⟩⟩
    len := I.len
    gen := I.gen
    arr := fun m hN (hmN : m ≤ N) ↦ harr0.of_agree fun j hj ↦ keeps_run (fun m' hm' ↦ keeps_move_feet h0
      (thr_some_run r hthr0 m') (hf _ m' (by omega)) (hapA _ m' (fun x hx ↦ hN x (by omega)) (by omega)) (hlibA m')) m
      (Nat.le_refl _) _ (LibcWitness.inRange_ofNat hj (by decide))
    cura0 := hc0
    kcur := fun m _ hN hmN hn q hq ↦ keep_other_any (thr_some_run r hthr0 m) hn
      (fun hw hs q' hq' ↦ ((hf _ m hmN).wr ⟨rfl, hs⟩).1 q' ⟨hapCur _ m hN hmN hw q' hq', hcurown _ q' hq'⟩)
      (fun _ q' hq' ↦ hcurown _ q' hq')
      (fun hw e he y hy hq' ↦ hapCur _ m hN hmN hw _ hq' ((hf _ m hmN).buf e he y hy))
      (fun _ hfl ↦ self_keeps h0 hfl) q hq
    curown := fun m q hq ↦ hcurown _ q hq
    cnt0 := hcnt0
    kc := fun m _ hN hmN hn q hq ↦ keep_other_any (thr_some_run r hthr0 m) hn
      (fun hw hs q' hq' ↦ ((hf _ m hmN).wr ⟨rfl, hs⟩).1 q' ⟨hapC _ m hN hmN hw q' hq', hcown _ q' hq'⟩)
      (fun _ q' hq' ↦ hcown _ q' hq')
      (fun hw e he y hy hq' ↦ hapC _ m hN hmN hw _ hq' ((hf _ m hmN).buf e he y hy))
      (fun _ hfl ↦ self_keeps h0 hfl) q hq
    cown := hcown
    mFlag := I.mFlag
    mCura := I.mCura
    mCount := I.mCount
    mPark := I.mPark
    mErrno := I.mErrno
    stk := I.stk }

/-- `ParkLayAt` at any remembered generation `w64`: the layout does not read it. -/
theorem ParkLayAt.lay {L : PoolLayout} {rt : Runtime} {i num : Nat} {sp0 : BitVec 64} (hY : ParkLayAt L rt i num sp0)
    (w64 : BitVec 64) :
    ParkLay ⟨sp0 - 376#64, L.p, Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel), BitVec.ofNat 64 (3 * num),
      w64⟩ rt (L.record i) L.wp (L.tls i).1 L.errnoOff (L.stack i) := by
  unfold ParkLayAt at hY
  exact ⟨hY.nwP, hY.nwS, hY.stack, hY.pool, hY.aFlag, hY.aCura, hY.aCount, hY.aPark, hY.aErrno, hY.palign,
    hY.cur2, hY.al, hY.cnt, hY.cur⟩

/-- At `ParkLayAt`, the loop frame does not wrap. -/
theorem ParkLayAt.nwF {L : PoolLayout} {rt : Runtime} {i num : Nat} {sp0 : BitVec 64}
    (hY : ParkLayAt L rt i num sp0) : (wframe (sp0 - 376#64)).toNat + 80 ≤ 2 ^ 64 := by
  have h1 : (wframe (sp0 - 376#64)).toNat + 80 ≤ (L.stack i).1.toNat + (L.stack i).2 := (hY.lay 0#64).stack.2
  have h2 : NoWrap (L.stack i).1 (L.stack i).2 := (hY.lay 0#64).nwS
  unfold NoWrap at h2
  omega

/-- At `ParkLayAt`, the loop frame lies in the worker's stack. -/
theorem ParkLayAt.frame_in {L : PoolLayout} {rt : Runtime} {i num : Nat} {sp0 : BitVec 64}
    (hY : ParkLayAt L rt i num sp0) {q : BitVec 64} (h : InRange (wframe (sp0 - 376#64)) 80 q) :
    InRange (L.stack i).1 (L.stack i).2 q :=
  stackR_in (f := ⟨sp0 - 376#64, L.p, Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel),
    BitVec.ofNat 64 (3 * num), 0#64⟩) (hY.lay 0#64).stack (stackR_of hY.nwF (.inr h))

/-- At `ParkLayAt`, the loop frame is apart from the pool (the stack is). -/
theorem ParkLayAt.apart {L : PoolLayout} {rt : Runtime} {i num : Nat} {sp0 : BitVec 64}
    (hY : ParkLayAt L rt i num sp0) : Apart (wframe (sp0 - 376#64)) 80 L.p poolBytes := by
  have h1 : (L.stack i).1.toNat + rt.budget ≤ (wframe (sp0 - 376#64)).toNat ∧
      (wframe (sp0 - 376#64)).toNat + 80 ≤ (L.stack i).1.toNat + (L.stack i).2 := (hY.lay 0#64).stack
  have h2 : Apart (L.stack i).1 (L.stack i).2 L.p poolBytes := (hY.lay 0#64).pool
  unfold Apart at h2 ⊢
  omega

variable (Call) in
/-- **What the parking path of worker `i` at the pool's layout `L` asks of the pool, at the horizon `N`**
(`parkRun_of`'s premises but the count's base and `CURRENT`'s value, which are each parking's): the loop and the
library (`hp` … `stops`), the library's contracts and states (`hLM`, `hOA`, `hok`), the layout (`hY`), the buffers
at the run's start (`h0`), the worker's thread (`hthr0`), the footprints `Wf` below `N` (`hf`) and their apartness
before the first stop (`hapS`, `hapA`, `hapC`, `hapCur`), the array word (`hlibA`, `harr0`), the count off the
library (`hcown`), `CURRENT` in the worker's block (`hcT`), K2 (`hI`). -/
structure ParkFeet (k : Nat) (r : Run (arch lib Call Spawn)) (L : PoolLayout) (rt : Runtime) (i num N : Nat)
    (sp0 : BitVec 64) (Wf : Nat → Nat → BitVec 64 → Prop) : Prop where
  hp : Placed Closure0Closure1Closure12.code k
  hlib : LibOffProg lib
  hsys : lib (Kraken.label! "syscall")
  herr : lib (Kraken.label! "__errno_location")
  hne : Kraken.label! "__errno_location" ≠ Kraken.label! "syscall"
  hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc
  hns : ∀ tb g st g' st' o, Spawn tb g st g' st' o →
    st.pc ≠ Kraken.label! "syscall" ∧ st.pc ≠ Kraken.label! "__errno_location"
  stops : LabelsAlone ProverX64V3Clmul.DispKit.stopLabels
  hLM : LibModel rt Call lib L.errnoOff
  hOA : OwnApart Call (ThreadsOwn L)
  hok : ∀ m, Call.ok (r.s m).lib
  hiT : i < L.T
  hY : ParkLayAt L rt i num sp0
  h0 : BufsOk (r.s 0)
  hthr0 : ((r.s 0).thr i).isSome
  hf : ∀ j m, m < N → FootAt r j m (Wf j m) (fun _ ↦ True)
  hapS : ∀ j m, NoStopBefore r L.T (m + 1) → m < N → j ≠ i → ∀ q, InRange (L.stack i).1 (L.stack i).2 q →
    ¬ Wf j m q
  hapA : ∀ j m, NoStopBefore r L.T (m + 1) → m < N → ∀ q, InRange (L.p + BitVec.ofNat 64 576) 8 q →
    ¬ Wf j m q
  hlibA : ∀ m q, InRange (L.p + BitVec.ofNat 64 576) 8 q → ¬ Call.own (r.s (m + 1)).lib q
  harr0 : WordAt (Vw r i 0) (L.p + BitVec.ofNat 64 576) 8 L.wp.toNat
  hapC : ∀ j m, NoStopBefore r L.T (m + 1) → m < N → j ≠ i → ∀ q, InRange (L.record i) 8 q → ¬ Wf j m q
  hcown : ∀ m q, InRange (L.record i) 8 q → ¬ Call.own (r.s m).lib q
  hapCur : ∀ j m, NoStopBefore r L.T (m + 1) → m < N → j ≠ i →
    ∀ q, InRange (Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) 8 q → ¬ Wf j m q
  hcT : ∀ q, InRange (Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) 8 q →
    InRange (L.tls i).1 (L.tls i).2 q
  hI : ∀ w64, ParkInv Call r i ⟨sp0 - 376#64, L.p, Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel),
    BitVec.ofNat 64 (3 * num), w64⟩ rt (L.record i) L.wp (L.tls i).1 L.errnoOff L.T

/-- **`ParkFeet` at a later horizon** from the footprints below it and their apartness there: the other fields are
static, so `ParkFeet` at horizon 0 (whose `hf`, `hapS`, `hapA`, `hapC`, `hapCur` are empty) gives it at `N`. -/
theorem ParkFeet.up {k : Nat} {L : PoolLayout} {rt : Runtime} {i num N : Nat} {sp0 : BitVec 64}
    {Wf : Nat → Nat → BitVec 64 → Prop} (P : ParkFeet Call k r L rt i num 0 sp0 Wf)
    (hf : ∀ j m, m < N → FootAt r j m (Wf j m) (fun _ ↦ True))
    (hapS : ∀ j m, NoStopBefore r L.T (m + 1) → m < N → j ≠ i → ∀ q, InRange (L.stack i).1 (L.stack i).2 q →
      ¬ Wf j m q)
    (hapA : ∀ j m, NoStopBefore r L.T (m + 1) → m < N → ∀ q, InRange (L.p + BitVec.ofNat 64 576) 8 q →
      ¬ Wf j m q)
    (hapC : ∀ j m, NoStopBefore r L.T (m + 1) → m < N → j ≠ i → ∀ q, InRange (L.record i) 8 q → ¬ Wf j m q)
    (hapCur : ∀ j m, NoStopBefore r L.T (m + 1) → m < N → j ≠ i →
      ∀ q, InRange (Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) 8 q → ¬ Wf j m q) :
    ParkFeet Call k r L rt i num N sp0 Wf :=
  { P with hf := hf, hapS := hapS, hapA := hapA, hapC := hapC, hapCur := hapCur }

/-- **`ParkPool` at a parking `n₀`** from `ParkFeet`, the count's base and `CURRENT`'s value there
(`parkRun_of`, `parkPool_at`), at any remembered generation `w64`. -/
theorem ParkFeet.pool {k : Nat} {L : PoolLayout} {rt : Runtime} {i num N : Nat} {sp0 : BitVec 64}
    {Wf : Nat → Nat → BitVec 64 → Prop} (P : ParkFeet Call k r L rt i num N sp0 Wf) {n₀ : Nat} (w64 : BitVec 64)
    (hcnt : ∃ x, WordAt (Vw r i n₀) (L.record i) 8 x ∧ 2 ≤ x ∧ x + 2 < 2 ^ 63)
    (hc0 : WordAt (Vw r i n₀) (Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) 8 (L.record i + 16#64).toNat) :
    ParkPool Call k r i ⟨sp0 - 376#64, L.p, Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel),
      BitVec.ofNat 64 (3 * num), w64⟩ rt (L.record i) L.wp (L.tls i).1 L.errnoOff n₀ L.T N :=
  parkPool_at (parkRun_of P.hp P.hlib P.hsys P.herr P.hne P.hsp P.hns P.stops P.hLM P.hOA P.hok P.hiT
    (P.hY.lay w64) P.h0 P.hthr0 P.hf P.hapS P.hapA P.hlibA P.harr0 P.hapC P.hcown hcnt hc0 P.hapCur P.hcT (P.hI _))
    P.hY

/-- **The loop frame is the worker's own**, before the first stop and below `N`: the others' footprints are off its
stack (`hapS`) and no library state owns it (`OwnApart`), as `parkRun_of`'s `frame`. -/
theorem ParkFeet.frame {k : Nat} {L : PoolLayout} {rt : Runtime} {i num N : Nat} {sp0 : BitVec 64}
    {Wf : Nat → Nat → BitVec 64 → Prop} (P : ParkFeet Call k r L rt i num N sp0 Wf) :
    ∀ m, NoStopBefore r L.T (m + 1) → m < N → ¬ IS r i m → RW (sp0 - 376#64) (Vw r i m) (Vw r i (m + 1)) := by
  have hown : ∀ g q, InRange (L.stack i).1 (L.stack i).2 q → ¬ Call.own g q :=
    fun g q h ↦ P.hOA g q ⟨i, P.hiT, .inl h⟩
  intro m hN hmN hn q hq
  have hq' : InRange (wframe (sp0 - 376#64)) 80 q := hq.elim id id
  exact (keep_other_any (thr_some_run r P.hthr0 m) hn
    (fun hw hs q' hq' ↦ ((P.hf _ m hmN).wr ⟨rfl, hs⟩).1 q'
      ⟨P.hapS _ m hN hmN hw q' (P.hY.frame_in hq'), hown _ q' (P.hY.frame_in hq')⟩)
    (fun _ q' hq' ↦ hown _ q' (P.hY.frame_in hq'))
    (fun hw e he y hy hq' ↦ P.hapS _ m hN hmN hw _ (P.hY.frame_in hq') ((P.hf _ m hmN).buf e he y hy))
    (fun _ hfl ↦ self_keeps P.h0 hfl) q hq').symm

/-- **The words at `L`** (`XAt`): `CURRENT` in worker `i`'s block holding its `Thread` `L.record i` plus 16, the count
at the `Thread`. -/
abbrev XAtL (r : Run (arch lib Call Spawn)) (L : PoolLayout) (i m : Nat) : Prop :=
  XAt r i (Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) (L.record i + 16#64) m

/-- **The words at a parking at `L`**: the count at `L.record i` and `CURRENT` holding it plus 16 (`ParkFeet.pool`'s
premises), from `XAtL`. -/
theorem XAtL.park {L : PoolLayout} {i n : Nat} (h : XAtL r L i n) :
    (∃ x, WordAt (Vw r i n) (L.record i) 8 x ∧ 2 ≤ x ∧ x + 2 < 2 ^ 63) ∧
      WordAt (Vw r i n) (Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) 8 (L.record i + 16#64).toNat := by
  obtain ⟨hc, x, hx, h2, h63⟩ := h
  rw [BitVec.add_sub_cancel] at hx
  exact ⟨⟨x, hx, h2, by omega⟩, hc⟩

/-- **No library state of the run owns the words at `L`**: `CURRENT` is in the worker's block (`OwnApart`), the count
is `hcown`'s. -/
theorem ParkFeet.xown {k : Nat} {L : PoolLayout} {rt : Runtime} {i num N : Nat} {sp0 : BitVec 64}
    {Wf : Nat → Nat → BitVec 64 → Prop} (P : ParkFeet Call k r L rt i num N sp0 Wf) :
    ∀ m q, XB (Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) (L.record i + 16#64) q →
      ¬ Call.own (r.s m).lib q := fun m q h ↦ by
  rcases h with h | h
  · exact P.hOA _ q ⟨i, P.hiT, .inr (.inl (P.hcT q h))⟩
  · rw [BitVec.add_sub_cancel] at h; exact P.hcown m q h

/-- **The others keep the words at `L`**, before the first stop and below `N`: their footprints are off `CURRENT` and
the count (`hapCur`, `hapC`), and no library state owns them (`ParkFeet.xown`), as `parkRun_of`'s `kcur` and `kc`. -/
theorem ParkFeet.kx {k : Nat} {L : PoolLayout} {rt : Runtime} {i num N : Nat} {sp0 : BitVec 64}
    {Wf : Nat → Nat → BitVec 64 → Prop} (P : ParkFeet Call k r L rt i num N sp0 Wf) :
    ∀ m, NoStopBefore r L.T (m + 1) → m < N → ¬ IS r i m →
      Lift.Keeps (XB (Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) (L.record i + 16#64))
        (Vw r i m) (Vw r i (m + 1)) := by
  have hown := P.xown
  have hap : ∀ j m, NoStopBefore r L.T (m + 1) → m < N → j ≠ i →
      ∀ q, XB (Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) (L.record i + 16#64) q → ¬ Wf j m q :=
    fun j m hN hmN hj q h ↦ by
      rcases h with h | h
      · exact P.hapCur j m hN hmN hj q h
      · rw [BitVec.add_sub_cancel] at h; exact P.hapC j m hN hmN hj q h
  intro m hN hmN hn q hq
  exact keep_other_any (thr_some_run r P.hthr0 m) hn
    (fun hw hs q' hq' ↦ ((P.hf _ m hmN).wr ⟨rfl, hs⟩).1 q' ⟨hap _ m hN hmN hw q' hq', hown _ q' hq'⟩)
    (fun _ q' hq' ↦ hown _ q' hq')
    (fun hw e he y hy hq' ↦ hap _ m hN hmN hw _ hq' ((P.hf _ m hmN).buf e he y hy))
    (fun _ hfl ↦ self_keeps P.h0 hfl) q hq

/-- **`pool_feet`'s `hPk` at the horizon `N`, from the footprints below it** (the joint induction's step for the
parkings): worker `i` of the pool's layout `L` (its loop RSP `sp0 - 376`, `CURRENT` in its block, `q56` three times
its number, `CURRENT` holding its `Thread` `L.record i` plus 16), at each parking (`hpk`) running with its block, the
path's writes in `Bo`; the count's base and `CURRENT` there are the words (`XAtL.park`); the rest `ParkFeet`, with the
footprints only below `N`. -/
theorem offPark_at {k : Nat} {L : PoolLayout} {rt : Runtime} {i num N : Nat} {sp0 : BitVec 64}
    {Bo : BitVec 64 → Prop} {Wf : Nat → Nat → BitVec 64 → Prop} (P : ParkFeet Call k r L rt i num N sp0 Wf)
    (hpk : ∀ n₀ t₀, (r.s n₀).thr i = some t₀ →
      ParkAt k (sp0 - 376#64) L.p (Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) (BitVec.ofNat 64 (3 * num))
        t₀.st (Vw r i n₀) →
      t₀.mode = .run ∧ t₀.tb = (L.tls i).1)
    (hBo : ∀ q, ParkWr ⟨sp0 - 376#64, L.p, Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel),
      BitVec.ofNat 64 (3 * num), 0#64⟩ rt (L.record i) L.wp (L.tls i).1 L.errnoOff q → Bo q) :
    OffPark (Call := Call) k r L.p (sp0 - 376#64) (Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel))
      (BitVec.ofNat 64 (3 * num)) (L.record i + 16#64) i Bo L.T N := by
  intro n₀ t₀ ht hpark hX
  obtain ⟨hr, htb⟩ := hpk n₀ t₀ ht hpark
  obtain ⟨hcnt, hc0⟩ := XAtL.park hX
  rw [htb]
  exact ⟨hr, rt, L.record i, L.wp, L.errnoOff, _, parkHyp_of (P.pool _ hcnt hc0),
    fun _ h ↦ .inl h, fun _ h ↦ .inr (.inl h), fun q h ↦ (offFp_out q h).imp id (hBo q)⟩

/-- **Worker `i` of `L` on the parking path at the run's start** (`OffHyp.start`'s second case at `L`): `PPos … 0 0`,
not at the way back there, with the count's base and `CURRENT`'s value at moment 0. Its way back may have loaded the
generation before moment 0 (a window's start re-based at a wait's end), so `PPos`'s `pre` is `True`. It does not
depend on a horizon. -/
abbrev ParkStart0 (k : Nat) (r : Run (arch lib Call Spawn)) (L : PoolLayout) (rt : Runtime) (i num : Nat)
    (sp0 : BitVec 64) : Prop :=
  ¬ Back k r i 0 ∧ ∃ w64 x, 2 ≤ x ∧ x + 3 < 2 ^ 63 ∧
    PPos k r i ⟨sp0 - 376#64, L.p, Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel),
      BitVec.ofNat 64 (3 * num), w64⟩ rt (L.record i) L.wp (L.tls i).1 L.errnoOff
      (OffFp L.p (sp0 - 376#64) (ParkWr ⟨sp0 - 376#64, L.p,
        Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel), BitVec.ofNat 64 (3 * num), w64⟩ rt (L.record i)
        L.wp (L.tls i).1 L.errnoOff)) x True 0 0 ∧
    (∃ x', WordAt (Vw r i 0) (L.record i) 8 x' ∧ 2 ≤ x' ∧ x' + 2 < 2 ^ 63) ∧
    WordAt (Vw r i 0) (Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) 8 (L.record i + 16#64).toNat

/-- **Where worker `i` of `L` is at the run's start if not at a walked place** (`OffHyp.start` at `L`): on its start
(its statement up to `Ns`, `StartOffTo` keeping `OffFs`, its loop RSP, `CURRENT` in its block, `q56` three times its
number, its `Thread` `L.record i`, room `x0 + 5 < 2 ^ 63`) or on the parking path (`ParkStart0`). -/
def OffStartL (k : Nat) (r : Run (arch lib Call Spawn)) (L : PoolLayout) (rt : Runtime) (i num : Nat)
    (sp0 : BitVec 64) (Bo : BitVec 64 → Prop) (Ns : Nat) : Prop :=
  ¬ Walked0 k r L.p (sp0 - 376#64) (Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel))
      (BitVec.ofNat 64 (3 * num)) i →
    (∃ sp0' tb wp t x0 num' n_s, StartOffTo r (OffFs L.p (sp0 - 376#64) Bo) L.p i sp0' tb wp t x0 num' n_s Ns ∧
      n_s ≤ Ns ∧
      sp0' - 376#64 = sp0 - 376#64 ∧
      Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel) = Start.blockOf tb (addrOf currentDtpoffLabel) ∧
      (BitVec.ofNat 64 (3 * num) : BitVec 64).toNat = 3 * num' ∧ t = L.record i ∧ x0 + 5 < 2 ^ 63) ∨
    ParkStart0 k r L rt i num sp0

/-- **`pool_feet`'s `hOff` at the horizon `N`, from the footprints below it** (the joint induction's step for the
paths not walked from the run's start): `OffHyp` at `OffFs` for worker `i` of the pool's layout `L`, with
- the loop frame its own below `N` (`ParkFeet.frame`), apart from the pool and not wrapping (`ParkLayAt`);
- the frame and the generation mapped (`mapF`, `mapG`);
- at the run's start, the worker not at a walked place: on its start (its statement up to `Ns ≥ N`, `StartOffTo`)
  or on the parking path (`PPos`,
  with the count's base and `CURRENT`'s value at moment 0, so `ParkFeet.pool` there);
- a refused start (`refused`), its buffer at the run's start naming only its frame and `Bo` (`hb0`);
- at each parking, as `offPark_at` (`hpk`), the path's writes in `Bo`;
- the words `XAtL` (`CURRENT` holding `L.record i + 16`): a start's `Thread` is `L.record i` and its `x0` leaves room
  (`x0 + 5 < 2 ^ 63`), the words hold at a walked place at moment 0 (`x0w`), their bytes are off the frame and the
  pool's two words (`xF`, layout); the others keep them (`ParkFeet.kx`) and no library state owns them
  (`ParkFeet.xown`). -/
theorem offHyp_at {k : Nat} {L : PoolLayout} {rt : Runtime} {i num N Ns : Nat} {sp0 : BitVec 64}
    {Bo : BitVec 64 → Prop} {Wf : Nat → Nat → BitVec 64 → Prop} (P : ParkFeet Call k r L rt i num N sp0 Wf)
    (mapF : ∀ m, Mapped (Vw r i m) (wframe (sp0 - 376#64)) 80)
    (mapG : ∀ m, Mapped (Vw r i m) (L.p + BitVec.ofNat 64 0) 8)
    (start : OffStartL k r L rt i num sp0 Bo Ns)
    (refused : RefusedOff k r i (OffFs L.p (sp0 - 376#64) Bo))
    (hb0 : BufIn r i 0 (fun q ↦ InRange (wframe (sp0 - 376#64)) 80 q ∨ Bo q))
    (hpk : ∀ n₀ t₀, (r.s n₀).thr i = some t₀ →
      ParkAt k (sp0 - 376#64) L.p (Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) (BitVec.ofNat 64 (3 * num))
        t₀.st (Vw r i n₀) →
      t₀.mode = .run ∧ t₀.tb = (L.tls i).1)
    (hBo : ∀ q, ParkWr ⟨sp0 - 376#64, L.p, Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel),
      BitVec.ofNat 64 (3 * num), 0#64⟩ rt (L.record i) L.wp (L.tls i).1 L.errnoOff q → Bo q)
    (hNs : N ≤ Ns)
    (x0w : Walked0 k r L.p (sp0 - 376#64) (Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel))
      (BitVec.ofNat 64 (3 * num)) i → XAtL r L i 0)
    (xF : ∀ q, XB (Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) (L.record i + 16#64) q →
      ¬ InRange (wframe (sp0 - 376#64)) 80 q ∧ ¬ WordByte L.p q) :
    OffHyp (Call := Call) k r L.p (sp0 - 376#64) (Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel))
      (BitVec.ofNat 64 (3 * num)) (L.record i + 16#64) i Bo (OffFs L.p (sp0 - 376#64) Bo) L.T N Ns :=
  offHyp_of P.hp P.hlib P.hsys P.hsp P.stops (P.hY.lay 0#64).nwP P.hY.nwF P.hY.apart P.frame mapF mapG
    (fun hW0 ↦ (start hW0).imp (fun ⟨sp0', tb, wp, t, x0, num', n_s, h1, h2, h3, h4, h5, ht, hx0⟩ ↦
        ⟨sp0', tb, wp, t, x0, num', n_s, h1, h2, h3, h4, h5, ht ▸ rfl, hx0⟩)
      fun ⟨h66, w64, x, hx, hx63, h0, hcnt, hc0⟩ ↦
      ⟨h66, w64, rt, L.record i, L.wp, (L.tls i).1, L.errnoOff, x, hx, hx63, h0, P.pool w64 hcnt hc0,
        fun q h ↦ hBo q h, rfl⟩)
    refused hb0 (fun n₀ t₀ ht hpark hX ↦ by
      obtain ⟨hr, htb⟩ := hpk n₀ t₀ ht hpark
      obtain ⟨hcnt, hc0⟩ := XAtL.park hX
      rw [htb]
      exact ⟨hr, rt, L.record i, L.wp, L.errnoOff, P.pool _ hcnt hc0, fun q h ↦ hBo q h⟩) hNs x0w xF P.xown P.kx

end

end ProverAsm.Threads.Pool
