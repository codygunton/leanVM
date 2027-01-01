import ProverX64V3Clmul.Runtime.Threads.Pool.StartFeet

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
    is its own (`frame`), and no footprint and no library state holding the pool's array word, so it keeps its
    value (`arr`);
  - two named clauses of the whole pool's invariant (`ParkInv`): the parking path's bytes stay mapped (K2), and from
    the parking on `CURRENT` is the `Thread` plus 16 and the count is at least 2 (K7: only the worker writes its
    `CURRENT`, in its start; the count holds the array's handle and `CURRENT`'s reference, and each `park` drops the
    clone it takes).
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
theorem parkPool_at {k : Nat} {L : PoolLayout} {rt : Runtime} {i num n₀ T : Nat} {sp0 w64 : BitVec 64}
    (P : ParkRun Call k r i ⟨sp0 - 376#64, L.p, Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel),
      BitVec.ofNat 64 (3 * num), w64⟩ rt (L.record i) L.wp (L.tls i).1 L.errnoOff n₀ T)
    (Y : ParkLayAt L rt i num sp0) :
    ParkPool Call k r i ⟨sp0 - 376#64, L.p, Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel),
      BitVec.ofNat 64 (3 * num), w64⟩ rt (L.record i) L.wp (L.tls i).1 L.errnoOff n₀ T := by
  unfold ParkLayAt at Y
  exact P.pool (s := L.stack i) ⟨Y.nwP, Y.nwS, Y.stack, Y.pool, Y.aFlag, Y.aCura, Y.aCount, Y.aPark, Y.aErrno,
    Y.palign, Y.cur2, Y.al⟩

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
mapped on its view at every moment (K2: the loop frame and the stack budget below it, the pool's length and
generation, the parked flag, `CURRENT`, the `Thread`'s count and parker, the `errno` word: no thread unmaps a stack,
a block of thread-local storage, the pool or a `Thread`, which is never freed), and from the parking `n₀` on
`CURRENT` the `Thread` plus 16 and the count at least 2 (K7: only the worker writes its `CURRENT`, in its start; the
count holds the array's handle and `CURRENT`'s reference, and each `park` drops the clone it takes). -/
structure ParkInv (r : Run (arch lib Call Spawn)) (i : Nat) (f : PF) (rt : Runtime) (cur wp tb off : BitVec 64)
    (n₀ : Nat) : Prop where
  mapF : ∀ m, Mapped (Vw r i m) (wframe f.sp) 80
  len : ∀ m, Mapped (Vw r i m) (f.p + BitVec.ofNat 64 584) 8
  gen : ∀ m, Mapped (Vw r i m) (f.p + BitVec.ofNat 64 0) 8
  cura : ∀ m, n₀ ≤ m → WordAt (Vw r i m) f.cura 8 (cur + 16#64).toNat
  count : ∀ m, n₀ ≤ m → ∃ c, WordAt (Vw r i m) cur 8 c ∧ 2 ≤ c
  mFlag : ∀ m, Mapped (Vw r i m) (wp + f.q56 * 8#64 + 16#64) 1
  mCura : ∀ m, Mapped (Vw r i m) f.cura 8
  mCount : ∀ m, Mapped (Vw r i m) cur 8
  mPark : ∀ m, Mapped (Vw r i m) (cur + 40#64) 4
  mErrno : ∀ m, Mapped (Vw r i m) (tb + off) 4
  stk : ∀ m, Mapped (Vw r i m) (wframe f.sp - BitVec.ofNat 64 rt.budget) rt.budget

/-! ## `ParkInv` from the pool's clauses: K2 (mappings) and K7 (`CURRENT` and the count from the parking on) -/

/-- **K2 on worker `i`'s view: a mapped byte of `X` stays mapped at every move.** Its sources: the library owns none
of the parking path's bytes in any state (the stack and the thread-local block by `OwnApart (ThreadsOwn L)`; the
pool, the array and the `Thread` are live blocks, never freed, so not the allocator's by `AllocCalls`: `free` drops
only a block its caller holds, `Live.lean`'s `block_run`), and no thread unmaps the image or a stack (no `munmap` in
the program; the library unmaps only bytes it owns). -/
def StaysMapped (r : Run (arch lib Call Spawn)) (i : Nat) (X : BitVec 64 → Prop) : Prop :=
  ∀ m q, X q → ((Vw r i m).get? q).isSome → ((Vw r i (m + 1)).get? q).isSome

/-- Bytes mapped at the run's start that stay mapped are mapped at every moment. -/
theorem mapped_run {i : Nat} {X : BitVec 64 → Prop} (h : StaysMapped r i X) {a : BitVec 64} {n : Nat}
    (hn : n ≤ 2 ^ 64) (hX : ∀ q, InRange a n q → X q) (h0 : Mapped (Vw r i 0) a n) :
    ∀ m, Mapped (Vw r i m) a n
  | 0 => h0
  | m + 1 => fun j hj ↦ h m _ (hX _ (LibcWitness.inRange_ofNat hj hn)) (mapped_run h hn hX h0 m j hj)

/-- **The parking path's bytes that `ParkInv` asks mapped**: the loop frame, the pool's length and generation, the
parked flag, `CURRENT`, the `Thread`'s count and parker, the `errno` word and the stack budget below the frame. -/
def ParkMapB (f : PF) (rt : Runtime) (cur wp tb off q : BitVec 64) : Prop :=
  InRange (wframe f.sp) 80 q ∨ InRange (f.p + BitVec.ofNat 64 584) 8 q ∨ InRange (f.p + BitVec.ofNat 64 0) 8 q ∨
    InRange (wp + f.q56 * 8#64 + 16#64) 1 q ∨ InRange f.cura 8 q ∨ InRange cur 8 q ∨ InRange (cur + 40#64) 4 q ∨
    InRange (tb + off) 4 q ∨ InRange (wframe f.sp - BitVec.ofNat 64 rt.budget) rt.budget q

/-- **The parking path holds a clone of its handle** at `m`: worker `i` stands after the count's `lock incq` (83, the
clone `current()` takes) and up to the count's `lock decq` (89, the clone dropped). -/
def ParkHeld (k : Nat) (r : Run (arch lib Call Spawn)) (i m : Nat) : Prop :=
  ∃ t, (r.s m).thr i = some t ∧ ∃ j, 83 < j ∧ j ≤ 89 ∧ t.st.pc = Host.addrOf (k + j)

open Classical in
/-- **K7's balance: the count from the parking `n₀` on** is `x` (the references the others and the worker's frame
hold: the array's handle and `CURRENT`'s) plus the clone the parking path holds (`ParkHeld`). The count changes along
the parking path itself, by its own `lock incq` (83) and `lock decq` (89); no other thread writes it (K3). -/
def ParkCount (k : Nat) (r : Run (arch lib Call Spawn)) (i : Nat) (cur : BitVec 64) (n₀ x : Nat) : Prop :=
  ∀ m, n₀ ≤ m → WordAt (Vw r i m) cur 8 (x + if ParkHeld k r i m then 1 else 0)

/-- A word kept at every move from `n₀` on keeps its value from `n₀` on. -/
theorem wordAt_from {i n₀ : Nat} {a : BitVec 64} {v : Nat} (h0 : WordAt (Vw r i n₀) a 8 v)
    (hk : ∀ m, n₀ ≤ m → Lift.Keeps (InRange a 8) (Vw r i m) (Vw r i (m + 1))) :
    ∀ m, n₀ ≤ m → WordAt (Vw r i m) a 8 v := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact h0
  | succ m hm ih => exact ih.of_agree fun j hj ↦ hk m hm _ (LibcWitness.inRange_ofNat hj (by decide))

variable (Call) in
/-- **`ParkInv` from the pool's clauses**: the mappings (K2) from the parking bytes mapped at the run's start and
staying mapped (`StaysMapped`); `CURRENT` from its value at the parking and kept from there on (only the worker
writes its `CURRENT`, in its start: `hkc`, from the footprints from `n₀` on, `keeps_move_feet`); the count from its
balance along the parking path (`ParkCount`, K7), at least 2 outside the clone. -/
theorem parkInv_of {k : Nat} {i n₀ x : Nat} {f : PF} {rt : Runtime} {cur wp tb off : BitVec 64}
    (hSM : StaysMapped r i (ParkMapB f rt cur wp tb off)) (hb : rt.budget ≤ 2 ^ 64)
    (mF : Mapped (Vw r i 0) (wframe f.sp) 80) (mL : Mapped (Vw r i 0) (f.p + BitVec.ofNat 64 584) 8)
    (mG : Mapped (Vw r i 0) (f.p + BitVec.ofNat 64 0) 8) (mFl : Mapped (Vw r i 0) (wp + f.q56 * 8#64 + 16#64) 1)
    (mC : Mapped (Vw r i 0) f.cura 8) (mN : Mapped (Vw r i 0) cur 8) (mP : Mapped (Vw r i 0) (cur + 40#64) 4)
    (mE : Mapped (Vw r i 0) (tb + off) 4)
    (mS : Mapped (Vw r i 0) (wframe f.sp - BitVec.ofNat 64 rt.budget) rt.budget)
    (hc0 : WordAt (Vw r i n₀) f.cura 8 (cur + 16#64).toNat)
    (hkc : ∀ m, n₀ ≤ m → Lift.Keeps (InRange f.cura 8) (Vw r i m) (Vw r i (m + 1)))
    (hC : ParkCount k r i cur n₀ x) (hx : 2 ≤ x) :
    ParkInv Call r i f rt cur wp tb off n₀ where
  mapF := mapped_run hSM (by decide) (fun _ h ↦ .inl h) mF
  len := mapped_run hSM (by decide) (fun _ h ↦ .inr (.inl h)) mL
  gen := mapped_run hSM (by decide) (fun _ h ↦ .inr (.inr (.inl h))) mG
  cura := wordAt_from hc0 hkc
  count m hm := ⟨_, hC m hm, by split <;> omega⟩
  mFlag := mapped_run hSM (by decide) (fun _ h ↦ .inr (.inr (.inr (.inl h)))) mFl
  mCura := mapped_run hSM (by decide) (fun _ h ↦ .inr (.inr (.inr (.inr (.inl h))))) mC
  mCount := mapped_run hSM (by decide) (fun _ h ↦ .inr (.inr (.inr (.inr (.inr (.inl h)))))) mN
  mPark := mapped_run hSM (by decide) (fun _ h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))) mP
  mErrno := mapped_run hSM (by decide) (fun _ h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))) mE
  stk := mapped_run hSM hb (fun _ h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))) mS

/-- **`ParkRun` at the pool's layout `L`** (POOL-INV (b)): the library's contracts from `LibModel` (`FutexCalls`,
`ErrnoCalls` at `L.errnoOff`); `ParkLg` from `OwnApart (ThreadsOwn L)`, the stack at a parking being in `L.stack i`
(`ParkLay`'s `StackIn`) and the library's states in order; the loop frame its own from the other threads' footprints
off `L.stack i` (`hapS`); the array word's value from its value at the run's start, no footprint and no library
state holding it (`hapA`, `hlibA`); the rest from `ParkInv`. The footprints and their apartness are asked only
before the first stop entry of a worker (`NoStopBefore r L.T`), as `pool_feet` gives them (`PoolWf`, with `hapS_of`
and `hapA_of`). -/
theorem parkRun_of {k : Nat} {L : PoolLayout} {rt : Runtime} {i n₀ : Nat} {f : PF} {cur : BitVec 64}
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
    {Wf : Nat → Nat → BitVec 64 → Prop} (hf : ∀ j m, FootAt r j m (Wf j m) (fun _ ↦ True))
    (hapS : ∀ j m, NoStopBefore r L.T (m + 1) → j ≠ i → ∀ q, InRange (L.stack i).1 (L.stack i).2 q → ¬ Wf j m q)
    (hapA : ∀ j m, NoStopBefore r L.T (m + 1) → ∀ q, InRange (f.p + BitVec.ofNat 64 576) 8 q → ¬ Wf j m q)
    (hlibA : ∀ m q, InRange (f.p + BitVec.ofNat 64 576) 8 q → ¬ Call.own (r.s (m + 1)).lib q)
    (harr0 : WordAt (Vw r i 0) (f.p + BitVec.ofNat 64 576) 8 L.wp.toNat)
    (I : ParkInv Call r i f rt cur L.wp (L.tls i).1 L.errnoOff n₀) :
    ParkRun Call k r i f rt cur L.wp (L.tls i).1 L.errnoOff n₀ L.T := by
  obtain ⟨_, _, hC⟩ := hLM
  have hnf : (wframe f.sp).toNat + 80 ≤ 2 ^ 64 := by
    have := hY.stack.2; have := hY.nwS; unfold NoWrap at *; omega
  have hstk : ∀ q, StackR f rt q → InRange (L.stack i).1 (L.stack i).2 q := fun _ h ↦ stackR_in hY.stack h
  have hfr : ∀ q, InRange (wframe f.sp) 80 q → InRange (L.stack i).1 (L.stack i).2 q :=
    fun q h ↦ hstk q (stackR_of hnf (.inr h))
  have hown : ∀ g q, InRange (L.stack i).1 (L.stack i).2 q → ¬ Call.own g q :=
    fun g q h ↦ hOA g q ⟨i, hiT, .inl h⟩
  exact {
    hp, hlib, hsys, herr, hne, hsp, hns, stops
    FC := hC.futex
    EC := hC.errno
    mapF := I.mapF
    frame := fun m hN hn q hq ↦ by
      have hq' : InRange (wframe f.sp) 80 q := hq.elim id id
      refine (keep_other_any (thr_some_run r hthr0 m) hn
        (fun hw hs q' hq' ↦ ((hf _ m).wr ⟨rfl, hs⟩).1 q' ⟨hapS _ m hN hw q' (hfr q' hq'), hown _ q' (hfr q' hq')⟩)
        (fun _ q' hq' ↦ hown _ q' (hfr q' hq'))
        (fun hw e he y hy hq' ↦ hapS _ m hN hw _ (hfr _ hq') ((hf _ m).buf e he y hy))
        (fun _ hfl ↦ self_keeps h0 hfl) q hq').symm
    lg := fun m ↦ ⟨hok m, fun q hq ↦ hq.elim (fun h ↦ hown _ q (hstk q h))
      fun h ↦ hOA _ q ⟨i, hiT, .inr (.inr h)⟩⟩
    len := I.len
    gen := I.gen
    arr := fun m hN ↦ harr0.of_agree fun j hj ↦ keeps_run (fun m' hm' ↦ keeps_move_feet h0
      (thr_some_run r hthr0 m') (hf _ m') (hapA _ m' fun x hx ↦ hN x (by omega)) (hlibA m')) m (Nat.le_refl _) _
      (LibcWitness.inRange_ofNat hj (by decide))
    cura := I.cura
    count := I.count
    mFlag := I.mFlag
    mCura := I.mCura
    mCount := I.mCount
    mPark := I.mPark
    mErrno := I.mErrno
    stk := I.stk }

end

end ProverAsm.Threads.Pool
