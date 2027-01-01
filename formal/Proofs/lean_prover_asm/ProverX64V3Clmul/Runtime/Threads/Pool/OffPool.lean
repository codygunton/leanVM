import ProverX64V3Clmul.Runtime.Threads.Pool.WRegs
import ProverX64V3Clmul.Runtime.Threads.Pool.SiteC

/-!
# The paths not walked, from the pool's side (threads, step 2)

PoolOff's `OffHyp` (`Pool/Off.lean`) asks, beside the loop's and the library's facts, the start (`StartOff`), the
refused start, the buffer at the run's start and, at each parking, `ParkHyp` with bytes `Fp`. Here the pool chooses
the bytes kept and what those paths may leave buffered:

- `OffFs p sp Bo`, what the start keeps: the pool's two words and every byte outside the loop frame and `Bo`;
  `OffFp p sp Bo`, what a parking keeps: also the generation. Their conditions in `OffHyp` hold by their form and
  the layout (`pool_not_frame`);
- `PoolBo`, a worker's `Bo`: the start's writes (`StartWr`) and the parking path's writes beyond the frame
  (`ParkWr`). With it `StartSafe`'s premise on `F` is the start's writes being apart from the two words
  (`startWr_offFs`). A parking keeps `OffFp` of its own writes only (`parkHyp_of`), not of `Bo`: so it keeps
  `CURRENT`, which the start writes but the parking path only loads, and `ParkHyp`'s conditions on `F` (`fF`, `curF`
  and the accesses' `AccOk`) are layout (from `ParkPool`);
- `offHyp_of`: `OffHyp` at `F := OffFs p sp Bo`, the buffer at the run's start from an empty buffer;
- `parkBack_of_off`: PoolJoins' `ParkBack` from `OffHyp`'s parking premise; `DrainHyp`, `workerHyp_of`: `WorkerHyp` with
  `off := worker_off`;
- `off_footAt`, `workers_hoff`: `workers_hC`'s `hoff`, the footprint on a path not walked: its writes and buffer
  from `OffHyp` within the frame and `Bo`; its reads are not tracked by the walks (`hrd`, open).
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.Lift (IS)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **What the start keeps**: the pool's two words and every byte outside the loop frame and `Bo`. -/
def OffFs (p sp : BitVec 64) (Bo : BitVec 64 → Prop) (q : BitVec 64) : Prop :=
  WordByte p q ∨ ¬ (InRange (wframe sp) 80 q ∨ Bo q)

/-- **What a parking keeps**: the pool's two words, the generation and every byte outside the frame and `Bo`. -/
def OffFp (p sp : BitVec 64) (Bo : BitVec 64 → Prop) (q : BitVec 64) : Prop :=
  WordByte p q ∨ InRange p 8 q ∨ ¬ (InRange (wframe sp) 80 q ∨ Bo q)

/-- **A worker's `Bo`**: its start's writes (`StartWr`) and its parking path's writes beyond the frame. -/
def PoolBo (L : PoolLayout) (i : Nat) (box tp wp : BitVec 64) (num : Nat) (f : PF) (rt : Runtime)
    (cur tb off q : BitVec 64) : Prop :=
  Start.StartWr L i box tp wp num q ∨ ParkWr f rt cur wp tb off q

omit [Host] in
/-- **The pool's two words and the generation are off the loop frame** (the frame apart from the pool). -/
theorem pool_not_frame {sp p q : BitVec 64} (ha : Apart (wframe sp) 80 p poolBytes) (hnw : NoWrap p poolBytes)
    (hw : (wframe sp).toNat + 80 ≤ 2 ^ 64) (hq : WordByte p q ∨ InRange p 8 q) : ¬ InRange (wframe sp) 80 q := by
  simp only [WordByte, entryAt, exitedAt, InRange, Apart, NoWrap, wframe, poolBytes] at *
  rcases hq with (h | h) | h <;> bv_omega

omit [Host] in
theorem offFs_frame {sp p : BitVec 64} {Bo : BitVec 64 → Prop} (ha : Apart (wframe sp) 80 p poolBytes)
    (hnw : NoWrap p poolBytes) (hw : (wframe sp).toNat + 80 ≤ 2 ^ 64) :
    ∀ q, OffFs p sp Bo q → ¬ InRange (wframe sp) 80 q
  | _, .inl h => pool_not_frame ha hnw hw (.inl h)
  | _, .inr h => fun h' ↦ h (.inl h')

omit [Host] in
theorem offFs_out {sp p : BitVec 64} {Bo : BitVec 64 → Prop} :
    ∀ q, ¬ OffFs p sp Bo q → InRange (wframe sp) 80 q ∨ Bo q :=
  fun _ h ↦ Classical.byContradiction fun h' ↦ h (.inr h')

omit [Host] in
theorem offFp_out {sp p : BitVec 64} {Bo : BitVec 64 → Prop} :
    ∀ q, ¬ OffFp p sp Bo q → InRange (wframe sp) 80 q ∨ Bo q :=
  fun _ h ↦ Classical.byContradiction fun h' ↦ h (.inr (.inr h'))

/-- **`StartSafe`'s premise at `OffFs` with a worker's `PoolBo`**: the start's writes are in `Bo`, so what is left is
their being apart from the pool's two words. -/
theorem startWr_offFs {L : PoolLayout} {i : Nat} {box tp wp : BitVec 64} {num : Nat} {f : PF} {rt : Runtime}
    {cur tb off p sp : BitVec 64} (hw : ∀ q, Start.StartWr L i box tp wp num q → ¬ WordByte p q) :
    ∀ q, Start.StartWr L i box tp wp num q → ¬ OffFs p sp (PoolBo L i box tp wp num f rt cur tb off) q :=
  fun q hq h ↦ h.elim (hw q hq) fun h' ↦ h' (.inr (.inl hq))

/-! ## `ParkHyp` at `OffFp` -/

omit [Host] in
/-- **The worker's stack at a parking is the budget below its frame and the frame.** -/
theorem stackR_split {f : PF} {rt : Runtime} (hnf : (wframe f.sp).toNat + 80 ≤ 2 ^ 64)
    (hnb : rt.budget ≤ (wframe f.sp).toNat) {q : BitVec 64} (h : StackR f rt q) :
    InRange (wframe f.sp - BitVec.ofNat 64 rt.budget) rt.budget q ∨ InRange (wframe f.sp) 80 q := by
  unfold StackR InRange at *
  have hb : (BitVec.ofNat 64 rt.budget).toNat = rt.budget := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  by_cases hq : (q - (wframe f.sp - BitVec.ofNat 64 rt.budget)).toNat < rt.budget
  · exact .inl hq
  · right; bv_omega

/-- **The layout of an access of the parking path**: not wrapping, apart from the frame, the pool's two words and the
generation. -/
def AccLay (f : PF) (a : BitVec 64) (n : Nat) : Prop :=
  a.toNat + n ≤ 2 ^ 64 ∧ ((wframe f.sp).toNat + 80 ≤ a.toNat ∨ a.toNat + n ≤ (wframe f.sp).toNat) ∧
    ∀ q, InRange a n q → ¬ WordByte f.p q ∧ ¬ InRange f.p 8 q

omit [Host] in
/-- An access with the parking path's layout is off the loop frame. -/
theorem apart_lay {f : PF} (hnf : (wframe f.sp).toNat + 80 ≤ 2 ^ 64) {a : BitVec 64} {n : Nat} (hl : AccLay f a n)
    {q : BitVec 64} (hq : InRange a n q) : ¬ InRange (wframe f.sp) 80 q := by
  obtain ⟨hnw, hap, -⟩ := hl
  unfold InRange at *
  rcases hap with h | h <;> bv_omega

omit [Host] in
theorem accOk_of {f : PF} {Bo : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64} {n : Nat} (hm : Mapped d a n)
    (hl : AccLay f a n) (hB : ∀ q, InRange a n q → Bo q) : AccOk f (OffFp f.p f.sp Bo) d a n :=
  ⟨hm, hl.1, hl.2.1, fun q hF hq ↦ by
    rcases hF with h | h | h
    · exact (hl.2.2 q hq).1 h
    · exact (hl.2.2 q hq).2 h
    · exact h (.inr (hB q hq))⟩

variable (Call) in
/-- **The parking path's premises on the library and the run**: the library's contracts and places, the frame its own
and mapped, the pool's length, array and generation mapped, `CURRENT` and the count, each access mapped (`m*`), the
stack budget below the frame mapped. What is left of `ParkPool` is the layout (`ParkLay`). `CURRENT` as `ParkHyp`: its
value at the parking (`cura0`; before its own start a worker has none), kept by the others (`kcur`), owned by no
library state (`curown`). The count as `ParkHyp`: its base at
the parking (`cnt0`, K7), kept by the others (`kc`, K3), owned by no library state (`cown`, K4). The frame its own,
the array word and the count kept before the first stop entry of a worker of the `T` threads, as `ParkHyp`; nothing
after it; so are the mappings (K2, `Pool/Mapped.lean`). What comes from the others' footprints is asked below the
horizon `N` too, as `ParkHyp`. -/
structure ParkRun (k : Nat) (r : Run (arch lib Call Spawn)) (i : Nat) (f : PF) (rt : Runtime)
    (cur wp tb off : BitVec 64) (n₀ T N : Nat) : Prop where
  hp : Placed Closure0Closure1Closure12.code k
  hlib : LibOffProg lib
  hsys : lib (Kraken.label! "syscall")
  herr : lib (Kraken.label! "__errno_location")
  hne : Kraken.label! "__errno_location" ≠ Kraken.label! "syscall"
  hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc
  hns : ∀ tb g st g' st' o, Spawn tb g st g' st' o →
    st.pc ≠ Kraken.label! "syscall" ∧ st.pc ≠ Kraken.label! "__errno_location"
  FC : FutexCalls rt Call off
  EC : ErrnoCalls rt Call off
  stops : LabelsAlone ProverX64V3Clmul.DispKit.stopLabels
  mapF : ∀ m, NoStopBefore r T m → Mapped (Vw r i m) (wframe f.sp) 80
  frame : ∀ m, NoStopBefore r T (m + 1) → m < N → ¬ Lift.IS r i m → RW f.sp (Vw r i m) (Vw r i (m + 1))
  lg : ∀ m, ParkLg Call f rt tb off (r.s m).lib
  len : ∀ m, NoStopBefore r T m → Mapped (Vw r i m) (f.p + BitVec.ofNat 64 584) 8
  gen : ∀ m, NoStopBefore r T m → Mapped (Vw r i m) (f.p + BitVec.ofNat 64 0) 8
  arr : ∀ m, NoStopBefore r T (m + 1) → m ≤ N → WordAt (Vw r i m) (f.p + BitVec.ofNat 64 576) 8 wp.toNat
  cura0 : WordAt (Vw r i n₀) f.cura 8 (cur + 16#64).toNat
  kcur : ∀ m, n₀ ≤ m → NoStopBefore r T (m + 1) → m < N → ¬ Lift.IS r i m →
    Lift.Keeps (InRange f.cura 8) (Vw r i m) (Vw r i (m + 1))
  curown : ∀ m q, InRange f.cura 8 q → ¬ Call.own (r.s m).lib q
  cnt0 : ∃ x, WordAt (Vw r i n₀) cur 8 x ∧ 2 ≤ x ∧ x + 2 < 2 ^ 63
  kc : ∀ m, n₀ ≤ m → NoStopBefore r T (m + 1) → m < N → ¬ Lift.IS r i m →
    Lift.Keeps (InRange cur 8) (Vw r i m) (Vw r i (m + 1))
  cown : ∀ m q, InRange cur 8 q → ¬ Call.own (r.s m).lib q
  mFlag : ∀ m, NoStopBefore r T m → Mapped (Vw r i m) (wp + f.q56 * 8#64 + 16#64) 1
  mCura : ∀ m, NoStopBefore r T m → Mapped (Vw r i m) f.cura 8
  mCount : ∀ m, NoStopBefore r T m → Mapped (Vw r i m) cur 8
  mPark : ∀ m, NoStopBefore r T m → Mapped (Vw r i m) (cur + 40#64) 4
  mErrno : ∀ m, NoStopBefore r T m → Mapped (Vw r i m) (tb + off) 4
  stk : ∀ m, NoStopBefore r T m → Mapped (Vw r i m) (wframe f.sp - BitVec.ofNat 64 rt.budget) rt.budget

variable (Call) in
/-- **The parking path's premises the pool gives** (`ParkHyp` without its conditions on `F`): `ParkRun`, and in place
of `fF` and the accesses' `AccOk` each access's layout (`l*`) and the stack apart from the pool's two words and the
generation (`stkLay`), with the pool and the frame not wrapping, the parker aligned, the count above 2, the frame's
alignment and room, the count and `CURRENT` apart from the path's other accesses and its stack (`capart`, `curap`). -/
structure ParkPool (k : Nat) (r : Run (arch lib Call Spawn)) (i : Nat) (f : PF) (rt : Runtime)
    (cur wp tb off : BitVec 64) (n₀ T N : Nat) : Prop extends ParkRun Call k r i f rt cur wp tb off n₀ T N where
  nwP : NoWrap f.p poolBytes
  nwF : (wframe f.sp).toNat + 80 ≤ 2 ^ 64
  cur2 : 2 < (cur + 16#64).toNat
  lFlag : AccLay f (wp + f.q56 * 8#64 + 16#64) 1
  lCura : AccLay f f.cura 8
  lCount : AccLay f cur 8
  lPark : AccLay f (cur + 40#64) 4
  lErrno : AccLay f (tb + off) 4
  stkLay : ∀ q, StackR f rt q → ¬ WordByte f.p q ∧ ¬ InRange f.p 8 q
  palign : (cur + 40#64).toNat % 4 = 0
  al : f.sp.toNat % 16 = 0
  nb : rt.budget ≤ (wframe f.sp).toNat
  capart : ∀ q, InRange cur 8 q → ¬ InRange (wp + f.q56 * 8#64 + 16#64) 1 q ∧ ¬ InRange f.cura 8 q ∧
    ¬ InRange (cur + 40#64) 4 q ∧ ¬ InRange (tb + off) 4 q ∧ ¬ StackR f rt q
  curap : ∀ q, InRange f.cura 8 q → ¬ ParkWr f rt cur wp tb off q

/-- **The worker's stack `s` holds its stack at a parking**: the budget below the loop frame and the frame. -/
def StackIn (f : PF) (rt : Runtime) (s : BitVec 64 × Nat) : Prop :=
  s.1.toNat + rt.budget ≤ (wframe f.sp).toNat ∧ (wframe f.sp).toNat + 80 ≤ s.1.toNat + s.2

/-- **An access off the stack `s` and off the pool**: not wrapping, apart from `s` and from the pool's bytes. -/
def AccIn (f : PF) (s : BitVec 64 × Nat) (a : BitVec 64) (n : Nat) : Prop :=
  NoWrap a n ∧ Apart a n s.1 s.2 ∧ Apart a n f.p poolBytes

/-- **The parking path's layout**, the worker's stack the region `s`: `s` and the pool not wrapping and apart, `s`
holding the stack at a parking (`StackIn`), each access of the path off `s` and the pool (`AccIn`), the parker
aligned, the count's address above 2, the loop's RSP 16-aligned, the count apart from the path's other accesses
and its stack (`cnt`), `CURRENT` apart from the path's writes (`cur`; with `PoolApart`, obligations of the end
theorem on `L`). At the pool's layout `L` these are at
`s := L.stack i`, `cur := L.record i` (the worker's `Thread`), `wp := L.wp`, `tb := (L.tls i).1`, `off := L.errnoOff`:
`ParkRun.pool` then gives `ParkPool`. -/
structure ParkLay (f : PF) (rt : Runtime) (cur wp tb off : BitVec 64) (s : BitVec 64 × Nat) : Prop where
  nwP : NoWrap f.p poolBytes
  nwS : NoWrap s.1 s.2
  stack : StackIn f rt s
  pool : Apart s.1 s.2 f.p poolBytes
  aFlag : AccIn f s (wp + f.q56 * 8#64 + 16#64) 1
  aCura : AccIn f s f.cura 8
  aCount : AccIn f s cur 8
  aPark : AccIn f s (cur + 40#64) 4
  aErrno : AccIn f s (tb + off) 4
  palign : (cur + 40#64).toNat % 4 = 0
  cur2 : 2 < (cur + 16#64).toNat
  al : f.sp.toNat % 16 = 0
  cnt : ∀ q, InRange cur 8 q → ¬ InRange (wp + f.q56 * 8#64 + 16#64) 1 q ∧ ¬ InRange f.cura 8 q ∧
    ¬ InRange (cur + 40#64) 4 q ∧ ¬ InRange (tb + off) 4 q ∧ ¬ StackR f rt q
  cur : ∀ q, InRange f.cura 8 q → ¬ ParkWr f rt cur wp tb off q

omit [Host] in
/-- An access off the stack and the pool has the parking path's `AccLay`. -/
theorem accLay_of_in {f : PF} {rt : Runtime} {s : BitVec 64 × Nat} {a : BitVec 64} {n : Nat}
    (hnw : NoWrap f.p poolBytes) (hs : StackIn f rt s) (h : AccIn f s a n) : AccLay f a n := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, fun q hq ↦ ?_⟩
  · unfold Apart at h2; unfold StackIn at hs; omega
  · simp only [WordByte, entryAt, exitedAt, InRange, Apart, NoWrap, poolBytes] at hnw h1 h3 hq ⊢
    refine ⟨fun hq' ↦ ?_, fun hq' ↦ ?_⟩
    · rcases hq' with hq' | hq' <;> bv_omega
    · bv_omega

omit [Host] in
/-- The stack at a parking is off the pool's two words and the generation, when the stack's region is. -/
theorem stackR_off_pool {f : PF} {rt : Runtime} {s : BitVec 64 × Nat} (hnw : NoWrap f.p poolBytes)
    (hnS : NoWrap s.1 s.2) (hs : StackIn f rt s) (hp : Apart s.1 s.2 f.p poolBytes) {q : BitVec 64}
    (h : StackR f rt q) : ¬ WordByte f.p q ∧ ¬ InRange f.p 8 q := by
  unfold StackIn at hs
  have hb : (BitVec.ofNat 64 rt.budget).toNat = rt.budget := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hsub : (wframe f.sp - BitVec.ofNat 64 rt.budget).toNat = (wframe f.sp).toNat - rt.budget := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hb]; omega), hb]
  unfold StackR at h
  generalize wframe f.sp - BitVec.ofNat 64 rt.budget = b at h hsub
  generalize wframe f.sp = w at hs hsub
  simp only [WordByte, entryAt, exitedAt, InRange, Apart, NoWrap, poolBytes] at hnw hnS hp h ⊢
  refine ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
  · rcases hq with hq | hq <;> bv_omega
  · bv_omega

/-- **`ParkPool` from the run's premises and the layout** (`ParkLay` at the stack's region `s`). -/
theorem ParkRun.pool {k : Nat} {r : Run (arch lib Call Spawn)} {i : Nat} {f : PF} {rt : Runtime}
    {cur wp tb off : BitVec 64} {s : BitVec 64 × Nat} {n₀ T N : Nat}
    (P : ParkRun Call k r i f rt cur wp tb off n₀ T N)
    (Y : ParkLay f rt cur wp tb off s) : ParkPool Call k r i f rt cur wp tb off n₀ T N where
  toParkRun := P
  nwP := Y.nwP
  nwF := by have := Y.stack.2; have := Y.nwS; unfold NoWrap at *; omega
  cur2 := Y.cur2
  lFlag := accLay_of_in Y.nwP Y.stack Y.aFlag
  lCura := accLay_of_in Y.nwP Y.stack Y.aCura
  lCount := accLay_of_in Y.nwP Y.stack Y.aCount
  lPark := accLay_of_in Y.nwP Y.stack Y.aPark
  lErrno := accLay_of_in Y.nwP Y.stack Y.aErrno
  stkLay _ h := stackR_off_pool Y.nwP Y.nwS Y.stack Y.pool h
  palign := Y.palign
  al := Y.al
  nb := by have := Y.stack.1; omega
  capart := Y.cnt
  curap := Y.cur

/-- **`ParkHyp` at `OffFp` of the path's own writes** (`ParkWr`) from the pool's premises: a parking keeps every
byte outside its frame and its writes, `CURRENT` among them. -/
theorem parkHyp_of {k : Nat} {r : Run (arch lib Call Spawn)} {i : Nat} {f : PF} {rt : Runtime}
    {cur wp tb off : BitVec 64} {n₀ T N : Nat} (P : ParkPool Call k r i f rt cur wp tb off n₀ T N) :
    ParkHyp Call k r i f rt cur wp tb off (OffFp f.p f.sp (ParkWr f rt cur wp tb off)) n₀ T N where
  hp := P.hp
  hlib := P.hlib
  hsys := P.hsys
  herr := P.herr
  hne := P.hne
  hsp := P.hsp
  hns := P.hns
  FC := P.FC
  EC := P.EC
  stops := P.stops
  nwP := P.nwP
  nwF := P.nwF
  mapF := P.mapF
  frame := P.frame
  lg := P.lg
  fF q hF hS := by
    rcases hF with h | h | h
    · exact (P.stkLay q hS).1 h
    · exact (P.stkLay q hS).2 h
    · rcases stackR_split P.nwF P.nb hS with h' | h'
      · exact h (.inr (.inr (.inr (.inr (.inr h')))))
      · exact h (.inl h')
  len := P.len
  gen := P.gen
  arr := P.arr
  cura0 := P.cura0
  kcur := P.kcur
  curF q hq := .inr (.inr fun h ↦ h.elim (apart_lay P.nwF P.lCura hq) (P.curap q hq))
  curown := P.curown
  cur2 := P.cur2
  cnt0 := P.cnt0
  kc := P.kc
  cown := P.cown
  capart := P.capart
  aFlag m hN := accOk_of (P.mFlag m hN) P.lFlag fun q h ↦ .inl h
  aCura m hN := ⟨P.mCura m hN, P.lCura.1, P.lCura.2.1, fun _ h ↦ h.elim⟩
  aCount m hN := accOk_of (P.mCount m hN) P.lCount fun q h ↦ .inr (.inl h)
  aPark m hN := accOk_of (P.mPark m hN) P.lPark fun q h ↦ .inr (.inr (.inl h))
  aErrno m hN := accOk_of (P.mErrno m hN) P.lErrno fun q h ↦ .inr (.inr (.inr (.inl h)))
  palign := P.palign
  stk := P.stk
  al := P.al
  nb := P.nb

/-! ## `OffHyp`, `ParkBack`, `WorkerHyp` -/

/-- **`OffHyp` from the pool's side**, at `F := OffFs p sp Bo`: the loop's and the library's facts, the frame apart
from the pool; at the run's start, the worker not at a walked place there (`Walked0`), on its start (`StartOff` at
`OffFs`) or on the parking path (`PPos … 0 0` at `OffFp` of the path's writes, not at the way back, the pool's
`ParkPool` and `Bo` holding the path's writes); the refused start, the worker's buffer empty at the run's start, and
at each parking (where `ParkAt` holds) the worker running, with its thread block `tb`, the pool's `ParkPool` and `Bo`
holding the parking path's writes. -/
theorem offHyp_of {k : Nat} {r : Run (arch lib Call Spawn)} {p sp cura q56 cv : BitVec 64} {i T N Ns : Nat}
    {Bo : BitVec 64 → Prop} (hp : Placed Closure0Closure1Closure12.code k)
    (hlib : LibOffProg lib) (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (stops : LabelsAlone ProverX64V3Clmul.DispKit.stopLabels) (nwP : NoWrap p poolBytes)
    (nwF : (wframe sp).toNat + 80 ≤ 2 ^ 64) (apart : Apart (wframe sp) 80 p poolBytes)
    (frame : ∀ m, NoStopBefore r T (m + 1) → m < N → ¬ Lift.IS r i m → RW sp (Vw r i m) (Vw r i (m + 1)))
    (mapF : ∀ m, Mapped (Vw r i m) (wframe sp) 80) (mapG : ∀ m, Mapped (Vw r i m) (p + BitVec.ofNat 64 0) 8)
    (start : ¬ Walked0 k r p sp cura q56 i →
      (∃ sp0 tb wp t x0 num n_s, StartOffTo r (OffFs p sp Bo) p i sp0 tb wp t x0 num n_s Ns ∧ n_s ≤ Ns ∧
        sp0 - 376#64 = sp ∧ cura = Start.blockOf tb (addrOf currentDtpoffLabel) ∧ q56.toNat = 3 * num ∧
        t + 16#64 = cv ∧ x0 + 4 < 2 ^ 63) ∨
      ((∀ t, (r.s 0).thr i = some t → t.st.pc ≠ Host.addrOf (k + 66)) ∧ ∃ w64 rt cur wp tb off x,
        2 ≤ x ∧ x + 2 < 2 ^ 63 ∧ PPos k r i ⟨sp, p, cura, q56, w64⟩ rt cur wp tb off
          (OffFp p sp (ParkWr ⟨sp, p, cura, q56, w64⟩ rt cur wp tb off)) x 0 0 ∧
        ParkPool Call k r i ⟨sp, p, cura, q56, w64⟩ rt cur wp tb off 0 T N ∧
        (∀ q, ParkWr ⟨sp, p, cura, q56, w64⟩ rt cur wp tb off q → Bo q) ∧ cur + 16#64 = cv))
    (refused : RefusedOff k r i (OffFs p sp Bo)) (hb0 : (r.s 0).buf i = [])
    (park : ∀ n₀ t₀, (r.s n₀).thr i = some t₀ → ParkAt k sp p cura q56 t₀.st (Vw r i n₀) → XAt r i cura cv n₀ →
      t₀.mode = .run ∧
      ∃ rt cur wp off, ParkPool Call k r i ⟨sp, p, cura, q56, reg t₀.st.data .r13⟩ rt cur wp t₀.tb off n₀ T N ∧
        ∀ q, ParkWr ⟨sp, p, cura, q56, reg t₀.st.data .r13⟩ rt cur wp t₀.tb off q → Bo q)
    (hNs : N ≤ Ns) (x0w : Walked0 k r p sp cura q56 i → XAt r i cura cv 0)
    (xF : ∀ q, XB cura cv q → ¬ InRange (wframe sp) 80 q ∧ ¬ WordByte p q)
    (xown : ∀ m q, XB cura cv q → ¬ Call.own (r.s m).lib q)
    (kx : ∀ m, NoStopBefore r T (m + 1) → m < N → ¬ Lift.IS r i m →
      Lift.Keeps (XB cura cv) (Vw r i m) (Vw r i (m + 1))) :
    OffHyp (Call := Call) k r p sp cura q56 cv i Bo (OffFs p sp Bo) T N Ns where
  hp := hp
  hlib := hlib
  hsys := hsys
  hsp := hsp
  stops := stops
  nwP := nwP
  nwF := nwF
  frame := frame
  mapF := mapF
  mapG := mapG
  fFrame := offFs_frame apart nwP nwF
  fWords _ h := .inl h
  fBo := offFs_out
  hNs := hNs
  start hW0 := (start hW0).imp id fun ⟨h66, w64, rt, cur, wp, tb, off, x, hx, hx63, h0, P, hBo, hcv⟩ ↦
    ⟨ppos_not_back0 (parkHyp_of P) h0 h66, w64, rt, cur, wp, tb, off, _, x, hx, hx63, h0, parkHyp_of P,
      fun _ h ↦ .inl h, fun q h ↦ (offFp_out q h).imp id (hBo q), hcv⟩
  refused := refused
  buf0 e he := by simp [hb0] at he
  park n₀ t₀ ht hpk hX := by
    obtain ⟨hr, rt, cur, wp, off, P, hBo⟩ := park n₀ t₀ ht hpk hX
    exact ⟨hr, rt, cur, wp, off, _, parkHyp_of P, fun _ h ↦ .inl h, fun _ h ↦ .inr (.inl h),
      fun q h ↦ (offFp_out q h).imp id (hBo q)⟩
  x0w := x0w
  xF := xF
  xown := xown
  kx := kx

/-- **`OffHyp` with the worker's `Bo := PoolBo`** (its start's writes and its parking path's accesses): the layout
`L` gives the worker's block `(L.tls i).1`, the array `L.wp` and the `errno` offset; `rt` and its `Thread` `cur` are
the same at every parking. The parking path's writes are in `PoolBo` at any generation `w64` (`ParkWr` does not
read it), so `offHyp_of`'s premises that `Bo` holds them are discharged here. What is left: at the run's start, the
worker not at a walked place, `StartOff` (from `StartSafe` at `0`: `startOff_zero`; at its start's end at 51:
`startOff_end0`) or the parking path (`PPos … 0 0`, not at the way back, `ParkPool`); at each parking, the worker
running with its block `L`'s and `ParkPool`. -/
theorem offHyp_poolBo {k : Nat} {r : Run (arch lib Call Spawn)} {p sp cura q56 : BitVec 64} {i T N Ns : Nat}
    {L : PoolLayout} {box tp : BitVec 64} {num : Nat} {rt : Runtime} {cur : BitVec 64}
    (hp : Placed Closure0Closure1Closure12.code k)
    (hlib : LibOffProg lib) (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (stops : LabelsAlone ProverX64V3Clmul.DispKit.stopLabels) (nwP : NoWrap p poolBytes)
    (nwF : (wframe sp).toNat + 80 ≤ 2 ^ 64) (apart : Apart (wframe sp) 80 p poolBytes)
    (frame : ∀ m, NoStopBefore r T (m + 1) → m < N → ¬ Lift.IS r i m → RW sp (Vw r i m) (Vw r i (m + 1)))
    (mapF : ∀ m, Mapped (Vw r i m) (wframe sp) 80) (mapG : ∀ m, Mapped (Vw r i m) (p + BitVec.ofNat 64 0) 8)
    (start : ¬ Walked0 k r p sp cura q56 i →
      (∃ sp0 tb wp t x0 num' n_s, StartOffTo r (OffFs p sp
          (PoolBo L i box tp L.wp num ⟨sp, p, cura, q56, 0#64⟩ rt cur (L.tls i).1 L.errnoOff))
          p i sp0 tb wp t x0 num' n_s Ns ∧ n_s ≤ Ns ∧
        sp0 - 376#64 = sp ∧ cura = Start.blockOf tb (addrOf currentDtpoffLabel) ∧ q56.toNat = 3 * num' ∧
        t + 16#64 = cur + 16#64 ∧ x0 + 4 < 2 ^ 63) ∨
      ((∀ t, (r.s 0).thr i = some t → t.st.pc ≠ Host.addrOf (k + 66)) ∧
        ∃ w64 x, 2 ≤ x ∧ x + 2 < 2 ^ 63 ∧ PPos k r i ⟨sp, p, cura, q56, w64⟩ rt cur L.wp (L.tls i).1 L.errnoOff
          (OffFp p sp (ParkWr ⟨sp, p, cura, q56, w64⟩ rt cur L.wp (L.tls i).1 L.errnoOff)) x 0 0 ∧
        ParkPool Call k r i ⟨sp, p, cura, q56, w64⟩ rt cur L.wp (L.tls i).1 L.errnoOff 0 T N))
    (refused : RefusedOff k r i
      (OffFs p sp (PoolBo L i box tp L.wp num ⟨sp, p, cura, q56, 0#64⟩ rt cur (L.tls i).1 L.errnoOff)))
    (hb0 : (r.s 0).buf i = [])
    (park : ∀ n₀ t₀, (r.s n₀).thr i = some t₀ → ParkAt k sp p cura q56 t₀.st (Vw r i n₀) →
      XAt r i cura (cur + 16#64) n₀ → t₀.mode = .run ∧ t₀.tb = (L.tls i).1 ∧
      ParkPool Call k r i ⟨sp, p, cura, q56, reg t₀.st.data .r13⟩ rt cur L.wp (L.tls i).1 L.errnoOff n₀ T N)
    (hNs : N ≤ Ns) (x0w : Walked0 k r p sp cura q56 i → XAt r i cura (cur + 16#64) 0)
    (xF : ∀ q, XB cura (cur + 16#64) q → ¬ InRange (wframe sp) 80 q ∧ ¬ WordByte p q)
    (xown : ∀ m q, XB cura (cur + 16#64) q → ¬ Call.own (r.s m).lib q)
    (kx : ∀ m, NoStopBefore r T (m + 1) → m < N → ¬ Lift.IS r i m →
      Lift.Keeps (XB cura (cur + 16#64)) (Vw r i m) (Vw r i (m + 1))) :
    OffHyp (Call := Call) k r p sp cura q56 (cur + 16#64) i
      (PoolBo L i box tp L.wp num ⟨sp, p, cura, q56, 0#64⟩ rt cur (L.tls i).1 L.errnoOff)
      (OffFs p sp (PoolBo L i box tp L.wp num ⟨sp, p, cura, q56, 0#64⟩ rt cur (L.tls i).1 L.errnoOff)) T N Ns :=
  offHyp_of hp hlib hsys hsp stops nwP nwF apart frame mapF mapG
    (fun hW0 ↦ (start hW0).imp id fun ⟨hb, w64, x, hx, hx63, h0, P⟩ ↦
      ⟨hb, w64, rt, cur, L.wp, (L.tls i).1, L.errnoOff, x, hx, hx63, h0, P, fun _ h ↦ .inr h, rfl⟩)
    refused hb0 (fun n₀ t₀ ht hpk hX ↦ by
      obtain ⟨hr, htb, P⟩ := park n₀ t₀ ht hpk hX
      rw [htb]
      exact ⟨hr, rt, cur, L.wp, L.errnoOff, P, fun _ h ↦ .inr h⟩)
    hNs x0w xF xown kx

/-- **PoolJoins' `ParkBack` from `OffHyp`**: its parking premise is `parkBack_of`'s. -/
theorem parkBack_of_off {k : Nat} {r : Run (arch lib Call Spawn)} {p sp cura q56 cv : BitVec 64} {T i N Ns : Nat}
    {Bo F : BitVec 64 → Prop} (H : OffHyp (Call := Call) k r p sp cura q56 cv i Bo F T N Ns) :
    ParkBack k r p sp cura q56 cv T i N :=
  parkBack_of fun n₀ t₀ ht hpk hX ↦
    let ⟨hr, rt, cur, wp, off, Fp, HP, _, hG, _⟩ := H.park n₀ t₀ ht hpk hX
    ⟨hr, rt, cur, wp, off, Fp, HP, hG⟩

/-- **What a site's `drain` gives a worker of the pool** (`WorkerHyp`'s site clauses), below the horizon `N`: from each
entry of `drain` by worker `i` from its loop, joined there, its buffer naming only its loop frame,
- `drain`: `drain` safe (`drain_safe`) up to every moment `M ≤ N` before the first stop entry of a worker, up to
  which the pool's invariant holds and before which `drain` has not ended;
- `drainW`, `drainX`: `drain`'s steps below `N`, until it has ended, keep the loop's two frame words of `WRegs` and
  the words (`CURRENT` and the count, `XB cura cv`) on its view.
A site gives it up to the next opening: past it a worker's `drain` runs another job. -/
structure DrainHyp (k : Nat) (r : Run (arch lib Call Spawn)) (p sp cura cv : BitVec 64) (T i N : Nat) : Prop where
  drain : ∀ n t, (r.s n).thr i = some t → t.mode = .run →
    AtDrain k sp p (view t.st ((r.s n).view (arch lib Call Spawn) i)) → JoinedH r p i n →
    BufIn r i n (InRange (wframe sp) 80) → ∀ M, n ≤ M → M ≤ N → NoStopBefore r T M →
    (∀ m, m < M → PoolAt r p T m) →
    (∀ n', n ≤ n' → n' < M → ¬ Ended r i (view t.st ((r.s n).view (arch lib Call Spawn) i)).data AtStop n') →
    ∃ J, DrainWalk.SafeAt r i n (F := WordByte p) (view t.st ((r.s n).view (arch lib Call Spawn) i)).data J AtStop M
  drainW : ∀ n t, (r.s n).thr i = some t → t.mode = .run →
    AtDrain k sp p (view t.st ((r.s n).view (arch lib Call Spawn) i)) → JoinedH r p i n →
    BufIn r i n (InRange (wframe sp) 80) → ∀ m, n ≤ m → m < N →
    (∀ n', n ≤ n' → n' ≤ m → ¬ Ended r i (view t.st ((r.s n).view (arch lib Call Spawn) i)).data AtStop n') → IS r i m →
    ∀ q, FWordByte sp q →
      ((r.s (m + 1)).view (arch lib Call Spawn) i).get? q = ((r.s m).view (arch lib Call Spawn) i).get? q
  drainX : ∀ n t, (r.s n).thr i = some t → t.mode = .run →
    AtDrain k sp p (view t.st ((r.s n).view (arch lib Call Spawn) i)) → JoinedH r p i n →
    BufIn r i n (InRange (wframe sp) 80) → ∀ m, n ≤ m → m < N →
    (∀ n', n ≤ n' → n' ≤ m → ¬ Ended r i (view t.st ((r.s n).view (arch lib Call Spawn) i)).data AtStop n') →
    IS r i m →
    Lift.Keeps (XB cura cv) ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i)

/-- **`WorkerHyp`, assembled**: `off` is `worker_off`, the frame's facts and the words' `OffHyp`'s; `drain`,
`drainW` and `drainX` are the site's (`DrainHyp`) at the horizon `N`. -/
theorem workerHyp_of {k : Nat} {r : Run (arch lib Call Spawn)} {p sp cura q56 cv : BitVec 64} {T i N Ns : Nat}
    {Bo F : BitVec 64 → Prop} (H : OffHyp (Call := Call) k r p sp cura q56 cv i Bo F T N Ns)
    (apart : Apart (wframe sp) 80 p poolBytes)
    (mapE : ∀ m, Mapped ((r.s m).view (arch lib Call Spawn) i) (p + BitVec.ofNat 64 256) 8)
    (D : DrainHyp k r p sp cura cv T i N) (lw : WordsOff r p i) :
    WorkerHyp k r p sp cura q56 cv T i N :=
  ⟨H.nwF, apart, H.frame, H.mapF, H.mapG, mapE, D.drain, worker_off H, D.drainW, lw, H.xF, H.xown, H.kx, D.drainX⟩

/-! ## The footprint on a path not walked (`workers_hC`'s `hoff`) -/

/-- **On a path not walked, the worker's steps keep every byte outside its frame and `Bo`**: from the run's start, on
the worker's start (`StartOffTo` keeps `F`, whose outside is the frame and `Bo`; its step at `m` needs its statement
up to `m + 1 ≤ Ns`) or on the parking path (`worker_off_ppos` keeps `Fp`, likewise), and from a parking (`park_run`
keeps `Fp`). -/
theorem off_quiet {k : Nat} {r : Run (arch lib Call Spawn)} {p sp cura q56 cv : BitVec 64} {i T N Ns : Nat}
    {Bo F : BitVec 64 → Prop} (H : OffHyp (Call := Call) k r p sp cura q56 cv i Bo F T N Ns) :
    ∀ n₀, OffFrom k r p sp cura q56 cv Bo i n₀ → ∀ m, n₀ ≤ m →
      (∀ m', n₀ < m' → m' ≤ m → ¬ Back k r i m') → (∀ m', n₀ ≤ m' → m' ≤ m → ¬ StopAt r i m') →
      NoStopBefore r T (m + 1) → m ≤ N → m < Ns →
      Lift.IS r i m → Lift.QuietAt r i (fun q ↦ ¬ (InRange (wframe sp) 80 q ∨ Bo q)) m := by
  intro n₀ hfrom m hm hbk hst hN hmN hmNs hIS
  rcases hfrom with ⟨rfl, hW0⟩ | ⟨t₀, ht₀, hw, hR, h64, -, hX⟩
  · rcases H.start hW0 with ⟨sp0, tb, wp, t, x0, num, n_s, hso, hns, hsp0, hcura, hq56, -⟩ |
      ⟨hb0, w64, rt, cur, wp, tb, off, Fp, x, hx, hx63, h0, HP, -, hB, -⟩
    · have h := worker_off_start_to H.hp H.hlib H.hsys H.hsp H.nwP H.nwF H.fFrame H.frame H.mapF H.mapG H.stops hso
        hns hsp0 H.refused hcura hq56 m hmNs hbk (fun m' h ↦ hst m' (Nat.zero_le _) h) (fun x hx ↦ hN x (by omega))
        hmN
      exact quietAt_anti (fun q hq ↦ Classical.byContradiction fun h' ↦ hq (H.fBo q h')) (h.1 hIS)
    · exact quietAt_anti (fun q hq ↦ Classical.byContradiction fun h' ↦ hq (hB q h'))
        (ppos_quiet_run HP hx hx63 h0 hb0 m hm hbk hst hN hmN hIS)
  · have hpark := offFrom_park (r := r) hw hR h64
    obtain ⟨hr₀, rt, cur, wp, off, Fp, HP, -, -, hB⟩ := H.park n₀ t₀ ht₀ hpark hX
    exact quietAt_anti (fun q hq ↦ Classical.byContradiction fun h' ↦ hq (hB q h'))
      (park_quiet (f := ⟨sp, p, cura, q56, reg t₀.st.data .r13⟩) HP ht₀ hr₀ rfl hpark rfl m hm hst hbk hN hmN hIS)

/-- **`hoff` for one worker and move**: on a path not walked from `n₀ ≤ m`, no stop entry up to `m` (of this worker,
`hst`, and of any worker, `hN`), the worker's writes and buffer are within its frame and `Bo`, so within `Wo` (`hWo`);
its reads within `Ro` are `hrd` (the walks do not track reads). -/
theorem off_footAt {k : Nat} {r : Run (arch lib Call Spawn)} {p sp cura q56 cv : BitVec 64} {i T N Ns : Nat}
    {Bo F : BitVec 64 → Prop} (H : OffHyp (Call := Call) k r p sp cura q56 cv i Bo F T N Ns)
    {Wo Ro : BitVec 64 → Prop}
    (hWo : ∀ q, InRange (wframe sp) 80 q ∨ Bo q → Wo q) {m : Nat}
    (hst : ¬ ∃ n₀, n₀ ≤ m ∧ StopAt r i n₀) (hN : NoStopBefore r T (m + 1)) (hmN : m ≤ N) (hmNs : m < Ns)
    (hrd : IS r i m → ∀ t, (r.s m).thr i = some t →
      ∀ q, Reads lib Call t.tb (r.s m).lib t.st ((r.s m).view (arch lib Call Spawn) i) q → Ro q)
    (h : ∃ n₀, n₀ ≤ m ∧ OffFrom k r p sp cura q56 cv Bo i n₀ ∧ ∀ m', n₀ < m' → m' ≤ m → ¬ Back k r i m') :
    FootAt r i m Wo Ro := by
  obtain ⟨n₀, hm, hfrom, hbk⟩ := h
  have hst' : ∀ m', n₀ ≤ m' → m' ≤ m → ¬ StopAt r i m' := fun m' _ h2 h ↦ hst ⟨m', h2, h⟩
  refine ⟨fun hIS ↦ quietAt_anti (fun q hq h ↦ hq (hWo q h)) (off_quiet H n₀ hfrom m hm hbk hst' hN hmN hmNs hIS),
    hrd,
    ?_⟩
  exact (off_foot H n₀ hfrom m hm (fun m' h1 h2 ↦ hbk m' h1 (by omega)) (fun m' h1 h2 ↦ hst' m' h1 (by omega))
    (fun m' h ↦ hN m' (by omega)) hmN).mono hWo

/-- **`workers_hC`'s `hoff`**: each worker `1 ≤ j < T` by `off_footAt`, from its `OffHyp` (its `Bo j`), `hWw`'s frame
and `Bo` in `Wo`, `hst`, and its reads on such a path (`hrd`, open). -/
theorem workers_hoff {k : Nat} {r : Run (arch lib Call Spawn)} {p : BitVec 64} {T N Ns : Nat}
    {sp cura q56 cv : Nat → BitVec 64} {Bo F : Nat → BitVec 64 → Prop}
    (H : ∀ j, 1 ≤ j → j < T → OffHyp (Call := Call) k r p (sp j) (cura j) (q56 j) (cv j) j (Bo j) (F j) T N Ns)
    {Wo Ro : Nat → Nat → BitVec 64 → Prop} {a b : Nat} (hbN : b ≤ N)
    (hWw : ∀ j m, 1 ≤ j → j < T → a ≤ m → m < b →
      ∀ q, InRange (wframe (sp j)) 80 q ∨ Bo j q ∨ InRange (entryAt p) 8 q → Wo j m q)
    (hst : ∀ j m, 1 ≤ j → j < T → a ≤ m → m < b → ¬ ∃ n₀, n₀ ≤ m ∧ StopAt r j n₀)
    (hrd : ∀ j m, 1 ≤ j → j < T → a ≤ m → m < b →
      (∃ n₀, n₀ ≤ m ∧ OffFrom k r p (sp j) (cura j) (q56 j) (cv j) (Bo j) j n₀ ∧
        ∀ m', n₀ < m' → m' ≤ m → ¬ Back k r j m') →
      IS r j m → ∀ t, (r.s m).thr j = some t →
        ∀ q, Reads lib Call t.tb (r.s m).lib t.st ((r.s m).view (arch lib Call Spawn) j) q → Ro j m q) :
    ∀ j m, 1 ≤ j → j < T → a ≤ m → m < b →
      (∃ n₀, n₀ ≤ m ∧ OffFrom k r p (sp j) (cura j) (q56 j) (cv j) (Bo j) j n₀ ∧
        ∀ m', n₀ < m' → m' ≤ m → ¬ Back k r j m') →
      FootAt r j m (Wo j m) (Ro j m) := fun j m hj hjT ha hb h ↦
  off_footAt (H j hj hjT) (fun q hq ↦ hWw j m hj hjT ha hb q (hq.imp id .inl)) (hst j m hj hjT ha hb)
    (fun m' hm' j' h1 h2 h' ↦ hst j' m h1 h2 ha hb ⟨m', by omega, h'⟩) (by omega)
    (by have := (H j hj hjT).hNs; omega) (hrd j m hj hjT ha hb h) h

end

end ProverAsm.Threads.Pool
