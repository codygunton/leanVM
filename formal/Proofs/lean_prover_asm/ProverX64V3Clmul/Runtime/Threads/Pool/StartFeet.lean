import ProverX64V3Clmul.Runtime.Threads.Pool.OffPool
import ProverX64V3Clmul.Runtime.Threads.Pool.StartRely

/-!
# A worker's start inside the whole pool's invariant (threads, step 2: `OffHyp.start`, POOL-INV item (a))

`startOff_of_safe` asks of the other threads, for a worker `i` caught in its start at moment 0, the rely
`KeepOn … 0 0 M` at `StartR (StartKept …) tp` and `CountOn … 0 M`, for every `M`. Here they come from the whole
pool's invariant (`drafts/live/POOL-INV.md`): each other thread's move lies within a footprint (`FootAt`) apart from
the start's kept bytes and the handle's count, the library owning none of them (`StartMove`); `DTORS` changes only
from `0` (`DtorsOnce`, K1: std's `lazy_init` `lock cmpxchg` is its only writer, open, named) and stays mapped
(`DtorsMapped`, K2). The others hold a constant count of the handle's references (K3: the spawn's `JoinHandle` is
dropped inside `pool()`, before the first dispatch, and `unpark` takes no clone), so `CountOn` holds at a constant
`o`.

- `others_buf_some`, `thr_some_run`: a thread that exists keeps existing, and another thread's step leaves its
  buffer (whatever its mode);
- `keep_other_any`: `keep_other` for a thread in any mode;
- `startKeeps_move`, `startR_move`: one move of another thread within a footprint keeps the start's bytes and the
  count, so meets `StartR`;
- `start_keepOn`, `start_countOn`: the rely up to `M` from the moves before `M`;
- `startOff_of_moves`: `StartOff … 0` from `StartSafe`, the moves of the others at every moment.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverAsm.Threads.Start
open ProverAsm.Threads.Lift (IS)

section Sys
variable {L M B G : Type} {A : Arch L M B G}

/-- **Another thread's step leaves a thread that exists, and its buffer**, whatever its mode (a wake-up changes only
its mode; a spawn makes a thread that did not exist). -/
theorem others_buf_some {S S' : Sys L M B G} {i j : Nat} (hs : Step A j S S') (hji : j ≠ i)
    (ht : (S.thr i).isSome) : (S'.thr i).isSome ∧ S'.buf i = S.buf i := by
  have hij : i ≠ j := fun h ↦ hji h.symm
  cases hs with
  | wake W =>
    refine ⟨?_, rfl⟩
    by_cases hw : W i <;> simp [hij, hw, ht]
  | spawn jj _ _ _ hj _ =>
    have hi : i ≠ jj := by intro e; subst e; rw [hj] at ht; cases ht
    simp [hij, hi, ht]
  | _ => simp [Sys.set, hij, ht]

/-- A thread's own step leaves it existing. -/
theorem self_some {S S' : Sys L M B G} {i : Nat} (hs : Step A i S S') : (S'.thr i).isSome := by
  cases hs <;> simp [Sys.set]

/-- **A thread that exists at a run's start exists at every moment.** -/
theorem thr_some_run (r : Run A) {i : Nat} (h0 : ((r.s 0).thr i).isSome) : ∀ m, ((r.s m).thr i).isSome
  | 0 => h0
  | m + 1 => by
    have ih := thr_some_run r h0 m
    rcases r.next m with hs | hfl | ⟨-, -, he⟩
    · by_cases hw : r.who m = i
      · exact self_some (hw ▸ hs)
      · exact (others_buf_some hs hw ih).1
    · rw [Lift.flush_thr hfl]; exact ih
    · rw [he]; exact ih

end Sys

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)}

/-- **`keep_other` for a thread in any mode**: a move that is not thread `i`'s step keeps `K` on its view, thread
`i` existing there (asleep or woken too: another thread's step leaves its buffer, `others_buf_some`). -/
theorem keep_other_any {i m : Nat} (hi : ((r.s m).thr i).isSome) (hn : ¬ IS r i m) {K : BitVec 64 → Prop}
    (hstep : r.who m ≠ i → Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1)) →
      Lift.Keeps K ((r.s m).view (arch lib Call Spawn) (r.who m)) ((r.s (m + 1)).view (arch lib Call Spawn) (r.who m)))
    (hlib : r.who m ≠ i → ∀ q, K q → ¬ Call.own (r.s (m + 1)).lib q)
    (hflush : r.who m ≠ i → ∀ e ∈ ((r.s m).buf (r.who m)).flatten, ∀ y ∈ e.bytes, ¬ K y.1)
    (hself : r.who m = i → Flush (arch lib Call Spawn) i (r.s m) (r.s (m + 1)) →
      Lift.Keeps K ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i)) :
    Lift.Keeps K ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i) := by
  intro q hq
  rcases r.next m with hs | hfl | ⟨-, -, he⟩
  · have hw : r.who m ≠ i := fun h ↦ hn ⟨h, h ▸ hs⟩
    have hbi := (others_buf_some hs hw hi).2
    have hkq := hstep hw hs q hq
    rcases (step_bufs hs).2 with hmem | ⟨h0, h1⟩
    · rw [view_eq, view_eq, hbi]
      exact foldl_apply_agree _ (hmem q (hlib hw q hq))
    · rw [view_eq, view_eq, h0, h1] at hkq
      simp only [List.flatten_nil, List.foldl_nil] at hkq
      rw [view_eq, view_eq, hbi]
      exact foldl_apply_agree _ hkq
  · by_cases hw : r.who m = i
    · exact hself hw (hw ▸ hfl) q hq
    · obtain ⟨-, hoth, -, hcase⟩ := flush_split hfl
      have hbi := hoth i (Ne.symm hw)
      rcases hcase with ⟨hmem, -⟩ | ⟨A, e, B, hb, -, hmem, -⟩
      · rw [view_eq, view_eq, hbi, hmem]
      · rw [view_eq, view_eq, hbi, hmem]
        refine foldl_apply_agree _ (apply_get _ _ _ fun y hy hyq ↦ hflush hw e ?_ y hy (hyq ▸ hq))
        rw [hb]; simp
  · rw [he]

/-- **The bytes a worker's start asks the others to keep**: its kept bytes `K` and its handle's count at `tp`. -/
def StartK (K : BitVec 64 → Prop) (tp q : BitVec 64) : Prop := K q ∨ InRange tp 8 q

/-- **A move of another thread, for worker `i`'s start** (the whole pool's invariant at `m`, POOL-INV): if another
thread moves at `m`, it is within a footprint `Wr` (`FootAt`) apart from the start's kept bytes and the count
(`StartK`), and the library after the move owns none of them nor `DTORS` (K4). -/
def StartMove (r : Run (arch lib Call Spawn)) (i : Nat) (K : BitVec 64 → Prop) (tp : BitVec 64) (m : Nat) : Prop :=
  r.who m ≠ i → ∃ Wr Rd, FootAt r (r.who m) m Wr Rd ∧ (∀ q, StartK K tp q → ¬ Wr q) ∧
    ∀ q, StartK K tp q ∨ DtorsB q → ¬ Call.own (r.s (m + 1)).lib q

/-- **`DTORS` changes only from `0`** at a move of another thread, on worker `i`'s view (K1: std's `lazy_init`
`lock cmpxchg` with expected value `0` is the only writer of std's `DTORS` key, and it drains; open, named: the
start's half is a guarantee of `StartSafe`'s line, thread 0's a sequential obligation). -/
def DtorsOnce (r : Run (arch lib Call Spawn)) (i m : Nat) : Prop :=
  r.who m ≠ i → ¬ WordAt ((r.s m).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
    Lift.Keeps DtorsB ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i)

/-- **`DTORS` stays mapped** on worker `i`'s view (K2: it is in `.bss`, which no thread unmaps). -/
def DtorsMapped (r : Run (arch lib Call Spawn)) (i m : Nat) : Prop :=
  ∀ q, DtorsB q → (((r.s m).view (arch lib Call Spawn) i).get? q).isSome

/-- **`StartMove` from the whole pool's footprints**: the mover within its footprint `Wf (r.who m) m` (the table of
POOL-INV, `feet_starts`), which is apart from the start's kept bytes and the count (`hap`), the library owning none
of them nor `DTORS` (`hlib`). -/
theorem startMove_of_feet {Wf : Nat → Nat → BitVec 64 → Prop} {i m : Nat} {K : BitVec 64 → Prop} {tp : BitVec 64}
    (hf : r.who m ≠ i → FootAt r (r.who m) m (Wf (r.who m) m) (fun _ ↦ True))
    (hap : ∀ j, j ≠ i → ∀ q, StartK K tp q → ¬ Wf j m q)
    (hlib : ∀ q, StartK K tp q ∨ DtorsB q → ¬ Call.own (r.s (m + 1)).lib q) : StartMove r i K tp m :=
  fun hw ↦ ⟨_, _, hf hw, hap _ hw, hlib⟩

/-- **One move of another thread keeps the start's bytes and the count** on worker `i`'s view: by
`keep_other_any`, the mover within its footprint (`StartMove`); a flush of `i`'s own keeps its whole view
(`self_keeps`). -/
theorem startKeeps_move (h0 : BufsOk (r.s 0)) {i m : Nat} (hthr : ((r.s m).thr i).isSome) (hn : ¬ IS r i m)
    {K : BitVec 64 → Prop} {tp : BitVec 64} (hM : StartMove r i K tp m) :
    Lift.Keeps (StartK K tp) ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i) :=
  keep_other_any hthr hn
    (fun hw hs q hq ↦ by
      obtain ⟨Wr, Rd, hf, hK, hL⟩ := hM hw
      exact (hf.wr ⟨rfl, hs⟩).1 q ⟨hK q hq, hL q (.inl hq)⟩)
    (fun hw q hq ↦ by obtain ⟨-, -, -, -, hL⟩ := hM hw; exact hL q (.inl hq))
    (fun hw e he y hy hq ↦ by obtain ⟨Wr, Rd, hf, hK, -⟩ := hM hw; exact hK _ hq (hf.buf e he y hy))
    fun _ hfl ↦ self_keeps h0 hfl

/-- **One move of another thread meets the start's rely `StartR`**: the kept bytes and the count kept
(`startKeeps_move`), `DTORS` kept unless it was `0` (`DtorsOnce`; a flush of `i`'s own keeps the whole view), and
`DTORS` and the count mapped after it (`DtorsMapped`; the count kept). -/
theorem startR_move (h0 : BufsOk (r.s 0)) {i m : Nat} (hthr : ((r.s m).thr i).isSome) (hn : ¬ IS r i m)
    {K : BitVec 64 → Prop} {tp : BitVec 64} (hM : StartMove r i K tp m) (hD : DtorsOnce r i m)
    (hmap : DtorsMapped r i (m + 1)) :
    StartR K tp ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i) := by
  have hk := startKeeps_move h0 hthr hn hM
  refine ⟨fun q hq ↦ hk q (.inl hq), ?_, fun q hq ha ↦ ?_⟩
  · by_cases hz : WordAt ((r.s m).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0
    · exact .inr hz
    · refine .inl ?_
      by_cases hw : r.who m = i
      · rcases r.next m with hs | hfl | ⟨-, -, he⟩
        · exact absurd ⟨hw, hw ▸ hs⟩ hn
        · exact self_keeps h0 (hw ▸ hfl)
        · intro q _; rw [he]
      · exact hD hw hz
  · rcases hq with hd | ht
    · exact hmap q hd
    · rw [hk q (.inr ht)]; exact ha

/-- **The start's rely up to `M`** (`KeepOn … 0 0 M` at `StartR K tp`) from the moves before `M`, thread `i`
existing at the run's start. -/
theorem start_keepOn (h0 : BufsOk (r.s 0)) {i : Nat} (hthr0 : ((r.s 0).thr i).isSome) {K F : BitVec 64 → Prop}
    {tp : BitVec 64} {M : Nat} (hM : ∀ m < M, StartMove r i K tp m) (hD : ∀ m < M, DtorsOnce r i m)
    (hmap : ∀ m < M, DtorsMapped r i (m + 1)) : Lift.KeepOn r i F (StartR K tp) 0 0 M :=
  fun k _ hk hn _ ↦ startR_move h0 (thr_some_run r hthr0 k) hn (hM k hk) (hD k hk) (hmap k hk)

/-- **The handle's count as the others hold it, up to `M`** (`CountOn … 0 M`), at a constant `o` (K3: no other
thread takes or drops a reference from the run's start on): each move of another keeps the count's bytes
(`startKeeps_move`). -/
theorem start_countOn (h0 : BufsOk (r.s 0)) {i : Nat} (hthr0 : ((r.s 0).thr i).isSome) {K F : BitVec 64 → Prop}
    {tp : BitVec 64} {M x : Nat} (hM : ∀ m < M, StartMove r i K tp m) :
    CountOn r i F tp (fun _ ↦ x) 0 M :=
  fun k _ hk _ ↦ ⟨Nat.le_refl _, fun _ ↦ rfl, fun hn _ hw ↦ hw.of_agree fun j hj ↦
    startKeeps_move h0 (thr_some_run r hthr0 k) hn (hM k hk) _
      (.inr (LibcWitness.inRange_ofNat hj (by decide)))⟩

/-- **The start safe up to every `M`, the rely asked only before its first end**: if `StartSafeAt` holds at each `M`
before which the start has not ended, it holds at every `M`. Past the first end `n₁ ≤ M`, `StartSafeAt` at `n₁`
(whose rely comes before the end) gives the steps' `Quiet` and `AtomOn` up to `n₁`, and the end is there. -/
theorem startSafeAt_of_noEnd {i : Nat} {F : BitVec 64 → Prop} {sp tb p wp t : BitVec 64} {x0 num : Nat}
    (hS : ∀ M, (∀ k < M, ∀ n', n' ≤ k → ¬ StartEndAt r i sp tb p wp t x0 num n') →
      Start.StartSafeAt r i 0 F sp tb p wp t x0 num M) (M : Nat) :
    Start.StartSafeAt r i 0 F sp tb p wp t x0 num M := by
  classical
  by_cases h : ∃ n', n' ≤ M ∧ StartEndAt r i sp tb p wp t x0 num n'
  · obtain ⟨h1, t', ht', hr', hend⟩ := Nat.find_spec h
    rcases hS (Nat.find h) fun k hk n' hn' he ↦ Nat.find_min h (m := n') (by omega) ⟨by omega, he⟩ with
      ⟨⟨hq, ha, -⟩, -⟩ | ⟨n'', h0, h2, rest⟩
    · exact .inr ⟨_, Nat.zero_le _, h1, hq, ha, t', ht', hr', hend⟩
    · exact .inr ⟨n'', h0, by omega, rest⟩
  · exact hS M fun k hk n' hn' he ↦ h ⟨n', by omega, he⟩

/-- **`StartOff` at the run's start from the whole pool's invariant** (POOL-INV item (a)): `StartSafe` at the rely
`StartR (StartKept …) tp` (`startR_hyp`, the library's states owning none of the kept bytes, `DTORS` and the count)
and a constant count of the others' references `x0`, the rely and the count from the others' moves (`StartMove` at
every moment before the start's first end, `DtorsOnce`, `DtorsMapped`): `startSafeAt_of_noEnd`. -/
theorem startOff_of_moves {rt : Runtime} {L : PoolLayout} {S0 : Sys MachineState DataMem Ent G} {Lg : G → Prop}
    {F : BitVec 64 → Prop} {i : Nat} {box tp dp p wp np : BitVec 64} {num nl : Nat}
    (hS : Start.StartSafe lib Call Spawn rt L S0 Lg (StartR (StartKept L i box tp dp p wp np nl num) tp) F)
    (hTA : ThreadsAt lib Call Spawn L S0) (hLM : LibModel rt Call lib L.errnoOff) (hOA : OwnApart Call (ThreadsOwn L))
    (hr0 : r.s 0 = S0) (hlg : ∀ k, Lg (r.s k).lib)
    (hown : ∀ g, Lg g → ∀ q, StartKept L i box tp dp p wp np nl num q ∨ DtorsB q ∨ InRange tp 8 q → ¬ Call.own g q)
    {t0 : Thr MachineState} {sp : BitVec 64} {x0 : Nat}
    (hF : ∀ q, Start.StartWr L i box tp wp num q → ¬ F q) (hx0 : x0 + 3 < 2 ^ 63)
    (hal : (addrOf dtorsKeyLabel).toNat % 8 = 0) (ht0 : (r.s 0).thr i = some t0) (hrun : t0.mode = .run)
    (hstk : Start.StartStackIn L i rt sp) (htls : Start.StartTlsIn L i t0.tb)
    (hap : Start.StartStackApart L i rt sp box tp dp p wp np nl num)
    (hca : Start.StartCountApart L i box tp dp p wp np nl num) (hwa : Start.StartWordsApart L i t0.tb box tp dp p wp np nl num)
    (hmid : Start.StartMid rt sp t0.tb box tp dp p wp np num nl x0 (view t0.st (Vw r i 0)) (Vw r i 0))
    (h0 : BufsOk (r.s 0))
    (hM : ∀ m, (∀ n', n' ≤ m → ¬ StartEndAt r i sp t0.tb p wp tp x0 num n') →
      StartMove r i (StartKept L i box tp dp p wp np nl num) tp m)
    (hD : ∀ m, DtorsOnce r i m) (hmap : ∀ m, DtorsMapped r i m) :
    StartOff r F p i sp t0.tb wp tp x0 num 0 :=
  have hthr0 : ((r.s 0).thr i).isSome := by simp [ht0]
  ⟨fun m hm ↦ absurd hm (Nat.not_lt_zero m), fun M _ ↦ startSafeAt_of_noEnd (fun M hne ↦
    hS hTA hLM hOA r hr0 hlg i 0 M t0 sp box tp dp p wp np x0 num nl (fun _ ↦ x0) (Nat.zero_le M)
      (startR_hyp hown) hF hx0 hal ht0 hrun hstk htls hap hca hwa hmid
      (start_keepOn h0 hthr0 (fun m hm ↦ hM m (hne m hm)) (fun m _ ↦ hD m) fun m _ ↦ hmap _) (Nat.le_refl _)
      (start_countOn h0 hthr0 fun m hm ↦ hM m (hne m hm))) M⟩

/-! ## The starts inside the joint induction (`feet_upto`)

A starting worker's footprint needs its rely (`StartSafe`), and its rely needs the others' footprints: the cycle
`feet_upto` cuts by time. A worker in its start (`St j`, no end of its start up to `m`: `NoEnd j m`) writes only
what its `F j` leaves out: its steps are `Quiet` up to `m + 1` once the rely holds up to `m + 1` (`start_foot`). -/

/-- **`StartSafe`'s conclusion gives the steps' `Quiet` up to `m + 1`** while the start has not ended up to `m`. -/
theorem quiet_of_startSafeAt {i : Nat} {F : BitVec 64 → Prop} {sp tb p wp t : BitVec 64} {x0 num m : Nat}
    (hs : Start.StartSafeAt r i 0 F sp tb p wp t x0 num (m + 1))
    (hne : ∀ n', n' ≤ m → ¬ StartEndAt r i sp tb p wp t x0 num n') : Lift.Quiet r i F 0 (m + 1) := by
  rcases hs with ⟨⟨hq, -⟩, -⟩ | ⟨n', -, hn', hq, -, t', ht', hr', hend⟩
  · exact hq
  · rcases Nat.lt_or_ge m n' with h | h
    · obtain rfl : n' = m + 1 := by omega
      exact hq
    · exact absurd ⟨t', ht', hr', hend⟩ (hne n' h)

/-- **`feet_starts`' `hSafe` from `StartSafe`**: a worker in its start at moment 0 (as `startOff_of_moves`), not
ended up to `m`, the rely `StartR (StartKept …) tp` and a constant count up to `m + 1`: its steps are `Quiet` on `F`
up to `m + 1`. -/
theorem start_quiet {rt : Runtime} {L : PoolLayout} {S0 : Sys MachineState DataMem Ent G} {Lg : G → Prop}
    {F : BitVec 64 → Prop} {i : Nat} {box tp dp p wp np : BitVec 64} {num nl : Nat}
    (hS : Start.StartSafe lib Call Spawn rt L S0 Lg (StartR (StartKept L i box tp dp p wp np nl num) tp) F)
    (hTA : ThreadsAt lib Call Spawn L S0) (hLM : LibModel rt Call lib L.errnoOff) (hOA : OwnApart Call (ThreadsOwn L))
    (hr0 : r.s 0 = S0) (hlg : ∀ k, Lg (r.s k).lib)
    (hown : ∀ g, Lg g → ∀ q, StartKept L i box tp dp p wp np nl num q ∨ DtorsB q ∨ InRange tp 8 q → ¬ Call.own g q)
    {t0 : Thr MachineState} {sp : BitVec 64} {x0 : Nat}
    (hF : ∀ q, Start.StartWr L i box tp wp num q → ¬ F q) (hx0 : x0 + 3 < 2 ^ 63)
    (hal : (addrOf dtorsKeyLabel).toNat % 8 = 0) (ht0 : (r.s 0).thr i = some t0) (hrun : t0.mode = .run)
    (hstk : Start.StartStackIn L i rt sp) (htls : Start.StartTlsIn L i t0.tb)
    (hap : Start.StartStackApart L i rt sp box tp dp p wp np nl num)
    (hca : Start.StartCountApart L i box tp dp p wp np nl num) (hwa : Start.StartWordsApart L i t0.tb box tp dp p wp np nl num)
    (hmid : Start.StartMid rt sp t0.tb box tp dp p wp np num nl x0 (view t0.st (Vw r i 0)) (Vw r i 0))
    {m : Nat} (hne : ∀ n', n' ≤ m → ¬ StartEndAt r i sp t0.tb p wp tp x0 num n')
    (hk : Lift.KeepOn r i F (StartR (StartKept L i box tp dp p wp np nl num) tp) 0 0 (m + 1))
    (hc : CountOn r i F tp (fun _ ↦ x0) 0 (m + 1)) : Lift.Quiet r i F 0 (m + 1) :=
  quiet_of_startSafeAt (hS hTA hLM hOA r hr0 hlg i 0 (m + 1) t0 sp box tp dp p wp np x0 num nl (fun _ ↦ x0)
    (Nat.zero_le _) (startR_hyp hown) hF hx0 hal ht0 hrun hstk htls hap hca hwa hmid hk (Nat.le_refl _) hc) hne

/-- **A starting worker within its footprint at `m`**: its steps `Quiet` on `F` up to `m + 1` and its buffer at the
run's start naming no byte of `F`, it writes and buffers only bytes outside `F`. -/
theorem start_foot {j m : Nat} {F : BitVec 64 → Prop} (hq : Lift.Quiet r j F 0 (m + 1))
    (hb0 : BufIn r j 0 fun q ↦ ¬ F q) : FootAt r j m (fun q ↦ ¬ F q) (fun _ ↦ True) where
  wr hIS := quietAt_anti (fun q h ↦ Classical.not_not.mp h) (hq m (Nat.zero_le _) (Nat.lt_succ_self _) hIS)
  rd _ _ _ _ _ := trivial
  buf := by
    have : ∀ k, k ≤ m → BufIn r j k fun q ↦ ¬ F q := by
      intro k
      induction k with
      | zero => exact fun _ ↦ hb0
      | succ k ih => exact fun hk ↦ bufIn_next (ih (by omega)) fun hIS ↦ (hq k (Nat.zero_le _) (by omega) hIS).2
    exact this m (Nat.le_refl _)

/-- **The handle's count up to `M` at a constant `o`** from the count's bytes kept at each move of another. -/
theorem countOn_of_keeps {i : Nat} {F : BitVec 64 → Prop} {tp : BitVec 64} {M x : Nat}
    (h : ∀ k < M, ¬ IS r i k → Lift.Keeps (InRange tp 8) ((r.s k).view (arch lib Call Spawn) i)
      ((r.s (k + 1)).view (arch lib Call Spawn) i)) :
    CountOn r i F tp (fun _ ↦ x) 0 M :=
  fun k _ hk _ ↦ ⟨Nat.le_refl _, fun _ ↦ rfl, fun hn _ hw ↦ hw.of_agree fun j hj ↦
    h k hk hn _ (LibcWitness.inRange_ofNat hj (by decide))⟩

/-- **The start's rely at one move** on its view: `StartR` at the kept bytes `K` and the count `tp`, and the kept
bytes, the count and the bytes `Kb` kept at that move (the box while it is live, ThreadStart18's `BoxOn`) kept. -/
def StartRl (K : BitVec 64 → Prop) (tp : BitVec 64) (Kb : BitVec 64 → Prop) (d d' : DataMem) : Prop :=
  StartR K tp d d' ∧ Lift.Keeps (fun q ↦ StartK K tp q ∨ Kb q) d d'

/-- `StartR` at more kept bytes is `StartR` at fewer. -/
theorem startR_mono {K K' : BitVec 64 → Prop} {tp : BitVec 64} {d d' : DataMem} (h : StartR K' tp d d')
    (hK : ∀ q, K q → K' q) : StartR K tp d d' :=
  ⟨fun q hq ↦ h.1 q (hK q hq), h.2⟩

/-- **The joint induction with the workers' starts** (POOL-INV): every thread `j` is within its footprint
`Wf j m` at every move (`FootAt`, reads not tracked). Phases:

- a start (`St j`, not ended up to `m`, `NoEnd` shrinking with `m`): its footprint is what `F j` leaves out
  (`hWs`), from its statement (`hSafe`: its rely `StartRl` at each move up to `m` gives its steps' `Quiet` up to
  `m + 1`; from `StartSafe`: `Pool/Table.lean`'s `startIn_of_safe`), its buffer at the run's start naming no
  byte of `F j`; its rely from the others' footprints apart from its kept bytes, its count and `Kb j m` (`hap`),
  the library owning none of them nor `DTORS` (`hlib`, K4), `DTORS` changing only from `0` (`hD`, K1) and mapped
  (`hmap`, K2);
- another phase with its own rely (`In'`, `Rl'`: `drain`), as `feet_upto`'s `hA`, `hB`;
- out of both, within the footprint given `Gm` (`hC`: a walked place, a path not walked, thread 0). -/
theorem feet_starts {St : Nat → Prop} {NoEnd : Nat → Nat → Prop} {K F : Nat → BitVec 64 → Prop}
    {Kb : Nat → Nat → BitVec 64 → Prop}
    {tp : Nat → BitVec 64} {Wf : Nat → Nat → BitVec 64 → Prop}
    {In' : Nat → Nat → Prop} {Rl' : Nat → Nat → DataMem → DataMem → Prop} {Gm : Nat → Prop}
    (h0 : BufsOk (r.s 0)) (hthr : ∀ j, St j → ((r.s 0).thr j).isSome)
    (hne : ∀ j m k, NoEnd j m → k ≤ m → NoEnd j k)
    (hSafe : ∀ j m, St j → NoEnd j m → (∀ k, k ≤ m → ¬ IS r j k → StartRl (K j) (tp j) (Kb j k)
        ((r.s k).view (arch lib Call Spawn) j) ((r.s (k + 1)).view (arch lib Call Spawn) j)) →
      Lift.Quiet r j (F j) 0 (m + 1))
    (hb0 : ∀ j, St j → BufIn r j 0 fun q ↦ ¬ F j q)
    (hWs : ∀ j m, St j → NoEnd j m → ∀ q, ¬ F j q → Wf j m q)
    (hap : ∀ i j m, St i → NoEnd i m → j ≠ i → ∀ q, StartK (K i) (tp i) q ∨ Kb i m q → ¬ Wf j m q)
    (hlib : ∀ i m, St i → NoEnd i m → ∀ q, (StartK (K i) (tp i) q ∨ Kb i m q) ∨ DtorsB q →
      ¬ Call.own (r.s (m + 1)).lib q)
    (hD : ∀ i m, St i → DtorsOnce r i m) (hmap : ∀ i m, St i → DtorsMapped r i m)
    (hG : ∀ M, (∀ j m, m < M → FootAt r j m (Wf j m) (fun _ ↦ True)) → Gm M)
    (hA : ∀ j M, (∀ m, m < M → In' j m → ¬ IS r j m →
        Rl' j m ((r.s m).view (arch lib Call Spawn) j) ((r.s (m + 1)).view (arch lib Call Spawn) j)) →
      ∀ m, m < M → Gm m → In' j m → FootAt r j m (Wf j m) (fun _ ↦ True))
    (hC : ∀ j m, Gm m → ¬ (St j ∧ NoEnd j m) → ¬ In' j m → FootAt r j m (Wf j m) (fun _ ↦ True))
    (hB : ∀ i m, Gm m → In' i m → ¬ IS r i m → (r.who m ≠ i → FootAt r (r.who m) m (Wf (r.who m) m) (fun _ ↦ True)) →
      Rl' i m ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i)) :
    ∀ M j m, m < M → FootAt r j m (Wf j m) (fun _ ↦ True) := by
  refine feet_upto (r := r) (Ft := fun j m ↦ FootAt r j m (Wf j m) (fun _ ↦ True))
    (In := fun j m ↦ (St j ∧ NoEnd j m) ∨ In' j m)
    (Rl := fun j m d d' ↦ ((St j ∧ NoEnd j m) → StartRl (K j) (tp j) (Kb j m) d d') ∧
      (In' j m → Rl' j m d d')) hG ?_ (fun j m hg hn ↦ hC j m hg (fun h ↦ hn (.inl h)) fun h ↦ hn (.inr h)) ?_
  · intro j M hrely m hm hg hin
    by_cases hs : St j ∧ NoEnd j m
    · have hq := hSafe j m hs.1 hs.2 fun k hk hn ↦
        have hsk : St j ∧ NoEnd j k := ⟨hs.1, hne j m k hs.2 hk⟩
        (hrely k (by omega) (.inl hsk) hn).1 hsk
      exact (start_foot hq (hb0 j hs.1)).mono (hWs j m hs.1 hs.2) fun _ h ↦ h
    · exact hA j M (fun m' hm' hin' hn ↦ (hrely m' hm' (.inr hin') hn).2 hin') m hm hg (hin.resolve_left hs)
  · intro i m hg hin hn hmv
    refine ⟨fun hs ↦ ?_, fun h' ↦ hB i m hg h' hn hmv⟩
    -- the start's kept bytes at this move: `K i` and `Kb i m`
    have e1 : ∀ q, StartK (fun q ↦ K i q ∨ Kb i m q) (tp i) q → StartK (K i) (tp i) q ∨ Kb i m q :=
      fun q h ↦ h.elim (fun h ↦ h.elim (fun h ↦ .inl (.inl h)) .inr) fun h ↦ .inl (.inr h)
    have e2 : ∀ q, StartK (K i) (tp i) q ∨ Kb i m q → StartK (fun q ↦ K i q ∨ Kb i m q) (tp i) q :=
      fun q h ↦ h.elim (fun h ↦ h.elim (fun h ↦ .inl (.inl h)) .inr) fun h ↦ .inl (.inr h)
    have hM : StartMove r i (fun q ↦ K i q ∨ Kb i m q) (tp i) m :=
      startMove_of_feet hmv (fun j hw q hq ↦ hap i j m hs.1 hs.2 hw q (e1 q hq))
        fun q hq ↦ hlib i m hs.1 hs.2 q (hq.imp (e1 q) id)
    have hthr' := thr_some_run r (hthr i hs.1) m
    have hk := startKeeps_move h0 hthr' hn hM
    exact ⟨startR_mono (startR_move h0 hthr' hn hM (hD i m hs.1) (hmap i (m + 1) hs.1)) fun _ h ↦ .inl h,
      fun q hq ↦ hk q (e2 q hq)⟩

end

end ProverAsm.Threads.Pool
