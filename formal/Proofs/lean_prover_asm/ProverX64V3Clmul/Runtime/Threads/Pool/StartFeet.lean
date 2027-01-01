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

/-- **`StartOff` at the run's start from the whole pool's invariant** (POOL-INV item (a)): `startOff_of_safe` at
the rely `StartR (StartKept …) tp` (`startR_hyp`, the library's states owning none of the kept bytes, `DTORS` and the
count) and a constant count of the others' references `x0`, the rely and the count from the others' moves
(`StartMove`, `DtorsOnce`, `DtorsMapped` at every moment). -/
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
    (h0 : BufsOk (r.s 0)) (hM : ∀ m, StartMove r i (StartKept L i box tp dp p wp np nl num) tp m)
    (hD : ∀ m, DtorsOnce r i m) (hmap : ∀ m, DtorsMapped r i m) :
    StartOff r F p i sp t0.tb wp tp x0 num 0 :=
  have hthr0 : ((r.s 0).thr i).isSome := by simp [ht0]
  startOff_of_safe (o := fun _ ↦ x0) hS hTA hLM hOA hr0 hlg (startR_hyp hown) hF hx0 hal ht0 hrun hstk htls hap
    hca hwa hmid (Nat.le_refl _) (fun _ ↦ start_keepOn h0 hthr0 (fun m _ ↦ hM m) (fun m _ ↦ hD m) fun m _ ↦ hmap _)
    fun _ ↦ start_countOn h0 hthr0 fun m _ ↦ hM m

end

end ProverAsm.Threads.Pool
