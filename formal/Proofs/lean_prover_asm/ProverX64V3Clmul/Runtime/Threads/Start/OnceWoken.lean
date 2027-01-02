import ProverX64V3Clmul.Runtime.Threads.Start.OnceTrace
import ProverX64V3Clmul.Runtime.Threads.Pool.DispLate

/-!
# The pool's `Woken` from the workers' starts (threads, a thread's start)

`site0_rely`'s `hwk` (`Pool/Site0Run.lean`) asks, at each move `m` of the opening that is not thread 0's step,
`Woken T wp σ.thr` from thread 0's view at `m` to its view at `m + 1`. Of worker `i`, `Woken` reads its record's words
(`RecW wp i`: the handle word and the `Once` word). So (`hwk_of_starts`) it holds when

- thread 0's buffer names no record byte at the move's two moments, so that its view is memory on them; and
- for each worker `i` at the move, either the move keeps `i`'s record on memory (`RecKept`), or the move lies in the
  window of `i`'s start (`StartCovers`: `once_mem`'s `OnceWin` with `num = i` and the handle `thr i`, the move and the
  moment after it in the window, and no end of the start before the moment after it).

`woken_win` is a worker's part of `Woken` in the window, from `OnceWin`: before the `xchgl` the `Once` word is not `0`
on memory, after it the word is `0` and the handle word the start's handle.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Threads.Pool (BufIn)

section
variable [Kraken.Labels]

/-- Two memories agree on worker `i`'s record's words. -/
def RecAgree (wp : BitVec 64) (i : Nat) (d e : DataMem) : Prop :=
  ∀ q, RecW wp i q → d.get? q = e.get? q

theorem RecAgree.once {wp : BitVec 64} {i : Nat} {d e : DataMem} (h : RecAgree wp i d e) {v : Nat}
    (hw : WordAt e (onceAddr wp i) 4 v) : WordAt d (onceAddr wp i) 4 v :=
  Pool.wordAt_of hw fun k hk ↦ h _ (.inr (by unfold InRange; bv_omega))

theorem RecAgree.symm {wp : BitVec 64} {i : Nat} {d e : DataMem} (h : RecAgree wp i d e) : RecAgree wp i e d :=
  fun q hq ↦ (h q hq).symm

theorem RecAgree.trans {wp : BitVec 64} {i : Nat} {d e f : DataMem} (h : RecAgree wp i d e)
    (h' : RecAgree wp i e f) : RecAgree wp i d f :=
  fun q hq ↦ (h q hq).trans (h' q hq)

theorem RecAgree.thr {wp : BitVec 64} {i : Nat} {d e : DataMem} (h : RecAgree wp i d e) :
    threadOf d wp i = threadOf e wp i := by
  unfold threadOf
  refine congrArg _ (wordOf_congr fun k hk ↦ h _ (.inl ?_))
  unfold InRange workerThread
  simp only [Nat.add_zero]
  bv_omega

omit [Kraken.Labels] in
/-- The handle word holding `tp` is the handle `tp`. -/
theorem threadOf_of {wp tp : BitVec 64} {i : Nat} {d : DataMem}
    (h : WordAt d (wp + BitVec.ofNat 64 (workerBytes * i + workerThread)) 8 tp.toNat) : threadOf d wp i = tp := by
  unfold threadOf
  rw [show workerBytes * i + workerThread = workerBytes * i by simp [workerThread]] at h
  rw [h.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **Worker `i`'s part of `Woken`** from `d` to `d'`. -/
def WokenAt (wp : BitVec 64) (i : Nat) (tp : BitVec 64) (d d' : DataMem) : Prop :=
  (WordAt d (onceAddr wp i) 4 0 → WordAt d' (onceAddr wp i) 4 0 ∧ threadOf d' wp i = threadOf d wp i) ∧
    (¬ WordAt d (onceAddr wp i) 4 0 → WordAt d' (onceAddr wp i) 4 0 → threadOf d' wp i = tp)

/-- `WokenAt` reads only the record's words. -/
theorem WokenAt.congr {wp tp : BitVec 64} {i : Nat} {d d' e e' : DataMem} (h : WokenAt wp i tp e e')
    (hd : RecAgree wp i d e) (hd' : RecAgree wp i d' e') : WokenAt wp i tp d d' :=
  ⟨fun hw ↦ ⟨hd'.once (h.1 (hd.symm.once hw)).1, hd'.thr.trans ((h.1 (hd.symm.once hw)).2.trans hd.thr.symm)⟩,
    fun hn hw ↦ hd'.thr.trans (h.2 (fun h' ↦ hn (hd.once h')) (hd'.symm.once hw))⟩

/-- A memory that keeps the record changes nothing of it. -/
theorem wokenAt_of_agree {wp tp : BitVec 64} {i : Nat} {d d' : DataMem} (h : RecAgree wp i d' d) :
    WokenAt wp i tp d d' :=
  ⟨fun hw ↦ ⟨h.once hw, h.thr⟩, fun hn hw ↦ absurd (h.symm.once hw) hn⟩

omit [Kraken.Labels] in
/-- `Woken` is each worker's `WokenAt`. -/
theorem woken_of_at {T : Nat} {wp : BitVec 64} {thr : Nat → BitVec 64} {d d' : DataMem}
    (h : ∀ i, 0 < i → i < T → WokenAt wp i (thr i) d d') : Woken T wp thr d d' := h

end

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)}

/-- **A thread's view is memory on a byte its buffer names not.** -/
theorem view_get_of_bufIn {j m : Nat} {B : BitVec 64 → Prop} (h : BufIn r j m B) {q : BitVec 64} (hq : ¬ B q) :
    ((r.s m).view (arch lib Call Spawn) j).get? q = (r.s m).mem.get? q := by
  rw [Pool.view_eq]
  refine Lift.get_apply_nmem _ _ _ fun hm ↦ ?_
  obtain ⟨x, hx, hxq⟩ := List.mem_map.1 hm
  obtain ⟨e, he, hxe⟩ := List.mem_flatMap.1 hx
  exact hq (hxq ▸ h e he x hxe)

/-- The move at `m` keeps worker `i`'s record on memory. -/
def RecKept (r : Run (arch lib Call Spawn)) (wp : BitVec 64) (i m : Nat) : Prop :=
  RecAgree wp i (r.s (m + 1)).mem (r.s m).mem

/-- **The move at `m` lies in the window of worker `i`'s start** with handle `tp`: `once_mem`'s `OnceWin` with
`num = i`, from `n ≤ m` to `M ≥ m + 1`, and the start not at its end before `m + 1`. -/
def StartCovers (r : Run (arch lib Call Spawn)) (wp : BitVec 64) (i : Nat) (tp : BitVec 64) (m : Nat) : Prop :=
  ∃ (sp tb p : BitVec 64) (x0 n M : Nat), OnceWin r i sp tb p wp tp x0 i n M ∧ n ≤ m ∧ m + 1 ≤ M ∧
    ∀ j, n ≤ j → j < m + 1 → ∀ t', (r.s j).thr i = some t' →
      ¬ StartEnd lib sp tb p wp tp x0 i (view t'.st ((r.s j).view (arch lib Call Spawn) i))

/-- **Worker `i`'s part of `Woken` on memory, in its start's window** (`OnceWin`): before the `xchgl` the `Once`
word is not `0`; after it the word is `0` and the handle word `tp`, at both moments. -/
theorem woken_win {wp tp : BitVec 64} {i m : Nat} (h : StartCovers r wp i tp m) :
    WokenAt wp i tp (r.s m).mem (r.s (m + 1)).mem := by
  obtain ⟨sp, tb, p, x0, n, M, ⟨x, hx⟩, hn, hM, hno⟩ := h
  have hm := hx m hn (by omega) fun j h1 h2 ↦ hno j h1 (by omega)
  have hm1 := hx (m + 1) (by omega) hM hno
  refine ⟨fun hw ↦ ?_, fun hn0 hw ↦ ?_⟩
  · have hxm : x < m := Nat.lt_of_not_le fun h ↦ hm.1 h hw
    have hp := hm.2 hxm
    have hp1 := hm1.2 (by omega)
    exact ⟨hp1.1, (threadOf_of hp1.2.1).trans (threadOf_of hp.2.1).symm⟩
  · have hxm : x < m + 1 := Nat.lt_of_not_le fun h ↦ hm1.1 h hw
    exact threadOf_of (hm1.2 hxm).2.1

/-- **`site0_rely`'s `hwk` from the workers' starts**: from `s` to `n₀`, thread 0's buffer naming no byte of a
worker's record, and at each move that is not thread 0's step each worker either kept on memory or in its start's
window with the handle `thr i`, thread 0's views change as `Woken` says. -/
theorem hwk_of_starts {T s n₀ : Nat} {wp : BitVec 64} {thr : Nat → BitVec 64}
    (hb : ∀ m, s ≤ m → m ≤ n₀ → BufIn r 0 m fun q ↦ ∀ i, 0 < i → i < T → ¬ RecW wp i q)
    (hi : ∀ m, s ≤ m → m < n₀ → ¬ Lift.IS r 0 m → ∀ i, 0 < i → i < T →
      RecKept r wp i m ∨ StartCovers r wp i (thr i) m) :
    ∀ m, s ≤ m → m < n₀ → ¬ Lift.IS r 0 m → Woken T wp thr ((r.s m).view (arch lib Call Spawn) 0)
      ((r.s (m + 1)).view (arch lib Call Spawn) 0) := by
  intro m h1 h2 hn
  have hv : ∀ k, s ≤ k → k ≤ n₀ → ∀ i, 0 < i → i < T →
      RecAgree wp i ((r.s k).view (arch lib Call Spawn) 0) (r.s k).mem := fun k k1 k2 i i0 iT q hq ↦
    view_get_of_bufIn (hb k k1 k2) fun h ↦ h i i0 iT hq
  refine woken_of_at fun i i0 iT ↦ ?_
  refine WokenAt.congr ?_ (hv m h1 (by omega) i i0 iT) (hv (m + 1) (by omega) h2 i i0 iT)
  exact (hi m h1 h2 hn i i0 iT).elim wokenAt_of_agree woken_win

end

end ProverAsm.Threads.Start
