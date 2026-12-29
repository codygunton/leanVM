module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EndArith
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.TailWalksDef
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvGrow

/-!
# The streams' cursors at the merge's end in `segments::run` (x86-64)

`segments.rs:443-445` from `3551` on: each stream's cursor becomes `end`'s, four a step (`3584`), then one (`3607`), to
`3614`:

- `EndRun`: the run's words with the first `k` cursors moved, memory the same elsewhere;
- `EndCtx`: what the loops need of the memory at `3551`: the streams' and `end`'s blocks, their windows;
- `CursSt`: a loop's cut. The edge into it is in `EndNext`, the loops are in `EndCurs`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Run)
open ProverAsm.Model.Segments (Start)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Trace (add_apply add_ofNat_apply mul_apply)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Execute.WalkMem (memBytes)
open ProverX64V3Clmul.Execute.SegRun (runBytes)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of eq64)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.Ends (cT_eval)
open ProverX64V3Clmul.Trace (ofNat_toNat')

@[expose] public section

/-- **The run's words at the merge's end**, from memory `d0` (the run `r`, its streams' `Vec` `h`): the counts' maximum
`mx`, the run at the start `S`, its first `k` cursors moved there. -/
structure EndRun [Kraken.Labels] (c : Ctx) (h : VecHdr) (r : Run) (S : Start) (mx : Nat) (d0 d : DataMem) (k : Nat) :
    Prop where
  kept : Kept d0 d
  same : ∀ p, ¬ RunEndW c h r.streams.size p → d.get? p = d0.get? p
  max : WordAt d (c.ma + 760#64) 4 mx
  fp : WordAt d (c.ra + 276#64) 4 S.fp
  nf : WordAt d (c.ra + 280#64) 4 S.nextFree
  next : ∀ i (hi : i < r.streams.size), WordAt d (nextAt h i) 8
    (if i < k then S.cursors.getD i 0 else r.streams[i].next)

/-- **What the loops need of the memory `d0`** at `3551`: output `j` at `o` (the frame's word `176`), `end`'s cursors at
`a` (the frame's word `128`), off what the end writes, as the frame is; the streams' block; windows in both blocks. -/
structure EndCtx [Host] (c : Ctx) (o a : BitVec 64) (h : VecHdr) (n : Nat) (S : Start) (d0 : DataMem) : Prop where
  le : n ≤ h.cap.toNat
  noWrap : 0 < n → NoWrap h.ptr (40 * h.cap.toNat)
  nma : NoWrap c.ma memBytes
  nra : NoWrap c.ra runBytes
  mara : Apart c.ma memBytes c.ra runBytes
  offMa : 0 < n → Apart c.ma memBytes h.ptr (40 * h.cap.toNat)
  offRa : 0 < n → Apart c.ra runBytes h.ptr (40 * h.cap.toNat)
  w176 : WordAt d0 (c.R + 176#64) 8 o.toNat
  w128 : WordAt d0 (c.R + 128#64) 8 a.toNat
  curs : ∀ i < S.cursors.length, WordAt d0 (a + BitVec.ofNat 64 (8 * i)) 8 (S.cursors.getD i 0)
  aOff : ∀ p, InRange a (8 * S.cursors.length) p → ¬ RunEndW c h n p
  frOff : ∀ p, InRange c.R 2448 p → ¬ RunEndW c h n p
  lt60 : S.cursors.length < 2 ^ 60
  winS : ∀ x sz, 0 < sz → 0 < n → x + sz ≤ 40 * h.cap.toNat → WinW c d0 o (h.ptr + BitVec.ofNat 64 x) sz
  winA : ∀ x sz, 0 < sz → x + sz ≤ 8 * S.cursors.length → WinW c d0 o (a + BitVec.ofNat 64 x) sz
  apart : 0 < n → 0 < S.cursors.length → Apart h.ptr (40 * h.cap.toNat) a (8 * S.cursors.length)

/-- **At `3614`**, before `end`'s free. -/
structure AtEndFree [Host] (c : Ctx) (h : VecHdr) (r : Run) (S : Start) (mx : Nat) (d0 : DataMem) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (c.k + 3614)
  rsp : rspOf st.data = c.R
  df : st.data.df = false
  run : EndRun c h r S mx d0 st.data.dmem (min S.cursors.length r.streams.size)

/-- **At a loop's cut** `A`, `k` cursors moved: its windows (regions `14`, `15`) at cursor `k` of the streams and of
`end`. -/
structure CursSt [Host] (c : Ctx) (it o a : BitVec 64) (h : VecHdr) (r : Run) (S : Start) (mx : Nat) (d0 : DataMem)
    (A : Cut2) (k : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop where
  base : BaseG c it g
  o45 : g 45 = o
  g46 : g 46 = nextAt h k
  g47 : g 47 = a + BitVec.ofNat 64 (8 * k)
  df : st.data.df = false
  run : EndRun c h r S mx d0 st.data.dmem k
  at2 : At2 c.k c.m0 Serial.frameSize (Out c) NoH A (fun _ _ ↦ True) g st c.rel

end

public section

/-! ## The run's words -/

variable [Host] {c : Ctx} {it o a : BitVec 64} {h : VecHdr} {r : Run} {S : Start} {mx k : Nat} {d0 d d' : DataMem}

theorem EndCtx.nat (C : EndCtx c o a h r.streams.size S d0) {i : Nat} (hi : i < r.streams.size) :
    (nextAt h i).toNat = h.ptr.toNat + (40 * i + 32) ∧ h.ptr.toNat + (40 * i + 40) ≤ 2 ^ 64 := by
  have h1 := C.noWrap (Nat.zero_lt_of_lt hi)
  have h2 := C.le
  unfold NoWrap at h1
  have h3 : 40 * i + 40 ≤ 40 * h.cap.toNat := by omega
  have h4 : h.ptr.toNat + (40 * i + 40) ≤ 2 ^ 64 := by omega
  refine ⟨?_, h4⟩
  rw [nextAt_eq, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 40 * i + 32) (by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- A cursor's byte is the streams' block's. -/
theorem EndCtx.next_in (C : EndCtx c o a h r.streams.size S d0) {i : Nat} (hi : i < r.streams.size) {p : BitVec 64}
    (hp : InRange (nextAt h i) 8 p) : InRange h.ptr (40 * h.cap.toNat) p := by
  have h1 := C.noWrap (Nat.zero_lt_of_lt hi)
  have h2 := C.le
  obtain ⟨e, h3⟩ := C.nat hi
  unfold NoWrap at h1
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at hp
  rw [ProverX64V3Clmul.Runtime.inRange_iff h1]
  omega

/-- **`m` cursors more**: memory changed only in theirs, which hold `end`'s. -/
theorem EndRun.step (C : EndCtx c o a h r.streams.size S d0) (H : EndRun c h r S mx d0 d k) {m : Nat}
    (hm : k + m ≤ r.streams.size) (hk : Kept d d')
    (hag : ∀ p, (∀ i, k ≤ i → i < k + m → ¬ InRange (nextAt h i) 8 p) → d'.get? p = d.get? p)
    (hw : ∀ i, k ≤ i → i < k + m → WordAt d' (nextAt h i) 8 (S.cursors.getD i 0)) :
    EndRun c h r S mx d0 d' (k + m) := by
  have oMa : ∀ {p}, InRange c.ma memBytes p → d'.get? p = d.get? p := fun {p} hp ↦ hag p fun i _ hi hin ↦ by
    have hi' : i < r.streams.size := by omega
    exact not_inRange_of_apart' C.nma (C.noWrap (Nat.zero_lt_of_lt hi')) (C.offMa (Nat.zero_lt_of_lt hi')) hp
      (C.next_in hi' hin)
  have oRa : ∀ {p}, InRange c.ra runBytes p → d'.get? p = d.get? p := fun {p} hp ↦ hag p fun i _ hi hin ↦ by
    have hi' : i < r.streams.size := by omega
    exact not_inRange_of_apart' C.nra (C.noWrap (Nat.zero_lt_of_lt hi')) (C.offRa (Nat.zero_lt_of_lt hi')) hp
      (C.next_in hi' hin)
  refine ⟨H.kept.trans hk, fun p hp ↦ (hag p fun i _ hi hin ↦ hp (.inr (.inr ⟨i, by omega, hin⟩))).trans (H.same p hp),
    WordAt.of_agree H.max fun x hx ↦ oMa (inRange_off (show 760 + x < 768 by omega)),
    WordAt.of_agree H.fp fun x hx ↦ oRa (inRange_off (show 276 + x < 288 by omega)),
    WordAt.of_agree H.nf fun x hx ↦ oRa (inRange_off (show 280 + x < 288 by omega)), fun i hi ↦ ?_⟩
  by_cases h1 : k ≤ i ∧ i < k + m
  · rw [ite_eq_left h1.2]
    exact hw i h1.1 h1.2
  · have e : (i < k + m) = (i < k) := propext (by omega)
    simp only [e]
    refine WordAt.of_agree (H.next i hi) fun x hx ↦ hag _ fun i' h2 h3 hin ↦ ?_
    obtain ⟨e1, h4⟩ := C.nat hi
    obtain ⟨e2, h5⟩ := C.nat (show i' < r.streams.size by omega)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e2]; omega), e2, BitVec.toNat_add, e1, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (a := x) (by omega), Nat.mod_eq_of_lt (by omega)] at hin
    -- two cursors are forty bytes apart
    have hne : i ≠ i' := fun e ↦ h1 (e ▸ ⟨h2, h3⟩)
    clear * - hin hx hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h6 : 40 * i + 40 ≤ 40 * i' := by omega
      omega
    · have h6 : 40 * i' + 40 ≤ 40 * i := by omega
      omega

/-- **`end`'s cursors** are at `a` all along. -/
theorem EndRun.curs (C : EndCtx c o a h r.streams.size S d0) (H : EndRun c h r S mx d0 d k) {i : Nat}
    (hi : i < S.cursors.length) : WordAt d (a + BitVec.ofNat 64 (8 * i)) 8 (S.cursors.getD i 0) :=
  WordAt.of_agree (C.curs i hi) fun x hx ↦ H.same _ (C.aOff _ (inRange_off (by omega)))

/-- The frame is the same all along. -/
theorem EndRun.frame (C : EndCtx c o a h r.streams.size S d0) (H : EndRun c h r S mx d0 d k) {x n v : Nat}
    (hw : WordAt d0 (c.R + BitVec.ofNat 64 x) n v) (hx : x + n ≤ 2448) : WordAt d (c.R + BitVec.ofNat 64 x) n v :=
  WordAt.of_agree hw fun y hy ↦ H.same _ (C.frOff _ (inRange_off (by omega)))

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
