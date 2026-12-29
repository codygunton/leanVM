module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsInv

/-!
# `merge`'s deltas in `segments::run` (x86-64): the writable windows

The scan of the overlay writes each bucket's `delta`, so the bucket's window is writable: it is apart
from every region of a template, the read-only ones too.

- `WinW`: a window (`WinOk`) apart from every base region;
- `HeadB.winBlkW`: a window of a block of the objects or of the function's that is not the outputs';
- `fresh_rw`: such windows, pairwise apart, are fresh at a template (for `win_next_of`).

`HeadB` may hold at an earlier memory `d0`: the windows' bytes are data memory at any later one
(`WinW.kept`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg)

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverX64V3Clmul.Execute.SegRun (slot outBytes)

@[expose] public section

/-- **A window that may be written**: `WinOk`, apart from every base region. -/
structure WinW [Kraken.Labels] (c : Ctx) (d : DataMem) (o b : BitVec 64) (sz : Nat) : Prop where
  ok : WinOk c d o b sz
  base : ∀ r ∈ Top.baseRegions c, Apart b sz r.1 r.2

end

public section

section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own xb : List Region} {tb : Option GPowHdr}
  {σ : RtState} {d d' : DataMem} {o : BitVec 64}

omit [Host] in
/-- A read-only window at a later memory. -/
theorem WinOk.kept [Kraken.Labels] {c : Ctx} {b : BitVec 64} {sz : Nat}
    (h : WinOk c d o b sz)
    (hk : Kept d d') : WinOk c d' o b sz :=
  ⟨fun i hi ↦ hk _ (h.map i hi), h.noWrap, h.wrs, h.out, h.obj⟩

omit [Host] in
/-- A window at a later memory. -/
theorem WinW.kept [Kraken.Labels] {c : Ctx} {b : BitVec 64} {sz : Nat}
    (h : WinW c d o b sz)
    (hk : Kept d d') : WinW c d' o b sz := ⟨h.ok.kept hk, h.base⟩

/-- **A writable window** (`sz` bytes at its byte `x`) of a block of the objects, or of one of the
function's that is not the outputs' (`HeadB.winBlk`). -/
theorem HeadB.winBlkW [ObPin] (hL : Layout c) (hH : HeadB c s t yp p n j es' bl own xb σ tb d)
    (h176 : WordAt d (c.R + 176#64) 8 o.toNat) {b : BitVec 64} {N : Nat}
    (hK : (b, N) ∈ bl ∨ (b, N) ∈ own ∧ ∀ (ob : BitVec 64) (L : Nat),
      WordAt d (c.R + 24#64) 8 ob.toNat → WordAt d (c.R + 16#64) 8 L → (b, N) ≠ (ob, outBytes * L))
    {x sz : Nat} (hsz : 0 < sz) (hx : x + sz ≤ N) : WinW c d o (b + BitVec.ofNat 64 x) sz := by
  have hlv : (b, N) ∈ xb ++ (bl ++ own) := List.mem_append_right _
    (hK.elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ h.1)
  have p4 := List.pairwise_append.mp (List.pairwise_append.mp (List.pairwise_append.mp
    hH.objs.1.2).1).1
  have hwrs : ∀ w ∈ wrs c, Apart w.1 w.2 b N := fun w hw ↦ by
    rcases hK with h | h
    · exact p4.2.2 w (wrs_eq c ▸ hw) _ h
    · exact hH.wrs_own h.1 w hw
  exact ⟨hH.winBlk hL h176 hK hsz hx,
    (win_of_live hL hH.sofar hlv (hH.sofar.live_of_lv hlv) hwrs hsz hx).2.2.1⟩

/-- **A bucket's window** of output `j`'s table at `o + a`, writable (`HeadB.winBucket`). -/
theorem HeadB.winBucketW [ObPin] (hL : Layout c) (hH : HeadB c s t yp p n j es' bl own xb σ tb d)
    {ctrl : BitVec 64} {a size : Nat}
    {T : ProverAsm.Runtime.HashTable.RawTable Nat ProverAsm.Model.Execute.Cell}
    (h176 : WordAt d (c.R + 176#64) 8 o.toNat)
    (hT : TabF c.KS.ro own d (o + BitVec.ofNat 64 a) ctrl size T) (hoff : TabOff c j a size d)
    (h0 : T.mask ≠ 0) (hsz : 0 < size) {i : Nat} (hi : i ≤ T.mask) :
    WinW c d o (ctrl - BitVec.ofNat 64 (size * (i + 1))) size := by
  have h1 : size * (i + 1) ≤ size * (T.mask + 1) := Nat.mul_le_mul_left _ (by omega)
  have h2 : size * (i + 1) = size * i + size := Nat.mul_succ _ _
  rw [SegWalk.sub_eq_base_add ctrl h1]
  refine hH.winBlkW hL h176 (.inr ⟨hT.blk h0, fun ob' L h24 h16 ↦ ?_⟩) hsz (by
    generalize size * (T.mask + 1) = A at h1 ⊢
    generalize size * (i + 1) = B at h1 h2 ⊢
    omega)
  obtain ⟨ob, _, e, -, -, h24', -⟩ := hH.out_slot h176
  have eo : ob' = ob := BitVec.eq_of_toNat_eq (h24.2.symm.trans h24'.2)
  have h1 := hT.ctrlW
  have h2 := hT.maskW
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h2
  rw [e, ← eo] at h1 h2
  exact hoff ob' L ctrl T.mask h24 h16 h1 h2 h0

end

section

variable [Host] {c : Ctx}

/-- **Writable windows are fresh** (`Fresh2` from region `14`) at a template `B` with output `j`'s
region (ghost `45`) and the windows `rest` after it, new and pairwise apart. -/
theorem fresh_rw {it : BitVec 64} {g : Nat → BitVec 64} (hg : BaseG c it g) {B : Cut2}
    {rest : List (Nat × Nat)} (hrs : B.rs = Serial.baseRs ++ outR :: rest)
    (hborn : ∀ i < rest.length, 14 + i ∈ B.born) {m : MachineData}
    (hW : ∀ q ∈ rest, WinW c m.dmem (g 45) (g q.1) q.2)
    (hap : ∀ (i i' : Nat) (q q' : Nat × Nat), i ≠ i' → rest[i]? = some q → rest[i']? = some q' →
      Apart (g q.1) q.2 (g q'.1) q'.2) : Fresh2 c.m0 m (Out c) B g 14 := by
  have hR := regions_of hg hrs
  have hget : ∀ r b k, 14 ≤ r → (B.regions g)[r]? = some (b, k) →
      ∃ q, rest[r - 14]? = some q ∧ g q.1 = b ∧ q.2 = k := fun r b k hr hb ↦ by
    rw [hR, List.getElem?_append_right (by rw [baseRegions_length]; omega), baseRegions_length,
      List.map_cons, show r - 13 = (r - 14) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_map] at hb
    obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.mp hb
    exact ⟨q, hq, congrArg Prod.fst e, congrArg Prod.snd e⟩
  intro r hr b k hb
  obtain ⟨q, hq, rfl, rfl⟩ := hget r b k hr hb
  have hk : r - 14 < rest.length := (List.getElem?_eq_some_iff.mp hq).1
  have hre : 14 + (r - 14) = r := Nat.add_sub_cancel' hr
  have W := hW q (List.mem_of_getElem? hq)
  refine ⟨W.ok.map, W.ok.noWrap, fun r2 b2 k2 hne h2 _ ↦ ?_,
    fun h ↦ absurd (hre ▸ hborn _ hk) h, fun _ i hi ↦ .inl (W.ok.out i hi)⟩
  rcases (show r2 < 13 ∨ r2 = 13 ∨ 14 ≤ r2 by omega) with h13 | rfl | h14
  · rw [hR, List.getElem?_append_left (by rw [baseRegions_length]; exact h13)] at h2
    exact W.base _ (List.mem_of_getElem? h2)
  · rw [hR, List.getElem?_append_right (Nat.le_of_eq (baseRegions_length c)), baseRegions_length,
      List.map_cons, Nat.sub_self, List.getElem?_cons_zero] at h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h2)
    exact W.ok.obj
  · obtain ⟨q2, hq2, rfl, rfl⟩ := hget r2 b2 k2 h14 h2
    exact hap (r - 14) (r2 - 14) q q2 (by omega) hq hq2

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
