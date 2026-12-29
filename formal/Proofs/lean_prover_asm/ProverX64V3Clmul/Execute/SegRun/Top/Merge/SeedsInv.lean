module

public import ProverX64V3Clmul.Execute.ExecOnce.MemDrop.ScanDef
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsCell
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsTab
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsWin
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsPDef

/-!
# `merge`'s seeds check in `segments::run` (x86-64): the scan's invariant and windows

The scan of a table's full buckets as the merge compiles it, the iterator (`ExecOnce.MemDrop.It`) in
group `G` from bit `j0` after `v` full buckets, in the ghosts `80` to `83`:

- `Scan`: the items left, the group's mask, its buckets' end, the next group; the `v` buckets passed
  hold memory's cells. `Scan.start`, `Scan.nextGroup`, `Scan.pass` move it;
- `Bkt`: the bucket the mask gives, its window (ghost `46`) and address (`bucketEnd`);
- `HeadB.winGroup`, `HeadB.winBucket`: the windows of the table of output `j` (`TabF`), its block not
  the outputs' (`TabOff`);
- `SeedAt`: the facts at every cut of the scan: `SeedsP`, the table and memory (`SeedF`), the next
  output's address at the frame's word `936`, and the cut's own (`Q`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState Mem Cell)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg memCell)

open ProverAsm.Runtime.HashTable (RawTable)

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverX64V3Clmul.Trace (add_apply)

open ProverX64V3Clmul.Execute.SegRun (slot outBytes)

open ProverX64V3Clmul.Execute.SegRun.Worker (fullBits iter_ctz ctz32_apply step79_apply end_apply
  of_mem_fullList)

open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (It lit_add sub_sub_ofNat)

open ProverX64V3Clmul.Execute.WalkMem (MemHdrs)

@[expose] public section

/-- `tzcnt` of 32 bits. -/
def tz (x : BitVec 64) : Nat := (x.setWidth 32).ctz.toNat

/-- **The scan in group `G` from bit `j0`**, `v` full buckets passed (each memory's cell), `u` of the
items taken off the count (`v` at the head, `v + 1` once a bucket is asked for): ghosts `80` to
`83`. -/
structure Scan (T : RawTable Nat Cell) (m : Mem GPow) (ctrl : BitVec 64) (g : Nat → BitVec 64)
    (G j0 v u : Nat) : Prop where
  j0le : j0 ≤ 16
  le : v ≤ T.fullList.length
  it : v < T.fullList.length → It T G j0 v
  items : g 80 = BitVec.ofNat 64 (T.fullList.length - u)
  mask : (g 81).toNat % 2 ^ 16 = fullBits T G >>> j0 <<< j0
  bend : g 82 = ctrl - BitVec.ofNat 64 (640 * G)
  next : g 83 = ctrl + BitVec.ofNat 64 (16 * (G + 1))
  done : ∀ i ∈ T.fullList.take v, memCell m (T.key i) = T.val i

/-- **The bucket the mask gives**: bucket `i = 16 G + tzcnt(mask)`, the window (ghost `46`) at its 40
bytes. -/
structure Bkt (T : RawTable Nat Cell) (ctrl : BitVec 64) (g : Nat → BitVec 64) (G v i : Nat) :
    Prop where
  lt : v < T.fullList.length
  nz : (g 81).toNat % 2 ^ 16 ≠ 0
  idx : i = 16 * G + tz (g 81)
  win : g 46 = ctrl - BitVec.ofNat 64 (40 * (i + 1))

/-- **The facts at the seeds' scan's cuts**: `SeedsP`; the seeds' table and memory (`SeedF`); the
next output's address at the frame's word `936` (`OutDone.next` at the merge's end); the cut's own
facts `Q`. -/
def SeedAt [ObPin] [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (tb : Option GPowHdr)
    (lines : Nat → BitVec 64 × Nat) (ctrl : BitVec 64) (T : RawTable Nat Cell) (mm : Mem GPow)
    (hm : MemHdrs) (Q : (Nat → BitVec 64) → MachineData → Prop) :
    (Nat → BitVec 64) → MachineData → Prop := fun g m ↦
  SeedsP c s t yp p n j es' bl own tb lines g m ∧
    SeedF c p n j yp bl own m.dmem (g 45) ctrl T mm hm ∧
    WordAt m.dmem (c.R + 936#64) 8 (g 45 + 584#64).toNat ∧ Q g m

end

public section

/-! ## The iterator -/

/-- `ctrl - A + (A + y)`. -/
theorem sub_add_off (a : BitVec 64) (A y : Nat) :
    a - BitVec.ofNat 64 A + BitVec.ofNat 64 (A + y) = a + BitVec.ofNat 64 y := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

section

variable {T : RawTable Nat Cell} {m : Mem GPow} {ctrl : BitVec 64} {g g' : Nat → BitVec 64}
  {G j0 v u i : Nat}

/-- The scan's facts across an edge that keeps its ghosts. -/
theorem Scan.congr (S : Scan T m ctrl g G j0 v u) (e80 : g' 80 = g 80) (e81 : g' 81 = g 81)
    (e82 : g' 82 = g 82) (e83 : g' 83 = g 83) : Scan T m ctrl g' G j0 v u :=
  ⟨S.j0le, S.le, S.it, e80.trans S.items, by rw [e81]; exact S.mask, e82.trans S.bend,
    e83.trans S.next, S.done⟩

/-- One item more off the count (`sub $1`). -/
theorem Scan.take (S : Scan T m ctrl g G j0 v v) (hv : v < T.fullList.length)
    (e80 : g' 80 = g 80 - BitVec.ofNat 64 1) (e81 : g' 81 = g 81) (e82 : g' 82 = g 82)
    (e83 : g' 83 = g 83) : Scan T m ctrl g' G j0 v (v + 1) := by
  refine ⟨S.j0le, S.le, S.it, ?_, by rw [e81]; exact S.mask, e82.trans S.bend, e83.trans S.next,
    S.done⟩
  rw [e80, S.items, show T.fullList.length - v = T.fullList.length - (v + 1) + 1 by omega,
    BitVec.ofNat_add, BitVec.add_sub_cancel]

theorem Bkt.congr (B : Bkt T ctrl g G v i) (e81 : g' 81 = g 81) (e46 : g' 46 = g 46) :
    Bkt T ctrl g' G v i :=
  ⟨B.lt, by rw [e81]; exact B.nz, by rw [e81]; exact B.idx, e46.trans B.win⟩

/-- **The iterator's bucket**: the `v`-th full bucket, below the mask, full; past it the group's
mask is its bits from the next one on. -/
theorem Bkt.facts (S : Scan T m ctrl g G j0 v u) (B : Bkt T ctrl g G v i) :
    T.fullList[v]? = some i ∧ i ≤ T.mask ∧ T.Full i ∧ tz (g 81) + 1 ≤ 16 ∧
      (v + 1 < T.fullList.length → It T G (tz (g 81) + 1) (v + 1)) ∧
      (BinOp.apply .and .W32 (g 81) (BinOp.apply .sub .W32 (g 81) (BitVec.ofNat 64 1))).toNat %
        2 ^ 16 = fullBits T G >>> (tz (g 81) + 1) <<< (tz (g 81) + 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := iter_ctz S.mask B.nz
  have I := S.it B.lt
  obtain ⟨c1, c2, c3⟩ := I.cur h1 h2 h3 h4
  rw [show 16 * G + ((g 81).setWidth 32).ctz.toNat = i from B.idx.symm] at c1 c2 c3
  refine ⟨c1, c2, c3, h2, fun hmore ↦ I.after h1 h2 h4 ?_ hmore, h5⟩
  exact c1.trans (congrArg some B.idx)

/-- **Past a bucket equal to memory's cell**: one more full bucket passed. -/
theorem Scan.pass (S : Scan T m ctrl g G j0 v (v + 1)) (B : Bkt T ctrl g G v i)
    (hc : memCell m (T.key i) = T.val i) (e80 : g' 80 = g 80)
    (e81 : g' 81 = BinOp.apply .and .W32 (g 81) (BinOp.apply .sub .W32 (g 81) (BitVec.ofNat 64 1)))
    (e82 : g' 82 = g 82) (e83 : g' 83 = g 83) :
    Scan T m ctrl g' G (tz (g 81) + 1) (v + 1) (v + 1) := by
  obtain ⟨h1, -, -, h4, h5, h6⟩ := B.facts S
  refine ⟨h4, B.lt, h5, e80.trans S.items, by rw [e81]; exact h6, e82.trans S.bend,
    e83.trans S.next, fun x hx ↦ ?_⟩
  rw [List.take_add_one, h1, Option.toList_some] at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact S.done x hx
  · rw [List.mem_singleton.mp hx]
    exact hc

/-- **The next group**: with no full bucket left in this one and an item left, group `G + 1` is
whole; its mask in ghost `81`, the buckets' end 640 bytes lower, the next group 16 higher. -/
theorem Scan.nextGroup (S : Scan T m ctrl g G j0 v (v + 1)) (hs : T.Shape)
    (hv : v < T.fullList.length) (hz : fullBits T G >>> j0 <<< j0 = 0)
    (e80 : g' 80 = g 80) (e81 : (g' 81).toNat % 2 ^ 16 = fullBits T (G + 1))
    (e82 : g' 82 = BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709550976) (g 82))
    (e83 : g' 83 = BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 83)) :
    Scan T m ctrl g' (G + 1) 0 v (v + 1) := by
  refine ⟨Nat.zero_le _, S.le, fun _ ↦ ((S.it hv).next hs hz).2, e80.trans S.items, ?_, ?_, ?_,
    S.done⟩
  · rw [e81, Nat.shiftRight_zero, Nat.shiftLeft_zero]
  · have h640 : BitVec.ofNat 64 18446744073709550976 + g 82 = g 82 - BitVec.ofNat 64 640 :=
      lit_add (k := 640) (by decide) (by norm_num) (g 82)
    show _ = ctrl - BitVec.ofNat 64 (640 * G + 640)
    rw [e82, add_apply, h640, S.bend, sub_sub_ofNat]
  · show _ = ctrl + BitVec.ofNat 64 (16 * (G + 1) + 16)
    rw [e83, add_apply, S.next, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]

end

section

variable [Kraken.Labels] {T : RawTable Nat Cell} {ctrl : BitVec 64} {g : Nat → BitVec 64}
  {G v i : Nat}

/-- **`bucketEnd`**: `40 tzcnt(mask)` below the group's buckets' end. -/
theorem bucketEnd_eval (E : Env) :
    bucketEnd.eval E = E.vars 82 - BitVec.ofNat 64 (40 * tz (E.vars 81)) := by
  show BinOp.apply .add .W64 (E.vars 82) (BinOp.apply .mul .W64
    (BinOp.apply .add .W64 (UnOp.apply .neg .W64 (UnOp.apply .ctz .W32 (E.vars 81)))
      (BinOp.apply .mul .W64 (UnOp.apply .neg .W64 (UnOp.apply .ctz .W32 (E.vars 81)))
        (BitVec.ofNat 64 4))) (BitVec.ofNat 64 8)) =
    E.vars 82 - BitVec.ofNat 64 (40 * ((E.vars 81).setWidth 32).ctz.toNat)
  rw [step79_apply, ctz32_apply, end_apply]

/-- **The bucket from the mask**, its window 40 bytes below `bucketEnd`: in an environment `E` with
the ghosts `g`. -/
theorem Bkt.mk' {m : Mem GPow} {j0 u : Nat} (S : Scan T m ctrl g G j0 v u)
    (hv : v < T.fullList.length) (hnz : (g 81).toNat % 2 ^ 16 ≠ 0) {E : Env} (hE : E.vars = g)
    (h46 : g 46 = bucketEnd.eval E - BitVec.ofNat 64 40) :
    Bkt T ctrl g G v (16 * G + tz (g 81)) := by
  refine ⟨hv, hnz, rfl, ?_⟩
  rw [h46, bucketEnd_eval, hE, S.bend, sub_sub_ofNat, sub_sub_ofNat]
  congr 2
  ring

/-- **The window's alias**: `bucketEnd` is 40 past the window's base. -/
theorem Bkt.alias {m : Mem GPow} {j0 u : Nat} (S : Scan T m ctrl g G j0 v u)
    (B : Bkt T ctrl g G v i) {E : Env} (hE : E.vars = g) {r : Nat} (hb : E.base r = g 46) :
    bucketEnd.eval E = E.base r + BitVec.ofInt 64 40 := by
  rw [hb, B.win, bucketEnd_eval, hE, S.bend, sub_sub_ofNat, B.idx,
    show 40 * (16 * G + tz (g 81) + 1) = 640 * G + 40 * tz (g 81) + 40 by ring, BitVec.ofNat_add _ 40,
    ← BitVec.sub_sub]
  exact (BitVec.sub_add_cancel _ _).symm

end

/-! ## The table's windows -/

section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own xb : List Region} {tb : Option GPowHdr}
  {σ : RtState} {d : DataMem} {o ctrl : BitVec 64} {a size : Nat} {T : RawTable Nat Cell}

omit [Host] in
/-- A table with a full bucket is allocated. -/
theorem TabF.mask_ne {ro : List Region} {q : BitVec 64} (hT : TabF ro own d q ctrl size T) {v : Nat}
    (hv : v < T.fullList.length) : T.mask ≠ 0 := fun h ↦ by
  rw [hT.empty h] at hv
  exact absurd hv (Nat.not_lt_zero v)

/-- **A window of a table of output `j`**: `sz` bytes at byte `x` of its block. -/
theorem HeadB.winTab [ObPin] (hL : Layout c) (hH : HeadB c s t yp p n j es' bl own xb σ tb d)
    (h176 : WordAt d (c.R + 176#64) 8 o.toNat)
    (hT : TabF c.KS.ro own d (o + BitVec.ofNat 64 a) ctrl size T) (hoff : TabOff c j a size d)
    (h0 : T.mask ≠ 0) {x sz : Nat} (hsz : 0 < sz)
    (hx : x + sz ≤ size * (T.mask + 1) + T.mask + 1 + 16) :
    WinOk c d o (ctrl - BitVec.ofNat 64 (size * (T.mask + 1)) + BitVec.ofNat 64 x) sz := by
  refine hH.winBlk hL h176 (.inr ⟨hT.blk h0, fun ob' L h24 h16 ↦ ?_⟩) hsz hx
  obtain ⟨ob, _, e, -, -, h24', -⟩ := hH.out_slot h176
  have eo : ob' = ob := BitVec.eq_of_toNat_eq (h24.2.symm.trans h24'.2)
  have h1 := hT.ctrlW
  have h2 := hT.maskW
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h2
  rw [e, ← eo] at h1 h2
  exact hoff ob' L ctrl T.mask h24 h16 h1 h2 h0

/-- **A group's window**: the 16 control bytes from `16 G`, the group whole or the first; the first
group of a table of one bucket is hashbrown's static empty one. -/
theorem HeadB.winGroup [ObPin] (hL : Layout c) (hKR : KitRoOff c)
    (hH : HeadB c s t yp p n j es' bl own xb σ tb d) (h176 : WordAt d (c.R + 176#64) 8 o.toNat)
    (hT : TabF c.KS.ro own d (o + BitVec.ofNat 64 a) ctrl size T) (hoff : TabOff c j a size d)
    {G : Nat} (hG : G = 0 ∨ T.mask ≠ 0 ∧ 16 * G + 16 ≤ T.mask + 1) :
    WinOk c d o (ctrl + BitVec.ofNat 64 (16 * G)) 16 := by
  by_cases h0 : T.mask = 0
  · obtain rfl : G = 0 := hG.resolve_right fun h ↦ h.1 h0
    have e : ctrl + BitVec.ofNat 64 (16 * 0) = ctrl := BitVec.add_zero ctrl
    rw [e]
    exact hH.winRo hKR h176 (hT.ro h0) hT.align
  · have h := hH.winTab hL h176 hT hoff h0 (x := size * (T.mask + 1) + 16 * G) (sz := 16)
      (by decide) (by generalize size * (T.mask + 1) = A; omega)
    rwa [sub_add_off] at h

/-- **A bucket's window**: bucket `i`'s `size` bytes. -/
theorem HeadB.winBucket [ObPin] (hL : Layout c) (hH : HeadB c s t yp p n j es' bl own xb σ tb d)
    (h176 : WordAt d (c.R + 176#64) 8 o.toNat)
    (hT : TabF c.KS.ro own d (o + BitVec.ofNat 64 a) ctrl size T) (hoff : TabOff c j a size d)
    (h0 : T.mask ≠ 0) (hsz : 0 < size) {i : Nat} (hi : i ≤ T.mask) :
    WinOk c d o (ctrl - BitVec.ofNat 64 (size * (i + 1))) size := by
  have h1 : size * (i + 1) ≤ size * (T.mask + 1) := Nat.mul_le_mul_left _ (by omega)
  have h2 : size * (i + 1) = size * i + size := Nat.mul_succ _ _
  rw [SegWalk.sub_eq_base_add ctrl h1]
  exact hH.winTab hL h176 hT hoff h0 hsz (by
    generalize size * (T.mask + 1) = A at h1 ⊢
    generalize size * (i + 1) = B at h1 h2 ⊢
    omega)

/-! ## `SeedsP` across a leaf -/

variable {lines : Nat → BitVec 64 × Nat}

/-- `SeedsP` where memory, the direction flag and its two ghosts are the same. -/
theorem SeedsP.move [ObPin] {g g' : Nat → BitVec 64} {m m' : MachineData}
    (h : SeedsP c s t yp p n j es' bl own tb lines g m) (e50 : g' 50 = g 50) (e45 : g' 45 = g 45)
    (hd : m'.dmem = m.dmem) (hdf : m'.df = m.df) :
    SeedsP c s t yp p n j es' bl own tb lines g' m' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨e50.trans h1, hdf.trans h2, h3, ?_, ?_⟩
  · rw [hd, e45]
    exact h4
  · rw [hd]
    exact h5

/-- **`SeedsP` across writes on the call's stack** (`W`) off the frame but its words `936`, `36`
and `160` (`hfr`), the runtime unchanged (`HeadB.keepFr`). -/
theorem SeedsP.keep [ObPin] (hL : Layout c) {g : Nat → BitVec 64} {m m' : MachineData}
    (h : SeedsP c s t yp p n j es' bl own tb lines g m) (hdf : m'.df = m.df)
    (hk : Kept m.dmem m'.dmem) {W : BitVec 64 → Prop} (hso : SameOutside m.dmem m'.dmem W)
    (hW : ∀ q, W q → scratch c.m0 (c.S + ExecOnce.segRunFrame) q)
    (hfr : ∀ u, u < 2448 → (u < 936 ∨ 944 ≤ u) → (u < 36 ∨ 40 ≤ u) → (u < 160 ∨ 168 ≤ u) →
      m'.dmem.get? (c.R + BitVec.ofNat 64 u) = m.dmem.get? (c.R + BitVec.ofNat 64 u)) :
    SeedsP c s t yp p n j es' bl own tb lines g m' := by
  obtain ⟨h50, hdf0, hok, h176, σ', ab, hH, hAE, hlo, hEW, hoff⟩ := h
  have hso0 := hH.sofar
  refine ⟨h50, hdf.trans hdf0, hok, WordAt.of_agree h176 fun i hi ↦ ?_, σ', ab,
    hH.keepFr hL hk hso hW fun u hu _ h2 h3 h4 ↦ hfr u hu (by omega) h3 h4,
    hAE.agree (fun i hi ↦ ?_) fun x ⟨r, hr, hin⟩ ↦ ?_, hlo,
    hEW.agree fun u _ ↦ hfr u (by omega) (by omega) (by omega) (by omega), hoff⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hfr _ (by omega) (by omega) (by omega) (by omega)
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hfr _ (by omega) (by omega) (by omega) (by omega)
  · exact hso x fun hw' ↦ (hso0.live_safe (hso0.live_of_lv (List.mem_append_left _ hr)) hin).2
      (scratchRet_of_scratch (hW x hw'))

/-- **`SeedsP` at a leaf** of a template `A` (the frame its region `0`) whose writes `lim` are the
frame's word `936` (as `BlkP.leaf`). -/
theorem SeedsP.leaf [ObPin] (hL : Layout c) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A P g st c.rel)
    (h : SeedsP c s t yp p n j es' bl own tb lines g st.data)
    (h0 : (A.regions g)[0]? = some (c.R - 8#64, 2456)) {S : SState}
    (hm : Match (A.envAt c.k g st.data) S st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) (hlim : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 2448)
    (hav1 : avoid A.toCut 0 8 944 lim = true) (hav2 : avoid A.toCut 0 952 2456 lim = true) :
    SeedsP c s t yp p n j es' bl own tb lines g st'.data := by
  obtain ⟨-, -, -, -, _, _, hH, -⟩ := id h
  have hsoL := hm.sameOutside_within hA.wf hw
  refine h.keep hL hm.df (hm.kept_ro hA.wf) hsoL (fun q hq ↦ frameLim_scratch hH.sofar
    (show (A.envAt c.k g st.data).regions[0]? = _ from h0) hlim hq) fun u hu h2 _ _ ↦ hsoL _ ?_
  rw [← frame_add c u]
  by_cases a2 : u < 936
  · exact not_inLim hA.wf h0 (by decide) hav1 (by omega) (by omega)
  · exact not_inLim hA.wf h0 (by decide) hav2 (by omega) (by omega)

/-- **`SeedsP` at a leaf that writes `held`'s ends** (the frame's words `160` and `36`, four bytes
each) and nothing else; the frame's word `936` stays. -/
theorem SeedsP.leafHeld [ObPin] (hL : Layout c) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A P g st c.rel)
    (h : SeedsP c s t yp p n j es' bl own tb lines g st.data)
    (h0 : (A.regions g)[0]? = some (c.R - 8#64, 2456)) {S : SState}
    (hm : Match (A.envAt c.k g st.data) S st'.data)
    (hw : writesWithin S [(0, 44, 48), (0, 168, 172)] = true)
    (hav1 : avoid A.toCut 0 8 44 [(0, 44, 48), (0, 168, 172)] = true)
    (hav2 : avoid A.toCut 0 48 168 [(0, 44, 48), (0, 168, 172)] = true)
    (hav3 : avoid A.toCut 0 176 2456 [(0, 44, 48), (0, 168, 172)] = true) :
    SeedsP c s t yp p n j es' bl own tb lines g st'.data ∧
      ∀ i < 8, st'.data.dmem.get? (c.R + 936#64 + BitVec.ofNat 64 i) =
        st.data.dmem.get? (c.R + 936#64 + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, _, _, hH, -⟩ := id h
  have hsoL := hm.sameOutside_within hA.wf hw
  have hfr : ∀ u, u < 2448 → (u < 36 ∨ 40 ≤ u) → (u < 160 ∨ 168 ≤ u) →
      st'.data.dmem.get? (c.R + BitVec.ofNat 64 u) = st.data.dmem.get? (c.R + BitVec.ofNat 64 u) :=
    fun u hu h3 h4 ↦ hsoL _ (by
      rw [← frame_add c u]
      by_cases a1 : u < 36
      · exact not_inLim hA.wf h0 (by decide) hav1 (by omega) (by omega)
      by_cases a2 : u < 160
      · exact not_inLim hA.wf h0 (by decide) hav2 (by omega) (by omega)
      · exact not_inLim hA.wf h0 (by decide) hav3 (by omega) (by omega))
  refine ⟨h.keep hL hm.df (hm.kept_ro hA.wf) hsoL (fun q hq ↦ frameLim_scratch hH.sofar
    (show (A.envAt c.k g st.data).regions[0]? = _ from h0) (by decide) hq)
    fun u hu _ h3 h4 ↦ hfr u hu h3 h4, fun i hi ↦ ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hfr _ (by omega) (by omega) (by omega)

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
