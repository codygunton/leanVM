module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaFacts
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaWalks

/-!
# `merge`'s deltas in `segments::run` (x86-64): the scan's invariant

The scan of the overlay's full buckets, the iterator (`ExecOnce.MemDrop.It`) in group `G` from bit `j0`
after `v` of them, in the ghosts `80` to `83`. An item is taken off the count only after its bucket,
so one is left at every cut.

- `DScan`: the items left, the group's mask, its buckets' end, the next group; the `v` buckets passed
  meet the fifth check. `DScan.start`, `DScan.nextGroup`, `DScan.pass` move it;
- `DBkt`: the bucket the mask gives, its window (ghost `46`) and address (`ovBucket`);
- `DeltaAt`: the facts at every cut of the scan: all but the deltas is as in the state `m1` where the
  scan starts (`SeedsP`, `DeltaF`), the deltas written so far (`DeltaWr` of `deltaD`), the cut's own.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState Mem Cell)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg Over memCell inRange)

open ProverAsm.Runtime.HashTable (RawTable)

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverX64V3Clmul.Execute.SegRun.Worker (fullBits iter_ctz ctz32_apply)

open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (It lit_add sub_sub_ofNat)

open ProverX64V3Clmul.Execute.WalkMem (MemHdrs)

@[expose] public section

/-- The overlay's table as the iterator's lemmas take it. -/
abbrev oview (T : ProverAsm.Model.Segments.RawTable Over) : RawTable Nat Cell := tview (·.cell) T

/-- The keys of the first `v` full buckets, the last one first. -/
def passed (T : ProverAsm.Model.Segments.RawTable Over) (v : Nat) : List Nat :=
  (((oview T).fullList.take v).map T.key).reverse

/-- **The scan in group `G` from bit `j0`**, `v` full buckets passed and one left: ghosts `80` to
`83`. -/
structure DScan (T : ProverAsm.Model.Segments.RawTable Over) (m : Mem GPow) (held : Nat × Nat)
    (ctrl : BitVec 64) (g : Nat → BitVec 64) (G j0 v : Nat) : Prop where
  j0le : j0 ≤ 16
  lt : v < (oview T).fullList.length
  it : It (oview T) G j0 v
  items : g 80 = BitVec.ofNat 64 ((oview T).fullList.length - v)
  mask : (g 81).toNat % 2 ^ 16 = fullBits (oview T) G >>> j0 <<< j0
  bend : g 82 = ctrl - BitVec.ofNat 64 (768 * G)
  next : g 83 = ctrl + BitVec.ofNat 64 (16 * (G + 1))
  done : ∀ i ∈ (oview T).fullList.take v, inRange held (T.key i) = false →
    (T.val i).init ≤ (memCell m (T.key i)).count

/-- **The bucket the mask gives**: bucket `i = 16 G + tzcnt(mask)`, the window (ghost `46`) at its 48
bytes, `48 tzcnt(mask)` below the group's buckets' end (ghost `84`, negated). -/
structure DBkt (ctrl : BitVec 64) (g : Nat → BitVec 64) (G i : Nat) : Prop where
  nz : (g 81).toNat % 2 ^ 16 ≠ 0
  idx : i = 16 * G + tz (g 81)
  off : g 84 = -BitVec.ofNat 64 (48 * tz (g 81))
  win : g 46 = ctrl - BitVec.ofNat 64 (48 * (i + 1))

/-- **The facts at the scan's cuts**, the scan started at the state `m1`, `K` the keys passed. -/
structure DeltaAt [ObPin] [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (tb : Option GPowHdr)
    (lines : Nat → BitVec 64 × Nat) (m1 : MachineData) (ctrl : BitVec 64)
    (T : ProverAsm.Model.Segments.RawTable Over) (mm : Mem GPow) (hd : MemHdrs) (held : Nat × Nat)
    (K : List Nat) (Q : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64)
    (m : MachineData) : Prop where
  start : SeedsP c s t yp p n j es' bl own tb lines g m1
  word : WordAt m1.dmem (c.R + 936#64) 8 (g 45 + 584#64).toNat
  facts : DeltaF c p n j yp bl own m1.dmem (g 45) ctrl T mm hd held
  df : m.df = false
  wr : DeltaWr m1.dmem m.dmem ctrl T (deltaD mm held K)
  cut : Q g m

end

public section

variable {T : ProverAsm.Model.Segments.RawTable Over} {m : Mem GPow} {held : Nat × Nat}
  {ctrl : BitVec 64} {g g' : Nat → BitVec 64} {G j0 v i : Nat}

/-- **The scan's start**: the first group's mask, every item left. -/
theorem DScan.start (h0 : 0 < (oview T).fullList.length)
    (e80 : g 80 = BitVec.ofNat 64 (oview T).fullList.length)
    (e81 : (g 81).toNat % 2 ^ 16 = fullBits (oview T) 0) (e82 : g 82 = ctrl)
    (e83 : g 83 = ctrl + BitVec.ofNat 64 16) : DScan T m held ctrl g 0 0 0 where
  j0le := Nat.zero_le _
  lt := h0
  it := It.start h0
  items := e80
  mask := by rw [Nat.shiftRight_zero, Nat.shiftLeft_zero]; exact e81
  bend := e82.trans (BitVec.sub_zero ctrl).symm
  next := e83
  done i hi := by
    rw [List.take_zero] at hi
    exact absurd hi List.not_mem_nil

/-- The scan's facts across an edge that keeps its ghosts. -/
theorem DScan.congr (S : DScan T m held ctrl g G j0 v) (e80 : g' 80 = g 80) (e81 : g' 81 = g 81)
    (e82 : g' 82 = g 82) (e83 : g' 83 = g 83) : DScan T m held ctrl g' G j0 v :=
  ⟨S.j0le, S.lt, S.it, e80.trans S.items, by rw [e81]; exact S.mask, e82.trans S.bend,
    e83.trans S.next, S.done⟩

theorem DBkt.congr (B : DBkt ctrl g G i) (e81 : g' 81 = g 81) (e84 : g' 84 = g 84)
    (e46 : g' 46 = g 46) : DBkt ctrl g' G i :=
  ⟨by rw [e81]; exact B.nz, by rw [e81]; exact B.idx, by rw [e81, e84]; exact B.off,
    e46.trans B.win⟩

/-- **The iterator's bucket**: the `v`-th full bucket, below the mask, full; past it the group's
mask is its bits from the next one on (`Bkt.facts`). -/
theorem DBkt.facts (S : DScan T m held ctrl g G j0 v) (B : DBkt ctrl g G i) :
    (oview T).fullList[v]? = some i ∧ i ≤ T.mask ∧ (T.ctrl i).toNat < 0x80 ∧ tz (g 81) + 1 ≤ 16 ∧
      (v + 1 < (oview T).fullList.length → It (oview T) G (tz (g 81) + 1) (v + 1)) ∧
      (BinOp.apply .and .W32 (g 81) (BinOp.apply .sub .W32 (g 81) (BitVec.ofNat 64 1))).toNat %
        2 ^ 16 = fullBits (oview T) G >>> (tz (g 81) + 1) <<< (tz (g 81) + 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := iter_ctz S.mask B.nz
  obtain ⟨c1, c2, c3⟩ := S.it.cur h1 h2 h3 h4
  rw [show 16 * G + ((g 81).setWidth 32).ctz.toNat = i from B.idx.symm] at c1 c2 c3
  refine ⟨c1, c2, c3, h2, fun hmore ↦ S.it.after h1 h2 h4 ?_ hmore, h5⟩
  show (oview T).fullList[v]? = some (16 * G + tz (g 81))
  rw [← B.idx]
  exact c1

/-- One more bucket passed: its key. -/
theorem passed_succ (h : (oview T).fullList[v]? = some i) :
    passed T (v + 1) = T.key i :: passed T v := by
  unfold passed
  rw [List.take_add_one, h, Option.toList_some, List.map_append, List.reverse_append]
  rfl

/-- **Past a bucket that meets the check**, an item still left. -/
theorem DScan.pass (S : DScan T m held ctrl g G j0 v) (B : DBkt ctrl g G i)
    (hc : inRange held (T.key i) = false → (T.val i).init ≤ (memCell m (T.key i)).count)
    (hmore : v + 1 < (oview T).fullList.length) (e80 : g' 80 = g 80 - BitVec.ofNat 64 1)
    (e81 : g' 81 = BinOp.apply .and .W32 (g 81) (BinOp.apply .sub .W32 (g 81) (BitVec.ofNat 64 1)))
    (e82 : g' 82 = g 82) (e83 : g' 83 = g 83) :
    DScan T m held ctrl g' G (tz (g 81) + 1) (v + 1) := by
  obtain ⟨h1, -, -, h4, h5, h6⟩ := B.facts S
  refine ⟨h4, hmore, h5 hmore, ?_, by rw [e81]; exact h6, e82.trans S.bend, e83.trans S.next,
    fun x hx ↦ ?_⟩
  · rw [e80, S.items, show (oview T).fullList.length - v =
      (oview T).fullList.length - (v + 1) + 1 by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]
  · rw [List.take_add_one, h1, Option.toList_some] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact S.done x hx
    · rw [List.mem_singleton.mp hx]
      exact hc

/-- **After the last bucket** every full bucket meets the check. -/
theorem DScan.all (S : DScan T m held ctrl g G j0 v) (B : DBkt ctrl g G i)
    (hc : inRange held (T.key i) = false → (T.val i).init ≤ (memCell m (T.key i)).count)
    (hlast : (oview T).fullList.length ≤ v + 1) :
    ∀ x ≤ T.mask, (T.ctrl x).toNat < 0x80 → inRange held (T.key x) = false →
      (T.val x).init ≤ (memCell m (T.key x)).count := fun x hx hf ↦ by
  have h : x ∈ (oview T).fullList.take (v + 1) := by
    rw [List.take_of_length_le hlast]
    have hf' : (oview T).Full x := hf
    exact Worker.mem_fullList hx hf'
  rw [List.take_add_one, (B.facts S).1, Option.toList_some] at h
  rcases List.mem_append.mp h with h | h
  · exact S.done x h
  · rw [List.mem_singleton.mp h]
    exact hc

/-- **The next group** (`Scan.nextGroup`), the buckets' end 768 bytes lower. -/
theorem DScan.nextGroup (S : DScan T m held ctrl g G j0 v) (hs : (oview T).Shape)
    (hz : fullBits (oview T) G >>> j0 <<< j0 = 0) (e80 : g' 80 = g 80)
    (e81 : (g' 81).toNat % 2 ^ 16 = fullBits (oview T) (G + 1))
    (e82 : g' 82 = BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709550848) (g 82))
    (e83 : g' 83 = BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 83)) :
    DScan T m held ctrl g' (G + 1) 0 v := by
  refine ⟨Nat.zero_le _, S.lt, (S.it.next hs hz).2, e80.trans S.items, ?_, ?_, ?_, S.done⟩
  · rw [e81, Nat.shiftRight_zero, Nat.shiftLeft_zero]
  · have h768 : BitVec.ofNat 64 18446744073709550848 + g 82 = g 82 - BitVec.ofNat 64 768 :=
      lit_add (k := 768) (by decide) (by norm_num) (g 82)
    show _ = ctrl - BitVec.ofNat 64 (768 * G + 768)
    rw [e82, ProverX64V3Clmul.Trace.add_apply, h768, S.bend, sub_sub_ofNat]
  · show _ = ctrl + BitVec.ofNat 64 (16 * (G + 1) + 16)
    rw [e83, ProverX64V3Clmul.Trace.add_apply, S.next, BitVec.add_comm, BitVec.add_assoc,
      ← BitVec.ofNat_add]

/-- `(-c - 2 c) << 4 = -(48 c)`, the bucket's offset from `c = tzcnt(mask)`. -/
theorem off48_apply (x : BitVec 64) :
    BinOp.apply .shl .W64 (BinOp.apply .add .W64 (UnOp.apply .neg .W64 (UnOp.apply .ctz .W32 x))
      (BinOp.apply .mul .W64 (UnOp.apply .neg .W64 (UnOp.apply .ctz .W32 x)) (BitVec.ofNat 64 2)))
      (BitVec.ofNat 64 4) = -BitVec.ofNat 64 (48 * tz x) := by
  have hs : ∀ y : BitVec 64, BinOp.apply .shl .W64 y (BitVec.ofNat 64 4) = y * 16#64 := fun y ↦ by
    show ext .W64 (low .W64 y <<< 4) = _
    rw [low_W64, ext_W64, BitVec.shiftLeft_eq_mul_twoPow]
    rfl
  have hn : ∀ y : BitVec 64, UnOp.apply .neg .W64 y = -y := fun y ↦ by
    simp only [UnOp.apply, low_W64, ext_W64]
  have hm : ∀ y z : BitVec 64, BinOp.apply .mul .W64 y z = y * z := fun y z ↦ by
    simp only [BinOp.apply, low_W64, ext_W64]
  rw [hs, hn, hm, ProverX64V3Clmul.Trace.add_apply, ctz32_apply, BitVec.ofNat_mul]
  show (-BitVec.ofNat 64 (tz x) + -BitVec.ofNat 64 (tz x) * 2#64) * 16#64 =
    -(48#64 * BitVec.ofNat 64 (tz x))
  generalize BitVec.ofNat 64 (tz x) = y
  show (-y + -y * (2 : BitVec 64)) * (16 : BitVec 64) = -((48 : BitVec 64) * y)
  ring

section

variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- **The bucket from the mask** (ghost `84` as the code computes it), its window 48 bytes below
`ovBucket`. -/
theorem DBkt.mk' (S : DScan T m held ctrl g G j0 v) (hnz : (g 81).toNat % 2 ^ 16 ≠ 0)
    (h84 : g 84 = -BitVec.ofNat 64 (48 * tz (g 81)))
    (h46 : g 46 = g 82 + g 84 - BitVec.ofNat 64 48) : DBkt ctrl g G (16 * G + tz (g 81)) := by
  refine ⟨hnz, rfl, h84, ?_⟩
  rw [h46, h84, S.bend, ← BitVec.sub_eq_add_neg, sub_sub_ofNat, sub_sub_ofNat]
  congr 2
  ring

/-- **The window's alias**: `ovBucket` is 48 past the window's base. -/
theorem DBkt.alias (S : DScan T m held ctrl g G j0 v) (B : DBkt ctrl g G i) {E : Env}
    (hE : E.vars = g) {r : Nat} (hb : E.base r = g 46) :
    ovBucket.eval E = E.base r + BitVec.ofInt 64 48 := by
  show BinOp.apply .add .W64 (E.vars 82) (E.vars 84) = _
  rw [hb, hE, ProverX64V3Clmul.Trace.add_apply, B.off, S.bend, B.win, B.idx,
    ← BitVec.sub_eq_add_neg, sub_sub_ofNat,
    show 48 * (16 * G + tz (g 81) + 1) = 768 * G + 48 * tz (g 81) + 48 by ring,
    BitVec.ofNat_add _ 48, ← BitVec.sub_sub]
  exact (BitVec.sub_add_cancel _ _).symm

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
