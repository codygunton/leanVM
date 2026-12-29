module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldCall
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.ProbeVal

/-!
# `merge`'s check of the next segment's first frame in `segments::run` (x86-64): the scan's facts

From `cArgsRet` (`2543`) to the map's free (`2683`) nothing is stored: memory is `d` throughout, the
facts about it are proved once (`HeldE`, from `MapP`: `MapP.env`), and a cut's predicate is `MapP`,
memory `d`, the tables' ghosts and the cut's own facts (`HX.At`). `HX.next`: a leaf into one of the
scan's templates.

- `ProbeF`: a table as hashbrown's probe reads it: its bytes, its full buckets' entries, the
    windows,
  the map `find` decides, and that every probe sequence has a group with an `EMPTY` byte. For the
  overlay (`OverF.probe`) and the arguments (`argsProbe`);
- `Pr`, `Cd`: the probe at a group, and the scan of the group's matching bytes (`GLog.CacheModel`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState Cell)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs segMachine segmentCount predArgs Over
  foldHash)

open ProverAsm.Model.Segments.RawTable (foldHash_lt)

open ProverAsm.Runtime.HashTable (RawTable h2)

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverX64V3Clmul.Execute.SegRun (slot outBytes CellAt)

open ProverX64V3Clmul.Execute.SegRun.Args (cellTableBlock SeedTableAt)

open ProverX64V3Clmul.Execute.SegRun.Worker (mem_fullList)

open ProverX64V3Clmul.Execute.SegWalk.GLog (BitInv HasEmpty stepPos bitInv_hit bitInv_next
  bitInv_none probe_hit probe_miss probe_step hasEmpty_of_rep)

open ProverX64V3Clmul.Execute.WalkMem.Spread (grpL byteV_grpL)

open ProverX64V3Clmul.Pool.Fixups (byteV ctz_spec)

@[expose] public section

/-- **A table as hashbrown's probe reads it** (control bytes at `ctrl`, `size` bytes a bucket),
output `j` at `o`, holding `mp`: see the module's docstring. -/
structure ProbeF [Kraken.Labels] (c : Ctx) (d : DataMem) (o ctrl : BitVec 64) (size : Nat)
    (T : RawTable Nat Cell) (mp : Nat → Option Cell) : Prop where
  lt : T.mask < 2 ^ 64
  bytes : ∀ i < T.mask + 16, d.get? (ctrl + BitVec.ofNat 64 i) = some (T.ctrl i)
  shape : T.Shape
  entry : ∀ i ≤ T.mask, T.Full i →
    WordAt d (ctrl - BitVec.ofNat 64 (size * (i + 1))) 4 (T.key i) ∧
      CellAt d (ctrl - BitVec.ofNat 64 (size * (i + 1)) + 8#64) (T.val i)
  ends : ∀ h, ∃ n < T.mask + 1, HasEmpty T (stepPos T.mask n (h &&& T.mask) 0)
  hit : ∀ k i, T.find foldHash k = some i → mp k = some (T.val i)
  miss : ∀ k, T.find foldHash k = none → mp k = none
  winG : T.mask ≠ 0 → ∀ pos ≤ T.mask, WinOk c d o (ctrl + BitVec.ofNat 64 pos) 16
  winB : T.mask ≠ 0 → ∀ i ≤ T.mask, WinOk c d o (ctrl - BitVec.ofNat 64 (size * (i + 1))) size

/-- **The probe for `k` at the group at `pos`**, stride `stride`, `F` groups allowed: `find` is the
probe from here, and the group `n` steps on holds an `EMPTY` byte. -/
structure Pr (T : RawTable Nat Cell) (k F n pos stride : Nat) : Prop where
  eq : T.find foldHash k = T.probe foldHash k F pos stride
  lt : n < F
  ends : HasEmpty T (stepPos T.mask n pos stride)
  le : pos ≤ T.mask

/-- The bucket of the lowest matching byte of the mask `R`. -/
def idxN (T : RawTable Nat Cell) (pos R : Nat) : Nat :=
  (pos + (BitVec.ofNat 32 R).ctz.toNat) &&& T.mask

/-- **A matching byte left** in the group at `pos`: the mask `R` from byte `j0` on. -/
structure Cd (T : RawTable Nat Cell) (k pos R j0 : Nat) : Prop where
  nz : R ≠ 0
  lt : R < 2 ^ 16
  bits : BitInv foldHash T k pos R j0

/-- The group at `pos` in two words. -/
def Ln2 (T : RawTable Nat Cell) (pos : Nat) (a b : BitVec 64) : Prop :=
  ∀ q < 16, (if q / 8 = 0 then a else b).toNat / 2 ^ (8 * (q % 8)) % 256 = (T.ctrl (pos + q)).toNat

/-- The scan's data: the merge's, memory `d`, output `j`'s address `o`, the overlay's table `OT`
(control bytes `oc`) and the arguments' `T` (`ac`), segment `j`'s output `G`. -/
structure HX [Kraken.Labels] where
  c : Ctx
  s : WalkState GPow
  t : WalkState GPow
  yp : WalkState GPow
  p : Prediction Arg
  n : Nat
  j : Nat
  es' : List ProverAsm.Model.Trace.Emit
  bl : List Region
  own : List Region
  tb : Option GPowHdr
  lines : Nat → BitVec 64 × Nat
  it : BitVec 64
  d : DataMem
  o : BitVec 64
  oc : BitVec 64
  OT : RawTable Nat Cell
  ac : BitVec 64
  T : RawTable Nat Cell
  G : SegOut

namespace HX

/-- The overlay's cell `k` and the arguments', none if missing. -/
def ovM [Kraken.Labels] (x : HX) (k : Nat) : Option Cell := (x.G.2.1.overlay k).map (·.cell)

def arM [Kraken.Labels] (x : HX) (k : Nat) : Option Cell := seedMap (predArgs x.p (bnd x.n
    x.c.threads x.j)) k

/-- The two cells the check compares. -/
def ov [Kraken.Labels] (x : HX) (k : Nat) : Cell := (x.ovM k).getD .unwritten

def ar [Kraken.Labels] (x : HX) (k : Nat) : Cell := (x.arM k).getD .unwritten

/-- The scan's first cell and its end. -/
def lo [Kraken.Labels] (x : HX) : Nat := x.G.2.1.next.1

def hi [Kraken.Labels] (x : HX) : Nat := x.G.2.1.next.2

def fin [Kraken.Labels] (x : HX) : Nat := max x.lo x.hi

/-- **The scan's facts about memory `d`.** -/
structure E [Kraken.Labels] (x : HX) : Prop where
  run : ∃ (s' : WalkState GPow) (gs : List SegOut),
    RunSegs (segMachine x.c.plan) x.p (Pass.bs x.n x.c.threads) 0 x.yp (some (s', gs)) ∧
      gs[x.j]? = some x.G ∧ lastOf x.j gs.length = false
  over : ProbeF x.c x.d x.o x.oc 48 x.OT x.ovM
  args : ProbeF x.c x.d x.o x.ac 40 x.T x.arM
  overW : WordAt x.d (x.o + 432#64) 8 x.OT.fullList.length
  overNe : x.OT.fullList.length ≠ 0 → x.OT.mask ≠ 0
  overE : x.OT.fullList.length = 0 → ∀ k, x.ovM k = none
  itemsLt : x.T.items < 2 ^ 64
  argNe : x.T.items ≠ 0 → x.T.mask ≠ 0
  argE : x.T.items = 0 → ∀ k, x.arM k = none
  loW : WordAt x.d (x.c.R + 160#64) 4 x.lo
  hiW : WordAt x.d (x.c.R + 36#64) 4 x.hi

/-- A cut's predicate in the scan, `Q` its own. -/
def P [ObPin] [Host] (x : HX) (Q : (Nat → BitVec 64) → MachineData → Prop) :
    (Nat → BitVec 64) → MachineData → Prop := fun g m ↦
  MapP x.c x.s x.t x.yp x.p x.n x.j x.es' x.bl x.own x.tb x.lines g m ∧ m.dmem = x.d ∧
    g 45 = x.o ∧ g 54 = x.oc ∧ g 55 = BitVec.ofNat 64 x.OT.mask ∧ g 67 = x.ac ∧
    g 68 = BitVec.ofNat 64 x.T.mask ∧ g 69 = BitVec.ofNat 64 x.T.items ∧ Q g m

/-- **At the scan's cut `B`.** -/
def At [ObPin] [Host] (x : HX) (B : Cut2) (Q : (Nat → BitVec 64) → MachineData → Prop)
    (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  BaseG x.c x.it g ∧ At2 x.c.k x.c.m0 Serial.frameSize (Out x.c) NoH B (x.P Q) g st x.c.rel

/-- From `B` with `Q` the machine reaches `R`. -/
def Co [ObPin] [Host] (x : HX) (B : Cut2) (Q : (Nat → BitVec 64) → MachineData → Prop)
    (R : MachineState → Prop) : Prop :=
  ∀ (g : Nat → BitVec 64) (st : MachineState), x.At B Q g st → Eventually (step1 Host.exe) R st

/-- **The scan at cell `k`** (ghost `90`, the end ghost `91`), the cells before equal. -/
def Lp [Kraken.Labels] (x : HX) (k : Nat) (g : Nat → BitVec 64) : Prop :=
  g 90 = BitVec.ofNat 64 k ∧ g 91 = BitVec.ofNat 64 x.fin ∧ x.lo ≤ k ∧ k ≤ x.fin ∧
    ∀ i, x.lo ≤ i → i < k → x.ov i = x.ar i

/-- The scan at cell `k`, before the end. -/
def In [Kraken.Labels] (x : HX) (k : Nat) (g : Nat → BitVec 64) : Prop := x.Lp k g ∧ k < x.fin

end HX

end

public section

/-! ## The model -/

section

variable {T : RawTable Nat Cell} {k F n pos stride R j0 : Nat}

/-- What `find` finds is a full bucket. -/
theorem find_full (hs : T.Shape) {i : Nat} (h : T.find foldHash k = some i) :
    i ≤ T.mask ∧ T.Full i := by
  obtain ⟨p, hp, j, hj, hhit, rfl⟩ := RawTable.probe_some T k _ _ _ _ Nat.and_le_right h
  simp only [RawTable.hit, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hhit
  have hlt : (T.ctrl (p + j)).toNat < 0x80 := by
    rw [hhit.1]
    exact RawTable.h2_lt (foldHash_lt k)
  refine ⟨Nat.and_le_right, ?_⟩
  unfold RawTable.Full
  rw [← hs.ctrl_full hp hj hlt]
  exact hlt

theorem Pr.start (h : ∀ h, ∃ n < T.mask + 1, HasEmpty T (stepPos T.mask n (h &&& T.mask) 0))
    (k : Nat) : ∃ n, Pr T k (T.mask + 1) n (foldHash k &&& T.mask) 0 := by
  obtain ⟨n, hn, he⟩ := h (foldHash k)
  exact ⟨n, rfl, hn, he, Nat.and_le_right⟩

/-- No matching byte left, an `EMPTY` byte: a miss. -/
theorem Pr.miss (h : Pr T k F n pos stride) (hb : BitInv foldHash T k pos 0 j0)
    (he : HasEmpty T pos) : T.find foldHash k = none := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by have := h.lt; omega⟩
  rw [h.eq]
  exact probe_miss (bitInv_none hb) he

/-- No matching byte left, no `EMPTY` byte: the next group. -/
theorem Pr.next (h : Pr T k F n pos stride) (hb : BitInv foldHash T k pos 0 j0)
    (he : ¬ HasEmpty T pos) :
    ∃ n' F', n = n' + 1 ∧ Pr T k F' n' ((pos + stride + 16) &&& T.mask) (stride + 16) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by have := h.lt; omega⟩
  cases n with
  | zero => exact absurd h.ends he
  | succ n =>
    exact ⟨n, F', rfl, h.eq.trans (probe_step (bitInv_none hb) he), by have := h.lt; omega, h.ends,
      Nat.and_le_right⟩

/-- **The lowest matching byte's bucket** is a full one. -/
theorem Cd.full (h : Cd T k pos R j0) (hs : T.Shape) (hp : pos ≤ T.mask) :
    idxN T pos R ≤ T.mask ∧ T.Full (idxN T pos R) := by
  obtain ⟨hbit, -, hb16⟩ := ctz_spec h.lt h.nz
  obtain ⟨-, -, hc⟩ := h.bits.lowest_ge hbit
  have hlt : (T.ctrl (pos + (BitVec.ofNat 32 R).ctz.toNat)).toNat < 0x80 := by
    rw [hc]
    exact RawTable.h2_lt (foldHash_lt k)
  refine ⟨Nat.and_le_right, ?_⟩
  unfold RawTable.Full idxN
  rw [← hs.ctrl_full hp hb16 hlt]
  exact hlt

/-- It holds the key: `find`'s bucket. -/
theorem Cd.hit (h : Cd T k pos R j0) (hP : Pr T k F n pos stride) (hk : T.key (idxN T pos R) = k) :
    T.find foldHash k = some (idxN T pos R) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by have := hP.lt; omega⟩
  obtain ⟨hbit, hlow, -⟩ := ctz_spec h.lt h.nz
  rw [hP.eq]
  exact probe_hit (bitInv_hit h.bits hbit hlow hk)

/-- It holds another key: the rest of the group. -/
theorem Cd.rest (h : Cd T k pos R j0) (hk : T.key (idxN T pos R) ≠ k) :
    ∃ j1, 16 - j1 < 16 - j0 ∧ BitInv foldHash T k pos (R &&& (R - 1)) j1 := by
  obtain ⟨hbit, hlow, hb16⟩ := ctz_spec h.lt h.nz
  obtain ⟨hge, -, -⟩ := h.bits.lowest_ge hbit
  exact ⟨_, by omega, bitInv_next h.bits hbit hlow hk⟩

end

/-! ## The tables -/

/-- The probe on a segment's table is the generic one on its view. -/
theorem tview_probe {W : Type} (f : W → Cell) (t : ProverAsm.Model.Segments.RawTable W) (k : Nat) :
    ∀ F pos stride, (tview f t).probe foldHash k F pos stride = t.probe k F pos stride
  | 0, _, _ => rfl
  | F + 1, pos, stride => by
    have hh : (tview f t).hit foldHash k pos = t.hit k pos := funext fun j ↦ by
      simp only [RawTable.hit, ProverAsm.Model.Segments.RawTable.hit, beq_eq_decide]
      rfl
    have ih := tview_probe f t k F ((pos + stride + 16) &&& t.mask) (stride + 16)
    rw [RawTable.probe, ProverAsm.Model.Segments.RawTable.probe, hh]
    cases (List.range 16).find? (t.hit k pos) with
    | some j => rfl
    | none => exact ite_congr rfl (fun _ ↦ rfl) fun _ ↦ ih

theorem tview_find {W : Type} (f : W → Cell) (t : ProverAsm.Model.Segments.RawTable W) (k : Nat) :
    (tview f t).find foldHash k = t.find k := tview_probe f t k _ _ _

variable [Host]

section

variable {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own xb : List Region} {tb : Option GPowHdr}
  {σ : RtState} {d : DataMem} {o : BitVec 64}

/-- **A window of an extra block** (`HeadB.winBlk`'s twin). -/
theorem HeadB.winXb [ObPin] (hL : Layout c) (hH : HeadB c s t yp p n j es' bl own xb σ tb d)
    (h176 : WordAt d (c.R + 176#64) 8 o.toNat) {b : BitVec 64} {N : Nat} (hK : (b, N) ∈ xb)
    {x sz : Nat} (hsz : 0 < sz) (hx : x + sz ≤ N) : WinOk c d o (b + BitVec.ofNat 64 x) sz := by
  obtain ⟨ob, L, rfl, hj, hob, -, -⟩ := hH.out_slot h176
  have hso := hH.sofar
  have hlv : (b, N) ∈ xb ++ (bl ++ own) := List.mem_append_left _ hK
  have hlive := hso.live_of_lv hlv
  have hw := win_of_live hL hso hlv hlive (hH.wrs_xb hK) hsz hx
  have nwB : NoWrap b N := (hso.apart.2.2 _ hlive).2.1
  have nwO : NoWrap ob (outBytes * L) :=
    hH.objs.1.1 _ (List.mem_append_left _ (List.mem_append_right _ hob))
  have hap : Apart ob (outBytes * L) b N :=
    (List.pairwise_append.mp hH.objs.1.2).2.2 _ (List.mem_append_right _ hob) _ hK
  have hOw : 584 * j + 584 ≤ outBytes * L := by
    show 584 * j + 584 ≤ 584 * L
    omega
  have hO : Apart (slot ob j) 584 b N := apart_win nwO (by decide) hOw hap
  exact ⟨hw.1, hw.2.1, fun r hr ↦ apart_win nwB hsz hx (apart_swap (hH.wrs_xb hK r hr)), hw.2.2.2,
    apart_win nwB hsz hx (apart_swap hO)⟩

/-- **The overlay's table** as the probe reads it. -/
theorem OverF.probe [ObPin] (hL : Layout c) (hH : HeadB c s t yp p n j es' bl own xb σ tb d)
    (h176 : WordAt d (c.R + 176#64) 8 o.toNat) {oc : BitVec 64}
    {OT : ProverAsm.Model.Segments.RawTable Over} (F : OverF c p n j yp own d o oc OT)
    {mo : Nat → Option Over} (hr : OT.Rep mo) :
    ProbeF c d o oc 48 (tview (·.cell) OT) fun k ↦ (mo k).map (·.cell) where
  lt := wordAt8_lt F.tab.maskW
  bytes := F.tab.bytes
  shape := F.tab.shape
  entry i hi hf := ⟨(F.entry i hi hf).1, (F.entry i hi hf).2.1⟩
  ends := F.ends
  hit k i h := by
    rw [tview_find] at h
    show Option.map _ (mo k) = _
    rw [(ProverAsm.Model.Segments.RawTable.find_some hr h).2]
    rfl
  miss k h := by
    rw [tview_find] at h
    show Option.map _ (mo k) = _
    cases hk : mo k with
    | none => rfl
    | some v =>
      obtain ⟨i, hi, -⟩ := ProverAsm.Model.Segments.RawTable.find_of_mem hr hk
      rw [hi] at h
      cases h
  winG h0 pos hp := by
    have h := hH.winTab hL h176 (a := 408) F.tab hH.strOff.2.2 h0
      (x := 48 * ((tview (·.cell) OT).mask + 1) + pos) (sz := 16) (by decide) (by omega)
    rwa [sub_add_off] at h
  winB h0 i hi := hH.winBucket hL h176 (a := 408) F.tab hH.strOff.2.2 h0 (by decide) hi

/-- **The arguments' table** as the probe reads it, its block an extra one. -/
theorem argsProbe [ObPin] (hL : Layout c) (hH : HeadB c s t yp p n j es' bl own xb σ tb d)
    (h176 : WordAt d (c.R + 176#64) 8 o.toNat) {a ac : BitVec 64} {T : RawTable Nat Cell}
    {mp : Nat → Option Cell} (F : SeedTableAt d a ac T mp)
    (hblk : T.mask ≠ 0 → cellTableBlock ac T.mask ∈ xb) : ProbeF c d o ac 40 T mp where
  lt := wordAt8_lt F.1.mask
  bytes := F.1.ctrlBytes
  shape := F.2.shape
  entry := F.1.elems
  ends := hasEmpty_of_rep F.2
  hit k i h := (F.2.find_some (foldHash_lt k) h).2.2.2
  miss k h := by
    cases hk : mp k with
    | none => rfl
    | some v =>
      obtain ⟨i, hi, -⟩ := F.2.find_of_mem hk (foldHash_lt k)
      rw [hi] at h
      cases h
  winG h0 pos hp := by
    have h := hH.winXb hL h176 (hblk h0) (x := 40 * (T.mask + 1) + pos) (sz := 16) (by decide)
      (by omega)
    rwa [sub_add_off] at h
  winB h0 i hi := by
    have h1 : 40 * (i + 1) ≤ 40 * (T.mask + 1) := Nat.mul_le_mul_left _ (by omega)
    rw [SegWalk.sub_eq_base_add ac h1]
    exact hH.winXb hL h176 (hblk h0) (by decide) (by omega)

omit [Host] in
/-- A table without items holds nothing. -/
theorem none_of_items {T : RawTable Nat Cell} {mp : Nat → Option Cell} (h : T.Rep foldHash mp)
    (h0 : T.items = 0) (k : Nat) : mp k = none := by
  cases hk : mp k with
  | none => rfl
  | some v =>
    obtain ⟨i, hi, -⟩ := h.find_of_mem hk (foldHash_lt k)
    obtain ⟨h1, h2, -⟩ := h.find_some (foldHash_lt k) hi
    have hm : i ∈ T.fullList := mem_fullList h1 h2
    have hc : T.fullList.length = 0 := h.items.symm.trans h0
    exact absurd hc (Nat.ne_of_gt (List.length_pos_of_mem hm))

end

/-! ## `MapP` -/

/-- `MapP` where memory, the direction flag and its ghosts are the same. -/
theorem MapP.move [ObPin] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {tb : Option GPowHdr}
    {lines : Nat → BitVec 64 × Nat} {g g' : Nat → BitVec 64} {m m' : MachineData}
    (h : MapP c s t yp p n j es' bl own tb lines g m) (hd : m'.dmem = m.dmem) (hdf : m'.df = m.df)
    (h45 : g' 45 = g 45) (h50 : g' 50 = g 50) (h67 : g' 67 = g 67) (h68 : g' 68 = g 68)
    (h69 : g' 69 = g 69) : MapP c s t yp p n j es' bl own tb lines g' m' := by
  unfold MapP at h ⊢
  rw [hd, hdf, h45, h50, h67, h68, h69]
  exact h

/-- **The scan's facts** from `MapP` (output `j` not the last): its data `x`, its own ghosts. -/
theorem MapP.env [ObPin] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {tb : Option GPowHdr}
    {lines : Nat → BitVec 64 × Nat} {g : Nat → BitVec 64} {m : MachineData} (hL : Layout c)
    (h : MapP c s t yp p n j es' bl own tb lines g m) (hne : j + 1 ≠ segmentCount n c.threads)
    (it : BitVec 64) :
    ∃ (oc : BitVec 64) (OT T : RawTable Nat Cell) (G : SegOut),
      HX.E ⟨c, s, t, yp, p, n, j, es', bl, own, tb, lines, it, m.dmem, g 45, oc, OT, g 67, T, G⟩ ∧
      g 68 = BitVec.ofNat 64 T.mask ∧ g 69 = BitVec.ofNat 64 T.items ∧
      WordAt m.dmem (g 45 + 408#64) 8 oc.toNat ∧ WordAt m.dmem (g 45 + 416#64) 8 OT.mask := by
  obtain ⟨-, -, -, -, h176, -, hW, σ, ab, mb, ctrl, T, hH, -, -, -, hseed, hmb, g67, g68, g69⟩ := h
  subst g67
  obtain ⟨s', gs, _, G, _, _, hrs, -, hgj, -⟩ := id hH.model
  obtain ⟨oc, OT, F⟩ := hH.overF h176
  have hrep := F.rep s' gs G hrs hgj
  have hl : lastOf j gs.length = false := by
    unfold lastOf
    rw [runSegs_len hrs]
    exact Bool.eq_false_iff.mpr fun h ↦ hne (Nat.beq_eq.mp h)
  have hw := hW.2 s' gs G hrs hgj
  rw [hl] at hw
  have hblk : T.mask ≠ 0 → cellTableBlock (g 67) T.mask ∈ ab ++ mb := fun h0 ↦ by
    rcases hmb with ⟨h1, -⟩ | ⟨-, rfl⟩
    · exact absurd h1 h0
    · exact List.mem_append_right _ (List.mem_singleton_self _)
  have hiw := F.tab.itemsW
  have hmw := F.tab.maskW
  rw [BitVec.add_assoc] at hiw hmw
  have hO := F.probe hL hH h176 hrep
  refine ⟨oc, tview (·.cell) OT, T, G, ⟨⟨s', gs, hrs, hgj, hl⟩, hO, argsProbe hL hH h176 hseed
      hblk, hiw,
    fun h h0 ↦ h (by rw [F.tab.empty h0]; rfl), fun h0 k ↦ ?_, wordAt8_lt hseed.1.items,
    fun h h0 ↦ h (hseed.2.empty h0).1, none_of_items hseed.2, hw.1, hw.2⟩, g68, g69, F.tab.ctrlW,
    hmw⟩
  show Option.map _ (G.2.1.overlay k) = none
  cases hk : G.2.1.overlay k with
  | none => rfl
  | some v =>
    obtain ⟨i, hi, -⟩ := ProverAsm.Model.Segments.RawTable.find_of_mem hrep hk
    rw [← tview_find (·.cell)] at hi
    obtain ⟨h1, h2⟩ := find_full F.tab.shape hi
    exact absurd h0 (Nat.ne_of_gt (List.length_pos_of_mem (mem_fullList h1 h2)))

/-! ## A leaf -/

namespace HX

variable {x : HX}

/-- **A leaf without writes into one of the scan's templates** `B`, its windows `rest` read-only at
`d`: the facts at every cut stay, its own (`Q'`) given. -/
theorem next [ObPin] (hL : Layout x.c) {A B : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : x.At A Q g st) {S : SState}
    (hm : Match (A.envAt x.c.k g st.data) S st'.data) (hmem : S.mem = [])
    {rest : List (Nat × Nat)} {ro : List Nat} {al : List (Sym × Nat × Int)}
    (hrs : B.rs = Serial.baseRs ++ outR :: rest) (hro : B.ro = Serial.baseRo ++ ro)
    (hal : B.aliases = outAl :: al) (hbd : B.bounds = Serial.spillAligned ++ [])
    (hin : ∀ i < rest.length, 14 + i ∈ ro) (hborn : ∀ i < rest.length, 14 + i ∈ B.born)
    (hpc : st'.pc = Host.addrOf (x.c.k + B.i)) {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, 45 ≤ q.1)
    (hok : edgeOk2 σ A B 14 S Serial.writable = true)
    (hcov : (A.dirty ++ Serial.writable).all (covered σ [] A B) = true)
    (hk : gOf σ (A.envAt x.c.k g st.data) 45 = g 45 ∧ gOf σ (A.envAt x.c.k g st.data) 50 = g 50 ∧
      gOf σ (A.envAt x.c.k g st.data) 54 = g 54 ∧ gOf σ (A.envAt x.c.k g st.data) 55 = g 55 ∧
      gOf σ (A.envAt x.c.k g st.data) 67 = g 67 ∧ gOf σ (A.envAt x.c.k g st.data) 68 = g 68 ∧
      gOf σ (A.envAt x.c.k g st.data) 69 = g 69)
    (hW : ∀ q ∈ rest, WinOk x.c x.d x.o (gOf σ (A.envAt x.c.k g st.data) q.1) q.2)
    (hals : ∀ q ∈ al, q.1.eval (B.envAt x.c.k (gOf σ (A.envAt x.c.k g st.data)) st'.data) =
      (B.envAt x.c.k (gOf σ (A.envAt x.c.k g st.data)) st'.data).base q.2.1 +
        BitVec.ofInt 64 q.2.2)
    (hQ : Q' (gOf σ (A.envAt x.c.k g st.data)) st'.data) :
    x.At B Q' (gOf σ (A.envAt x.c.k g st.data)) st' := by
  obtain ⟨hg, hA⟩ := hA
  have hdm : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf hmem
  obtain ⟨hM, hd, e45, e54, e55, e67, e68, e69, -⟩ := hA.p
  obtain ⟨k45, k50, k54, k55, k67, k68, k69⟩ := hk
  refine ⟨hg.of_gOf hσ fun _ ↦ rfl, win_next hL hg hA hm hrs hro hal hbd hin hborn hpc hσ hok hcov
    ?_ ?_ hals (fun q hq ↦ absurd hq List.not_mem_nil)
    ⟨MapP.move hM hdm hm.df k45 k50 k67 k68 k69, hdm.trans hd, k45.trans e45, k54.trans e54,
      k55.trans e55, k67.trans e67, k68.trans e68, k69.trans e69, hQ⟩⟩
  · rw [hdm, k45]
    exact hM.2.2.2.2.1
  · rw [hdm, hd, k45, e45]
    exact hW

/-- The group's bytes at a template with its window as region `14`. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Merge.ProbeF.group {c : Ctx} {d : DataMem}
    {o ctrl : BitVec 64} {size : Nat} {T : RawTable Nat Cell} {mp : Nat → Option Cell}
    (F : ProbeF c d o ctrl size T mp) {E : Env} (hd : E.mem0 = d) {pos : Nat}
    (hb : E.base 14 = ctrl + BitVec.ofNat 64 pos) (hp : pos ≤ T.mask) :
    ∀ q < 16, byteV E (grpL 14) q = (T.ctrl (pos + q)).toNat := fun q hq ↦ by
  rw [byteV_grpL 14 hq, hd, hb, BitVec.add_assoc, ← BitVec.ofNat_add, F.bytes _ (by omega)]
  rfl

theorem Lp.congr {k : Nat} {g g' : Nat → BitVec 64} (h : x.Lp k g) (h90 : g' 90 = g 90)
    (h91 : g' 91 = g 91) : x.Lp k g' := ⟨h90.trans h.1, h91.trans h.2.1, h.2.2⟩

theorem In.congr {k : Nat} {g g' : Nat → BitVec 64} (h : x.In k g) (h90 : g' 90 = g 90)
    (h91 : g' 91 = g 91) : x.In k g' := ⟨h.1.congr h90 h91, h.2⟩

theorem E.fin_lt (h : x.E) : x.fin < 2 ^ 32 :=
  Nat.max_lt.mpr ⟨wordAt4_lt h.loW, wordAt4_lt h.hiW⟩

end HX

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
