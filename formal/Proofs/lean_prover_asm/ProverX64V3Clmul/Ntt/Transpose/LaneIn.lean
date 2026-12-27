module

public import ProverX64V3Clmul.Ntt.Transpose.MsgLoop
public import ProverX64V3Clmul.Ntt.Transpose.LeafRun
import all ProverX64V3Clmul.Ntt.Transpose.Walks
import ProverAsm.Heavy

/-!
# `transpose_lane_major`'s task closure: the lane loop with its accesses confined

The lane loop fills a tile in the buffer, the lines of the worker's scratch. It makes no call. `lane_loopIn` runs it
from its head (`c192`) to the copy out (`c306`) with each access confined:

- `LaneWr x b`: the writes are in the tile's `8 · chunk` bytes at the buffer `b`, and nowhere else, not even on the
  stack;
- `LaneRd x b`: the reads are in the buffer, the closure's frame, the worker's `SCRATCH` cell, the message, the
  closure's words and captures, and the GOT slots of `memcpy` and `memset`.

The steps are those of `lane_loop`: `c192_leaves`, `c210_leaves` and `c240_leaves` give both. The buffer stays the same
through the loop (`Buf.same`): the cell's word that holds it is no byte of `LaneWr`.

**The premises** are `Ok x`, which has no clause on `SCRATCH`'s `tls_index`, and the loop's own cut. `x` is any call
whose thread's scratch is `x.cell`, so the worker is any.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-! ## The bytes -/

/-- **What the lane loop writes**: the tile in the buffer at `b`. -/
def LaneWr (x : Ctx) (b q : BitVec 64) : Prop := InRange b (8 * x.c.chunk) q

/-- **What the closure's own code reads in the lane loop**: the frame, the worker's `SCRATCH` cell, the message, the
closure's words and captures, the GOT slots of `memcpy` and `memset`, and the buffer at `b`. -/
def LaneRd [Kraken.Labels] (x : Ctx) (b q : BitVec 64) : Prop :=
  InRange x.fb 184 q ∨ InRange x.cell scratchCellBytes q ∨ (∃ r ∈ roRegions x, InRange r.1 r.2 q) ∨
    InRange (gotAddr "memcpy") 8 q ∨ InRange (gotAddr "memset") 8 q ∨ LaneWr x b q

/-- **The buffer is at `b`**: the scratch is borrowed at lines with room for the tile, and `b` is their address. -/
def Buf [Kraken.Labels] (x : Ctx) (b : BitVec 64) (d : MachineData) : Prop :=
  ∃ l len, RtIn x d l len (2 ^ 64 - 1) ∧ x.c.chunk ≤ 8 * len ∧ b = l.1

end

public section

section
variable [Kraken.Labels] {x : Ctx} {g : Nat → BitVec 64} {d d' : MachineData}

theorem PL.buf (h : PL x g d) : Buf x (g 54) d := by
  obtain ⟨-, -, -, -, -, -, -, -, -, l, len, h1, h2, h3, -⟩ := h
  exact ⟨l, len, h1, h2, h3⟩

theorem P306.buf (h : P306 x g d) : Buf x (g 54) d := by
  obtain ⟨-, l, len, h1, h2, h3, -⟩ := h
  exact ⟨l, len, h1, h2, h3⟩

/-- **A run that writes the buffer only keeps it in place**: the cell's third word holds its address. -/
theorem Buf.same (hx : Ok x) {b b' : BitVec 64} (h : Buf x b d) (h' : Buf x b' d')
    (hs : SameOutside d.dmem d'.dmem (LaneWr x b)) : b' = b := by
  obtain ⟨l, len, ⟨_, -, hF, -, hR⟩, hle, hb⟩ := h
  obtain ⟨l', _, ⟨_, -, hF', -, -⟩, -, hb'⟩ := h'
  have hcell := (hR.1 0 hx.tlsT).2.2
  rw [lines0_zero] at hcell
  have hlen : len ≤ l.2 := hF.2.2.2.1.2
  have e : wordOf d'.dmem (x.cell + 16#64) 8 = wordOf d.dmem (x.cell + 16#64) 8 := by
    unfold wordOf
    congr 1
    refine List.map_congr_left fun i hi ↦ ?_
    rw [List.mem_range] at hi
    have hc : InRange x.cell scratchCellBytes (x.cell + 16#64 + BitVec.ofNat 64 i) :=
      inRange_off (o := 16) (by decide) (by unfold scratchCellBytes; omega)
    have hq : d'.dmem.get? (x.cell + 16#64 + BitVec.ofNat 64 i) =
        d.dmem.get? (x.cell + 16#64 + BitVec.ofNat 64 i) := hs _ fun hw ↦ by
      have hw' : InRange l.1 (8 * x.c.chunk) (x.cell + 16#64 + BitVec.ofNat 64 i) := by
        rw [← hb]
        exact hw
      exact (hcell _ hc).2 (InRange.mono hw' (by unfold lineBlock lineBytes; dsimp only; omega))
    exact congrArg (fun o : Option UInt8 ↦ (o.getD 0).toNat * 256 ^ i) hq
  rw [hb', hb]
  exact BitVec.eq_of_toNat_eq (hF'.2.2.1.2.symm.trans (e.trans hF.2.2.1.2))

/-- **`.L…_13`'s regions are read by the loop**, at a cut whose first fourteen they are. -/
theorem regV_read (hHG : HG x g) (hVG : VG x g) {c : Cut2} (hc : c.rs.take 14 = rsV) (e17 : g 17 = x.fb)
    (e5 : g 5 = x.a) (e18 : g 18 = gotAddr "memcpy") (e19 : g 19 = gotAddr "memset") (b : BitVec 64) {r : Nat}
    (hr : r < 14) {a : BitVec 64} {n : Nat} (ha : (c.regions g)[r]? = some (a, n)) :
    ∀ i < n, LaneRd x b (a + BitVec.ofNat 64 i) := by
  have ro : ∀ {q : BitVec 64 × Nat}, q ∈ roRegions x → ∀ i < q.2, LaneRd x b (q.1 + BitVec.ofNat 64 i) :=
    fun hq i hi ↦ .inr (.inr (.inl ⟨_, hq, inRange_self hi⟩))
  obtain ⟨h20, h21, h22, h23, h29, -⟩ := hHG
  obtain ⟨e24, e25, e26, e27, e28, -⟩ := hVG
  rw [Cut.regions_get, ← List.getElem?_take_of_lt hr, hc] at ha
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r
  all_goals simp only [rsV, rsH, rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ha
  · obtain ⟨rfl, rfl⟩ := ha; rw [e17]; exact fun i hi ↦ .inl (inRange_self hi)
  · obtain ⟨rfl, rfl⟩ := ha; rw [e5]
    exact ro (q := (x.a, 8)) (by simp [roRegions, bodyRegions, TCapture.reads])
  · obtain ⟨rfl, rfl⟩ := ha; rw [e18]; exact fun i hi ↦ .inr (.inr (.inr (.inl (inRange_self hi))))
  · obtain ⟨rfl, rfl⟩ := ha; rw [e19]; exact fun i hi ↦ .inr (.inr (.inr (.inr (.inl (inRange_self hi)))))
  · obtain ⟨rfl, rfl⟩ := ha; rw [h20]; exact ro cl_mem
  · obtain ⟨rfl, rfl⟩ := ha; rw [h21]; exact ro fp_mem
  · obtain ⟨rfl, rfl⟩ := ha; rw [h22]; exact ro view_mem
  · obtain ⟨rfl, rfl⟩ := ha; rw [h23]; exact ro cap_mem
  · obtain ⟨rfl, rfl⟩ := ha; rw [h29]; exact fun i hi ↦ .inr (.inl (inRange_self hi))
  · obtain ⟨rfl, rfl⟩ := ha; rw [e24]; exact ro tr_mem
  · obtain ⟨rfl, rfl⟩ := ha; rw [e25]; exact ro rw_mem
  · obtain ⟨rfl, rfl⟩ := ha; rw [e26]; exact ro pad_mem
  · obtain ⟨rfl, rfl⟩ := ha; rw [e27]; exact ro rows_mem
  · obtain ⟨rfl, rfl⟩ := ha; rw [e28]; exact ro st_mem
  · omega

end

section
variable [Host] {k : Nat} {x : Ctx}

/-! ## The cuts' regions -/

/-- **A cut of the lane loop is confined**: `.L…_13`'s regions are read, and each further region is the buffer's, or
read-only and read. -/
theorem lane_cut_in {c : Cut2} (hc : c.rs.take 14 = rsV) (hl : c.labels = labs)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hh x) c P g st (rtRel x.Rel)) (hTS : TS x g st.data) {ro : List Nat}
    (hro : ∀ r < 14, r ∈ ro)
    (hnew : ∀ r, 14 ≤ r → ∀ (a : BitVec 64) (n : Nat), (c.regions g)[r]? = some (a, n) → ∀ i < n,
      LaneRd x (g 54) (a + BitVec.ofNat 64 i) ∧ (r ∉ ro → LaneWr x (g 54) (a + BitVec.ofNat 64 i))) :
    Cut.In (LaneRd x (g 54)) (LaneWr x (g 54)) { c.toCut with ro := ro } g := by
  have hreg : ∀ r < 14, (c.envAt k g st.data).regions[r]? = (rsV[r]?).map fun p ↦ (g p.1, p.2) := fun r hr ↦ by
    show (c.regions g)[r]? = _
    rw [Cut.regions_get, ← List.getElem?_take_of_lt hr, hc]
  have hlab : c.S.labels = labs := hl
  have e18 : g 18 = gotAddr "memcpy" :=
    (Env.base_eq (hreg 2 (by decide))).symm.trans
      (hA.m.labels _ 2 ((congrArg (List.lookup ("memcpy" ++ "@GOTPCREL")) hlab).trans rfl))
  have e19 : g 19 = gotAddr "memset" :=
    (Env.base_eq (hreg 3 (by decide))).symm.trans
      (hA.m.labels _ 3 ((congrArg (List.lookup ("memset" ++ "@GOTPCREL")) hlab).trans rfl))
  intro r a n ha i hi
  have ha' : (c.regions g)[r]? = some (a, n) := ha
  rcases Nat.lt_or_ge r 14 with hr | hr
  · exact ⟨regV_read hTS.1 hTS.2.1 hc (g17_eq hA) (hA.fixed.regs .rdi) e18 e19 (g 54) hr ha' i hi,
      fun h ↦ absurd (hro r hr) h⟩
  · exact hnew r hr a n ha' i hi

/-- A word of the tile in the buffer. -/
theorem lane_word {b : BitVec 64} {w i : Nat} (hw : w < x.c.chunk) (hi : i < 8) (ro : Prop) :
    LaneRd x b (b + BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 i) ∧
      (ro → LaneWr x b (b + BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 i)) :=
  have h : LaneWr x b (b + BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 i) := word_inTile hw hi
  ⟨.inr (.inr (.inr (.inr (.inr h)))), fun _ ↦ h⟩

omit [Host] in
/-- The walks of the lane loop with every region but the row's word read-only have the same leaves: they store to no
other. -/
theorem w192Ro : runRo code (jumpTable code) cuts c192.i c192.S (List.range 14) =
    run code (jumpTable code) cuts c192.i c192.S := by
  rw [w192]; decide +kernel
omit [Host] in
theorem w210Ro : runRo code (jumpTable code) cuts c210.i c210.S (List.range 15) =
    run code (jumpTable code) cuts c210.i c210.S := by
  rw [w210]; decide +kernel
omit [Host] in
theorem w240Ro : runRo code (jumpTable code) cuts c240.i c240.S (List.range 14 ++ [15]) =
    run code (jumpTable code) cuts c240.i c240.S := by
  rw [w240]; decide +kernel

/-- The lane is in the tile. -/
theorem PL.lane_lt (hx : Ok x) {g : Nat → BitVec 64} {d : MachineData} (h : PL x g d) :
    (g 47).toNat < x.c.chunk :=
  Nat.lt_of_lt_of_le h.2.2.2.1 (lane_bounds hx h.1).1

theorem c192_in (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hh x) c192 (PL x) g st (rtRel x.Rel)) :
    Cut.In (LaneRd x (g 54)) (LaneWr x (g 54)) { c192.toCut with ro := List.range 14 } g := by
  refine lane_cut_in (c := c192) rfl rfl hA hA.p.1 (fun r hr ↦ List.mem_range.mpr hr) fun r hr a n ha i hi ↦ ?_
  have h1 : r < 15 := regions_lt ha
  obtain rfl : r = 14 := by omega
  have hb : (c192.regions g)[14]? = some (g 55, 8) := rfl
  rw [hb, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rw [hA.p.2.2.2.2.1]
  exact lane_word (hA.p.lane_lt hx) hi _

theorem c210_in (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hh x) c210 (P210 x) g st (rtRel x.Rel)) :
    Cut.In (LaneRd x (g 54)) (LaneWr x (g 54)) { c210.toCut with ro := List.range 15 } g := by
  obtain ⟨hPL, -, r0, -, hr0, e56, -⟩ := hA.p
  refine lane_cut_in (c := c210) rfl rfl hA hPL.1 (fun r hr ↦ List.mem_range.mpr (by omega)) fun r hr a n ha i hi ↦ ?_
  have h1 : r < 16 := regions_lt ha
  have hb14 : (c210.regions g)[14]? = some (g 55, 8) := rfl
  have hb15 : (c210.regions g)[15]? = some (g 56, 8) := rfl
  rcases (show r = 14 ∨ r = 15 by omega) with rfl | rfl
  · rw [hb14, Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    rw [hPL.2.2.2.2.1]
    exact lane_word (hPL.lane_lt hx) hi _
  · rw [hb15, Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    rw [e56]
    exact lane_word (row_lt hx.geom hr0 hPL.2.2.2.1) hi _

theorem c240_in (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hh x) c240 (P240 x) g st (rtRel x.Rel)) :
    Cut.In (LaneRd x (g 54)) (LaneWr x (g 54)) { c240.toCut with ro := List.range 14 ++ [15] } g := by
  obtain ⟨hPL, hpad, r0, hr0, e56, e58, -⟩ := hA.p
  refine lane_cut_in (c := c240) rfl rfl hA hPL.1 (fun r hr ↦ List.mem_append_left _ (List.mem_range.mpr hr))
    fun r hr a n ha i hi ↦ ?_
  have h1 : r < 16 := regions_lt ha
  have hb14 : (c240.regions g)[14]? = some (g 56, 8) := rfl
  have hb15 : (c240.regions g)[15]? = some (g 58, 8) := rfl
  rcases (show r = 14 ∨ r = 15 by omega) with rfl | rfl
  · rw [hb14, Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    rw [e56]
    exact lane_word (row_lt hx.geom hr0 hPL.2.2.2.1) hi _
  · rw [hb15, Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    obtain ⟨-, -, -, -, -, ht, hmlen⟩ := lane_bounds hx hPL.1
    have hm : msgIdx x (g 30).toNat (g 47).toNat r0 < x.c.msgLen := by
      have := msgIdx_lt (t := (g 30).toNat) (r := r0) hpad hPL.2.2.2.1 ht hmlen
      omega
    rw [e58]
    exact ⟨.inr (.inr (.inl ⟨_, msg_mem, word_inTile hm hi⟩)), fun h ↦ absurd (by decide) h⟩

/-! ## The runs -/

/-- `c192_step`, confined. -/
theorem c192_stepIn (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hh x) c192 (PL x) g st (rtRel x.Rel)) :
    Eventually (step1Acc (LaneRd x (g 54)) (LaneWr x (g 54)) Host.exe)
      (fun st' ↦ LaneOut k x ((g 47).toNat + 1) st' ∨
        (∃ g', At2 k x.m0 176 x.Out (Hh x) c210 (P210 x) g' st' (rtRel x.Rel) ∧ g' 47 = g 47) ∨
        (∃ g', At2 k x.m0 176 x.Out (Hh x) c240 (P240 x) g' st' (rtRel x.Rel) ∧ g' 47 = g 47)) st :=
  (c192_leaves hx hA).stepsIn hp hA w192Ro (by decide) (c192_in hx hA)

/-- `c210_step`, confined. -/
theorem c210_stepIn (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hh x) c210 (P210 x) g st (rtRel x.Rel)) :
    Eventually (step1Acc (LaneRd x (g 54)) (LaneWr x (g 54)) Host.exe)
      (fun st' ↦ LaneOut k x ((g 47).toNat + 1) st' ∨
        ∃ g', At2 k x.m0 176 x.Out (Hh x) c210 (P210 x) g' st' (rtRel x.Rel) ∧ g' 47 = g 47 ∧
          (g' 57).toNat < (g 57).toNat) st :=
  (c210_leaves hx hA).stepsIn hp hA w210Ro (by decide) (c210_in hx hA)

/-- `c240_step`, confined. -/
theorem c240_stepIn (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hh x) c240 (P240 x) g st (rtRel x.Rel)) :
    Eventually (step1Acc (LaneRd x (g 54)) (LaneWr x (g 54)) Host.exe)
      (fun st' ↦ LaneOut k x ((g 47).toNat + 1) st' ∨
        ∃ g', At2 k x.m0 176 x.Out (Hh x) c240 (P240 x) g' st' (rtRel x.Rel) ∧ g' 47 = g 47 ∧
          (g' 57).toNat < (g 57).toNat) st :=
  (c240_leaves hx hA).stepsIn hp hA w240Ro (by decide) (c240_in hx hA)

/-- **A padding lane's rows**, confined, by the words left. -/
theorem pad_loopIn (hp : Placed code k) (hx : Ok x) :
    ∀ n {g : Nat → BitVec 64} {st : MachineState}, (g 57).toNat < n →
      At2 k x.m0 176 x.Out (Hh x) c210 (P210 x) g st (rtRel x.Rel) →
      Eventually (step1Acc (LaneRd x (g 54)) (LaneWr x (g 54)) Host.exe) (LaneOut k x ((g 47).toNat + 1)) st
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, g, _, hn, hA => (c210_stepIn hp hx hA).accSame.bindR fun _ ⟨h, hs⟩ ↦ h.elim (.done _)
      fun ⟨g', hA', e47, hlt⟩ ↦ by
        have e54 : g' 54 = g 54 := hA.p.1.buf.same hx hA'.p.1.buf hs
        have h := pad_loopIn hp hx n (by omega) hA'
        rwa [e54, e47] at h

/-- **A message lane's rows**, confined, by the words left. -/
theorem msg_loopIn (hp : Placed code k) (hx : Ok x) :
    ∀ n {g : Nat → BitVec 64} {st : MachineState}, (g 57).toNat < n →
      At2 k x.m0 176 x.Out (Hh x) c240 (P240 x) g st (rtRel x.Rel) →
      Eventually (step1Acc (LaneRd x (g 54)) (LaneWr x (g 54)) Host.exe) (LaneOut k x ((g 47).toNat + 1)) st
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, g, _, hn, hA => (c240_stepIn hp hx hA).accSame.bindR fun _ ⟨h, hs⟩ ↦ h.elim (.done _)
      fun ⟨g', hA', e47, hlt⟩ ↦ by
        have e54 : g' 54 = g 54 := hA.p.1.buf.same hx hA'.p.1.buf hs
        have h := msg_loopIn hp hx n (by omega) hA'
        rwa [e54, e47] at h

/-- **A lane**, confined: from the lane loop's head to the next lane or the copy out. -/
theorem lane_stepIn (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hh x) c192 (PL x) g st (rtRel x.Rel)) :
    Eventually (step1Acc (LaneRd x (g 54)) (LaneWr x (g 54)) Host.exe) (LaneOut k x ((g 47).toNat + 1)) st :=
  (c192_stepIn hp hx hA).accSame.bindR fun _ ⟨h, hs⟩ ↦ by
    rcases h with h | ⟨g', hA', e47⟩ | ⟨g', hA', e47⟩
    · exact .done _ h
    · have e54 : g' 54 = g 54 := hA.p.buf.same hx hA'.p.1.buf hs
      have h := pad_loopIn hp hx _ (Nat.lt_succ_self _) hA'
      rwa [e54, e47] at h
    · have e54 : g' 54 = g 54 := hA.p.buf.same hx hA'.p.1.buf hs
      have h := msg_loopIn hp hx _ (Nat.lt_succ_self _) hA'
      rwa [e54, e47] at h

/-- **The lane loop, confined**: from its head to the copy out, with the whole tile in the buffer at `g 54`, by the
lanes left. Each step reads only `LaneRd` and writes only the tile's bytes in the buffer. -/
theorem lane_loopIn (hp : Placed code k) (hx : Ok x) :
    ∀ n {g : Nat → BitVec 64} {st : MachineState}, x.c.rowWords - (g 47).toNat < n →
      At2 k x.m0 176 x.Out (Hh x) c192 (PL x) g st (rtRel x.Rel) →
      Eventually (step1Acc (LaneRd x (g 54)) (LaneWr x (g 54)) Host.exe)
        (fun st' ↦ ∃ g', At2 k x.m0 176 x.Out (Hh x) c306 (P306 x) g' st' (rtRel x.Rel) ∧ g' 54 = g 54) st
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, g, _, hn, hA => (lane_stepIn hp hx hA).accSame.bindR fun _ ⟨h, hs⟩ ↦ by
      rcases h with ⟨g', hA'⟩ | ⟨g', hA', e47⟩
      · exact .done _ ⟨g', hA', hA.p.buf.same hx hA'.p.buf hs⟩
      · have e54 : g' 54 = g 54 := hA.p.buf.same hx hA'.p.buf hs
        have hlane := hA.p.2.2.2.1
        have h := lane_loopIn hp hx n (by omega) hA'
        rwa [e54] at h

end

end

#guard_axioms c192_stepIn
#guard_axioms c210_stepIn
#guard_axioms c240_stepIn
#guard_axioms lane_loopIn

end ProverX64V3Clmul.Ntt.Transpose
