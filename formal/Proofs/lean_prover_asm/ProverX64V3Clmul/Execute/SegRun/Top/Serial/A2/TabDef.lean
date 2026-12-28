module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsInv
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsModel
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.PredL
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks

/-!
# `segments::run`'s part a2 (x86-64): the arguments' table and the `Mem`, as the scan reads them

- `MemL`: the `Mem`'s pages and `used` where the steps start; `MemL.words`, `MemL.slot`, `MemL.cell` read them now;
- `TabD`: the table of `Prediction::args` in memory, its block `nb`; `TabD.keep`, its windows (`winGroup`,
  `winBucket`);
- `TQ`: a cut's facts in the scan, `tab_next`: a leaf without writes between two such cuts.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Mem Cell)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (memCell)
open ProverAsm.Runtime.HashTable (RawTable)
open ProverAsm.Commit.X64 (InRange.exists)
open ProverX64V3Clmul.Hints (inRange_off0 inRange_off)
open ProverX64V3Clmul.Execute.ExecOnce (segRunRoRegions)
open ProverX64V3Clmul.Execute.WalkMem (MemHdrs pageBytes)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt)
open ProverX64V3Clmul.Execute.SegRun (PagesAt CellAt cellAddr pageCells cellBytes)
open ProverX64V3Clmul.Execute.SegRun.Args (seedEntryAt argsConsts emptyGroupLabel SeedTableAt)

@[expose] public section

/-- **The `Mem` where the steps start**: the pages (`hd`) and `used`, in the objects' blocks. -/
structure MemL [Host] (X : Px a2Fx) (mm : Mem GPow) (hd : MemHdrs) : Prop where
  pages : PagesAt X.d0 X.c.ma hd.pt hd.pg mm.pages mm.cells
  used : WordAt X.d0 (X.c.ma + 736#64) 8 mm.used
  usedLe : mm.used ≤ pageCells * mm.pages
  ptIn : hd.pt.block 8 ⊆ X.bl
  pgIn : ∀ i < mm.pages, (hd.pg i, pageBytes) ∈ X.bl

/-- **The table `T` at `ctrl`** in memory `d`: aligned control bytes, each full bucket's entry; its block `nb`, or
hashbrown's static empty group and no block. -/
structure TabD [Kraken.Labels] (ctrl : BitVec 64) (T : RawTable Nat Cell) (nb : List Region) (d : DataMem) : Prop where
  align : ctrl.toNat % 16 = 0
  bytes : ∀ i < T.mask + 16, d.get? (ctrl + BitVec.ofNat 64 i) = some (T.ctrl i)
  entry : ∀ i ≤ T.mask, T.Full i → seedEntryAt d (ctrl - BitVec.ofNat 64 (40 * (i + 1))) (T.key i) (T.val i)
  shape : T.Shape
  empty : T.mask = 0 → T.fullList = []
  len : T.fullList.length < 2 ^ 64
  blk : (T.mask = 0 ∧ ctrl = addrOf emptyGroupLabel ∧ nb = []) ∨ (3 ≤ T.mask ∧ nb = [tabBlk 40 ctrl T.mask])

/-- **A cut's facts in the scan**: the table, the scan's fixed ghosts (the control bytes 253, the mask 254, `used`
260, the pages 261 and their count 262), and `Q`. -/
def TQ [Kraken.Labels] (mm : Mem GPow) (hd : MemHdrs) (ctrl : BitVec 64) (T : RawTable Nat Cell) (nb : List Region)
    (Q : (Nat → BitVec 64) → Prop) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  TabD ctrl T nb d ∧ (g 253 = ctrl ∧ g 254 = BitVec.ofNat 64 T.mask ∧ g 260 = BitVec.ofNat 64 mm.used ∧
    g 261 = hd.pt.ptr ∧ g 262 = BitVec.ofNat 64 mm.pages) ∧ Q g

/-- **Every bucket is memory's cell.** -/
def AllEq (mm : Mem GPow) (T : RawTable Nat Cell) : Prop :=
  ∀ i ≤ T.mask, T.Full i → memCell mm (T.key i) = T.val i

end

public section

variable [Host] {X : Px a2Fx} {xb nb : List Region} {g : Nat → BitVec 64} {st st' : MachineState} {σ : RtState}
  {d d' : DataMem} {mm : Mem GPow} {hd : MemHdrs} {ctrl : BitVec 64} {T : RawTable Nat Cell} {A B : Cut2}

/-! ## The `Mem` -/

/-- **The `Mem`'s words the scan loads.** -/
theorem MemL.words (M : MemL X mm hd) (hX : X.Ok) (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 xb σ d) :
    WordAt d (X.c.ma + BitVec.ofNat 64 736) 8 mm.used ∧ WordAt d (X.c.ma + BitVec.ofNat 64 8) 8 hd.pt.ptr.toNat ∧
      WordAt d (X.c.ma + BitVec.ofNat 64 16) 8 mm.pages := by
  have key : ∀ {o v : Nat}, o + 8 ≤ WalkMem.memBytes → WordAt X.d0 (X.c.ma + BitVec.ofNat 64 o) 8 v →
      WordAt d (X.c.ma + BitVec.ofNat 64 o) 8 v := fun ho h ↦ h.of_agree fun i hi ↦
    hS.eq (hX.sofar.obj_safe hX.layout (r := (X.c.ma, WalkMem.memBytes)) (by simp [objRegions]) (inRange_off (by omega)))
  exact ⟨key (by decide) M.used, key (by decide) M.pages.hdr.2, key (by decide) M.pages.len⟩

/-- **Page `i`'s pointer.** -/
theorem MemL.slot (M : MemL X mm hd) (hX : X.Ok) (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 xb σ d) {i : Nat}
    (hi : i < mm.pages) : WordAt d (hd.pt.ptr + BitVec.ofNat 64 (8 * i)) 8 (hd.pg i).toNat ∧
      Win X.c d (hd.pt.ptr + BitVec.ofNat 64 (8 * i)) 8 := by
  have hcap : i < hd.pt.cap.toNat := Nat.lt_of_lt_of_le hi M.pages.le
  have hc0 : hd.pt.cap ≠ 0 := fun h ↦ by
    rw [h] at hcap
    exact Nat.not_lt_zero _ hcap
  have hb : (hd.pt.ptr, 8 * hd.pt.cap.toNat) ∈ X.bl ++ X.own := List.mem_append_left _ (M.ptIn (by
    rw [VecHdr.block, ite_eq_right hc0]
    exact List.mem_singleton_self _))
  exact ⟨hS.word hX.sofar (M.pages.ptr i hi) fun j hj ↦ ⟨_, hb, inRange_off (by omega)⟩,
    (live_win hX.layout hS.sofar (List.mem_append_right _ hb) (by decide) (by omega)).1⟩

/-- **A cell below `used`.** -/
theorem MemL.cell (M : MemL X mm hd) (hX : X.Ok) (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 xb σ d) {k : Nat}
    (hk : k < mm.used) : CellAt d (cellAddr hd.pg k) (mm.cells k) ∧ Win X.c d (cellAddr hd.pg k) 32 := by
  have hk' := Nat.lt_of_lt_of_le hk M.usedLe
  have hb : (hd.pg (k / pageCells), pageBytes) ∈ X.bl ++ X.own :=
    List.mem_append_left _ (M.pgIn _ (Nat.div_lt_of_lt_mul hk'))
  have hle : cellBytes * (k % pageCells) + 32 ≤ pageBytes := by
    show cellBytes * (k % pageCells) + 32 ≤ 2097152
    unfold cellBytes pageCells
    omega
  refine ⟨SegWalk.CellAt.agree (M.pages.cell k hk') fun i hi ↦ hS.eq (lv_safe hX.sofar ⟨_, hb, ?_⟩),
    (live_win hX.layout hS.sofar (List.mem_append_right _ hb) (by decide) hle).1⟩
  unfold cellAddr
  exact inRange_off (by omega)

/-! ## The table -/

/-- **The static empty group's bytes** are outer memory. -/
theorem emptyGroup_out (h : Sofar X.c σ xb X.tb d) {q : BitVec 64} (hq : InRange (addrOf emptyGroupLabel) 16 q) :
    Out X.c q := by
  have hro : InRegions segRunRoRegions q := ⟨_, List.mem_append_right _ (List.mem_append_right _
    (List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩)), hq⟩
  obtain ⟨⟨-, -, h3, h4⟩, -⟩ := h.image q (.inl (by
    obtain ⟨r, hr, hin⟩ := hro
    exact ⟨r, List.mem_append_right _ (List.mem_append_left _ hr), hin⟩))
  rintro ⟨r, hr, hin⟩
  rw [Merge.wrs_eq] at hr
  rcases List.mem_cons.mp hr with e | hr
  · subst e
    exact h3 (h.frame_stack hin)
  · exact h4 ⟨r, List.mem_append_left _ hr, hin⟩

/-- The static empty group's window. -/
theorem emptyGroup_win (hX : X.Ok) (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 xb σ d) :
    Win X.c d (addrOf emptyGroupLabel) 16 := by
  obtain ⟨ha, -, -⟩ := (hS.argsEnv hX.argsEnv).consts _ (List.mem_cons_self (l := argsConsts.tail))
  exact ⟨ha.1, ha.2.1, by decide, fun i hi ↦ emptyGroup_out hS.sofar (inRange_off0 hi)⟩

/-- A table with a full bucket has a block. -/
theorem TabD.mask_ne (D : TabD ctrl T nb d) {v : Nat} (hv : v < T.fullList.length) : T.mask ≠ 0 := fun h ↦ by
  rw [D.empty h] at hv
  exact absurd hv (Nat.not_lt_zero v)

/-- The table's block, when the mask is not zero. -/
theorem TabD.nb_eq (D : TabD ctrl T nb d) (h0 : T.mask ≠ 0) : 3 ≤ T.mask ∧ nb = [tabBlk 40 ctrl T.mask] :=
  D.blk.resolve_left fun h ↦ h0 h.1

/-- **A window of the table's block.** -/
theorem TabD.win (D : TabD ctrl T nb d) (hX : X.Ok) (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 nb σ d)
    (h0 : T.mask ≠ 0) {x sz : Nat} (hsz : 0 < sz) (hx : x + sz ≤ 40 * (T.mask + 1) + T.mask + 1 + 16) :
    Win X.c d (ctrl - BitVec.ofNat 64 (40 * (T.mask + 1)) + BitVec.ofNat 64 x) sz :=
  (live_win hX.layout hS.sofar (N := 40 * (T.mask + 1) + T.mask + 1 + 16) (List.mem_append_left _ (by
    rw [(D.nb_eq h0).2]
    exact List.mem_singleton_self _)) hsz hx).1

/-- **Group `G`'s window.** -/
theorem TabD.winGroup (D : TabD ctrl T nb d) (hX : X.Ok) (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 nb σ d) {G : Nat}
    (hG : G = 0 ∨ T.mask ≠ 0 ∧ 16 * G + 16 ≤ T.mask + 1) : Win X.c d (ctrl + BitVec.ofNat 64 (16 * G)) 16 := by
  by_cases h0 : T.mask = 0
  · obtain rfl : G = 0 := hG.resolve_right fun h ↦ h.1 h0
    rw [show ctrl + BitVec.ofNat 64 (16 * 0) = ctrl from BitVec.add_zero ctrl,
      (D.blk.resolve_right fun h ↦ by have := h.1; omega).2.1]
    exact emptyGroup_win hX hS
  · have h := D.win hX hS h0 (x := 40 * (T.mask + 1) + 16 * G) (sz := 16) (by decide) (by omega)
    rwa [Merge.sub_add_off] at h

/-- **Bucket `i`'s window.** -/
theorem TabD.winBucket (D : TabD ctrl T nb d) (hX : X.Ok) (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 nb σ d)
    (h0 : T.mask ≠ 0) {i : Nat} (hi : i ≤ T.mask) : Win X.c d (ctrl - BitVec.ofNat 64 (40 * (i + 1))) 40 := by
  have h1 : 40 * (i + 1) ≤ 40 * (T.mask + 1) := Nat.mul_le_mul_left _ (by omega)
  rw [SegWalk.sub_eq_base_add ctrl h1]
  exact D.win hX hS h0 (by decide) (by omega)

/-- **The table stays** where its block's bytes do. -/
theorem TabD.keep (D : TabD ctrl T nb d) (hX : X.Ok) (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 nb σ d) {σ' : RtState}
    (hS' : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 nb σ' d')
    (hk : ∀ y ∈ nb, ∀ q, InRange y.1 y.2 q → d'.get? q = d.get? q) : TabD ctrl T nb d' := by
  by_cases h0 : T.mask = 0
  · obtain ⟨-, hc, -⟩ := D.blk.resolve_right fun h ↦ by have := h.1; omega
    obtain ⟨-, b1, -⟩ := (hS.argsEnv hX.argsEnv).consts _ (List.mem_cons_self (l := argsConsts.tail))
    obtain ⟨-, b2, -⟩ := (hS'.argsEnv hX.argsEnv).consts _ (List.mem_cons_self (l := argsConsts.tail))
    refine ⟨D.align, fun i hi ↦ ?_, fun i hi hf ↦ ?_, D.shape, D.empty, D.len, D.blk⟩
    · have hi' : i < (List.replicate 16 HashTable.ctrlEmpty).length := by rw [List.length_replicate]; omega
      rw [← D.bytes i hi, hc]
      exact (b2 i hi').trans (b1 i hi').symm
    · have hm := Worker.mem_fullList hi hf
      rw [D.empty h0] at hm
      exact absurd hm List.not_mem_nil
  · obtain ⟨-, hnb⟩ := D.nb_eq h0
    have key : ∀ x < 40 * (T.mask + 1) + T.mask + 1 + 16,
        d'.get? (ctrl - BitVec.ofNat 64 (40 * (T.mask + 1)) + BitVec.ofNat 64 x) =
          d.get? (ctrl - BitVec.ofNat 64 (40 * (T.mask + 1)) + BitVec.ofNat 64 x) := fun x hx ↦
      hk (tabBlk 40 ctrl T.mask) (by rw [hnb]; exact List.mem_singleton_self _) _ (inRange_off0 hx)
    refine ⟨D.align, fun i hi ↦ ?_, fun i hi hf ↦ ?_, D.shape, D.empty, D.len, D.blk⟩
    · have h := key (40 * (T.mask + 1) + i) (by omega)
      rw [Merge.sub_add_off] at h
      rw [h, D.bytes i hi]
    · have h1 : 40 * (i + 1) ≤ 40 * (T.mask + 1) := Nat.mul_le_mul_left _ (by omega)
      have ha : ∀ x < 40, d'.get? (ctrl - BitVec.ofNat 64 (40 * (i + 1)) + BitVec.ofNat 64 x) =
          d.get? (ctrl - BitVec.ofNat 64 (40 * (i + 1)) + BitVec.ofNat 64 x) := fun x hx ↦ by
        rw [SegWalk.sub_eq_base_add ctrl h1, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact key _ (by omega)
      obtain ⟨e1, e2⟩ := D.entry i hi hf
      exact ⟨e1.of_agree fun x hx ↦ ha x (by omega), SegWalk.CellAt.agree e2 fun x hx ↦ by
        rw [BitVec.add_assoc, show (8#64 + BitVec.ofNat 64 x : BitVec 64) = BitVec.ofNat 64 (8 + x) from
          (BitVec.ofNat_add 8 x).symm]
        exact ha _ (by omega)⟩

omit [Host] in
/-- **`Prediction::args`' table.** -/
theorem TabD.of [Kraken.Labels] {a : BitVec 64} {mp : Nat → Option Cell} (h : SeedTableAt d a ctrl T mp)
    (hblk : (T.mask = 0 ∧ ctrl = addrOf emptyGroupLabel ∧ nb = []) ∨ (3 ≤ T.mask ∧ nb = [tabBlk 40 ctrl T.mask])) :
    TabD ctrl T nb d ∧ WordAt d (a + 24#64) 8 T.fullList.length := by
  obtain ⟨hR, hrep⟩ := h
  have hcnt : T.items = T.fullList.length := by
    rw [hrep.items]
    simp only [RawTable.count, RawTable.fullList]
  have hit := hR.items
  rw [hcnt] at hit
  refine ⟨⟨hR.align, hR.ctrlBytes, fun i hi hf ↦ hR.elems i hi hf, hrep.shape, fun h0 ↦ ?_, Merge.wordAt8_lt hit, hblk⟩, hit⟩
  refine List.eq_nil_iff_forall_not_mem.mpr fun i hi ↦ ?_
  obtain ⟨hle, hf⟩ := Worker.of_mem_fullList hi
  have hi0 : i = 0 := Nat.le_zero.mp (Nat.le_trans hle (Nat.le_of_eq h0))
  have he := (hrep.empty h0).2.2 0 (by decide)
  rw [hi0, RawTable.Full, he] at hf
  exact absurd hf (by decide)

/-! ## A leaf without writes -/

/-- Read-only windows. -/
theorem Wins.ro {ro : List Nat} {ws : List (BitVec 64 × Nat)} (h : ∀ w ∈ ws, Win X.c d w.1 w.2)
    (hro : ∀ i < ws.length, 13 + i ∈ ro) : Wins X.c d ro ws :=
  ⟨h, fun i _ hi hn ↦ absurd (hro i (List.getElem?_eq_some_iff.mp hi).1) hn, fun i j _ _ hi hj _ hn ↦
    hn.elim (absurd (hro i (List.getElem?_eq_some_iff.mp hi).1)) (absurd (hro j (List.getElem?_eq_some_iff.mp hj).1))⟩

/-- **A leaf without writes between two cuts of the scan**: `B`'s windows `ws` are read-only. -/
theorem tab_next (hX : X.Ok) {Q Q' : (Nat → BitVec 64) → Prop} (hA : X.At A nb (TQ mm hd ctrl T nb Q) g st)
    {ws0 : List (Nat × Nat)} (hA0 : A.rs = baseRs ++ ws0) {ws : List (Nat × Nat)} (hrs : B.rs = baseRs ++ ws) {ro : List Nat}
    (hro : B.ro = baseRo ++ ro) (hborn : ∀ i < ws.length, 13 + i ∈ B.born) (hin : ∀ i < ws.length, 13 + i ∈ B.ro)
    {bd : List (Sym × Nat)} (hbd : B.bounds = spillAligned ++ bd) {S : SState}
    (hm : Match (A.envAt X.c.k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (X.c.k + B.i)) {σs : List (Nat × Sym)}
    (hσ : σFree a2Fx σs = true) (hok : edgeOk2 σs A B 13 S [] = true)
    (hcv : (A.dirty ++ []).all (covered σs [] A B) = true)
    (hG : gOf σs (A.envAt X.c.k g st.data) 253 = g 253 ∧ gOf σs (A.envAt X.c.k g st.data) 254 = g 254 ∧
      gOf σs (A.envAt X.c.k g st.data) 260 = g 260 ∧ gOf σs (A.envAt X.c.k g st.data) 261 = g 261 ∧
      gOf σs (A.envAt X.c.k g st.data) 262 = g 262)
    (hW : ∀ q ∈ ws, Win X.c st.data.dmem (gOf σs (A.envAt X.c.k g st.data) q.1) q.2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt X.c.k (gOf σs (A.envAt X.c.k g st.data)) st'.data) =
      (B.envAt X.c.k (gOf σs (A.envAt X.c.k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbds : ∀ q ∈ bd, (q.1.eval (B.envAt X.c.k (gOf σs (A.envAt X.c.k g st.data)) st'.data)).toNat < q.2)
    (hQ : Q' (gOf σs (A.envAt X.c.k g st.data))) :
    X.At B nb (TQ mm hd ctrl T nb Q') (gOf σs (A.envAt X.c.k g st.data)) st' := by
  have hd' : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf (writes_nil (edgeOk2_writes hok))
  obtain ⟨-, -, -, hD, ⟨h1, h2, h3, h4, h5⟩, -⟩ := hA.p
  obtain ⟨e1, e2, e3, e4, e5⟩ := hG
  refine Px.next hX hA hA0 hrs hro hborn hbd hm hpc hσ (limF := []) hok hcv (by decide)
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun _ _ _ ↦ ⟨Wins.ro (fun w hw ↦ ?_) (by rwa [List.length_map]), hal,
      fun q hq ↦ .inr (hbds q hq)⟩)
    fun _ _ _ _ ↦ ⟨by rw [hd']; exact hD, ⟨e1.trans h1, e2.trans h2, e3.trans h3, e4.trans h4, e5.trans h5⟩, hQ⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
  rw [hd']
  exact hW q hq

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
