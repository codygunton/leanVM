module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EnvWin
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvStore
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsCell

/-!
# The merge's events in `segments::run` (x86-64): a cell's windows

- `EvMid.heldMem`: the `Mem`'s headers in the events' state;
- `EvMid.cell`: a covered cell `a` of memory: its page's slot in the page table and its own 32 bytes are windows;
- `mem_words`: the template's words of the `Mem` (ghosts `64` to `66`): `used`, the page table, the page count;
- `slot_eval`, `cell_eval`: the addresses the code computes for the two.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg Event)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun (slot CellAt cellAddr cellBytes pageCells)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (shr16 off32)
open ProverX64V3Clmul.Trace (add_apply mul_apply ofNat_toNat')

public section

section
variable [Host] {c : Ctx} {i : Nat} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own ab xb rs : List Region} {σ : RtState} {tb : Option GPowHdr}
  {l : List Event} {m mo : Mem GPow} {st : MachineState} {hm : MemHdrs} {o : BitVec 64}

/-- **The `Mem` in the events' state**: its headers, and the objects' other blocks. -/
theorem EvMid.heldMem [ObPin] (h : EvMid c i s t yp p n j es' bl own ab xb σ tb l m mo st) :
    ∃ (hm : MemHdrs) (rs : List Region), bl = hm.blocks (gless mo) ++ rs ∧
      MemHeld σ st.data.dmem c.ma hm (gless mo) tb := by
  obtain ⟨_, _, _, _, _, _, -, -, -, hobj⟩ := h.model
  obtain ⟨hm, hs, _, hc, _, rh, hk, hM, -, -, -, -, -, -, hbl, -⟩ := hobj
  refine ⟨hm, hs.block 40 ++ (hc.block 4 ++ (rowSetBlocks rh ++ hk.block lanesBytes)), ?_, hM⟩
  rw [hbl]
  simp only [List.append_assoc]

/-- **A covered cell's windows**: its page's slot in the page table, which holds the page's address, and the cell's own
32 bytes. -/
theorem EvMid.cell [ObPin] (hL : Layout c) (h : EvMid c i s t yp p n j es' bl own ab xb σ tb l m mo st)
    (hbl : bl = hm.blocks (gless mo) ++ rs) (hM : MemHeld σ st.data.dmem c.ma hm (gless mo) tb)
    (h176 : WordAt st.data.dmem (c.R + 176#64) 8 o.toNat) {a : Nat} (ha : a < mo.used) :
    a / pageCells < mo.pages ∧
      WinW c st.data.dmem o (hm.pt.ptr + BitVec.ofNat 64 (8 * (a / pageCells))) 8 ∧
      WordAt st.data.dmem (hm.pt.ptr + BitVec.ofNat 64 (8 * (a / pageCells))) 8 (hm.pg (a / pageCells)).toNat ∧
      WinW c st.data.dmem o (cellAddr hm.pg a) 32 ∧ CellAt st.data.dmem (cellAddr hm.pg a) (mo.cells a) := by
  obtain ⟨_, gs, _, gj, ob, _, hO, -, -, -⟩ := h.model
  have hj : j < gs.length := (List.getElem?_eq_some_iff.mp hO.gj').1
  obtain rfl : o = slot ob j := BitVec.eq_of_toNat_eq (h176.2.symm.trans hO.words.2.2.2.2.2)
  have hP := hM.full.mem.pages
  have hac : a < pageCells * mo.pages := Nat.lt_of_lt_of_le ha hM.full.mem.usedLe
  have hq : a / pageCells < mo.pages := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]
    exact hac
  have hle : mo.pages ≤ hm.pt.cap.toNat := hP.le
  have hcap : hm.pt.cap ≠ 0 := fun e ↦ by
    rw [e] at hle
    exact absurd (Nat.lt_of_lt_of_le hq hle) (Nat.not_lt_zero _)
  -- the page table's block and the page
  have hpt : (hm.pt.ptr, 8 * hm.pt.cap.toNat) ∈ bl := by
    rw [hbl]
    refine List.mem_append_left _ ?_
    unfold MemHdrs.blocks
    simp only [List.append_assoc]
    refine List.mem_append_left _ ?_
    rw [VecHdr.block, ite_eq_right_of_eq_false _ _ (eq_false hcap)]
    exact List.mem_singleton_self _
  have hpg : (hm.pg (a / pageCells), pageBytes) ∈ bl := by
    rw [hbl]
    exact List.mem_append_left _ ((hm.blocks_perm (gless mo)).mem_iff.mpr (List.mem_append_left _ (page_mem hac)))
  have hr : cellBytes * (a % pageCells) + 32 ≤ pageBytes := by
    have := Nat.mod_lt a (show 0 < pageCells by decide)
    show 32 * (a % 65536) + 32 ≤ 2097152
    have h' : a % 65536 < 65536 := this
    omega
  exact ⟨hq, h.env.winBlk hL hO.blocks.1 hj (.inl hpt) (by decide) (by omega), hP.ptr _ hq,
    h.env.winBlk hL hO.blocks.1 hj (.inl hpg) (by decide) hr, hP.cell a hac⟩

/-- **The template's words of the `Mem`**: `used` (ghost `64`), the page table (`65`), the page count (`66`). -/
theorem mem_words {it : BitVec 64} {g : Nat → BitVec 64} (hg : BaseG c it g) {C : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH C P g st c.rel)
    {r : List (Nat × Nat)} (hrs : C.rs = Serial.baseRs ++ r) (hw : ∀ w ∈ memW, w ∈ C.words)
    (hM : MemHeld σ st.data.dmem c.ma hm (gless m) tb) :
    g 64 = BitVec.ofNat 64 m.used ∧ g 65 = hm.pt.ptr ∧ g 66 = BitVec.ofNat 64 m.pages := by
  have w64 := mem_word hg hA hrs (o := 736) (v := 64) (hw _ (by decide))
  have w65 := mem_word hg hA hrs (o := 8) (v := 65) (hw _ (by decide))
  have w66 := mem_word hg hA hrs (o := 16) (v := 66) (hw _ (by decide))
  have hF := hM.full.mem
  refine ⟨?_, BitVec.eq_of_toNat_eq (w65.2.symm.trans hF.pages.hdr.2.2), ?_⟩
  · rw [← ofNat_toNat' (g 64)]
    exact congrArg _ (w64.2.symm.trans hF.used.2)
  · rw [← ofNat_toNat' (g 66)]
    exact congrArg _ (w66.2.symm.trans hF.pages.len.2)

end

/-! ## What the code computes -/

section
variable [Kraken.Labels] {E : Env}

/-- **A page's slot**: the page table's address and eight times the cell's page index. -/
theorem slot_eval {b k : Sym} {pt : BitVec 64} {a : Nat} (hb : b.eval E = pt) (hk : k.eval E = BitVec.ofNat 64 a)
    (ha : a < 2 ^ 32) :
    (Sym.bin .add .W64 b (.bin .mul .W64 (.bin .shr .W32 k (.lit 16)) (.lit 8))).eval E =
      pt + BitVec.ofNat 64 (8 * (a / pageCells)) := by
  show BinOp.apply .add .W64 (b.eval E) (BinOp.apply .mul .W64
    (BinOp.apply .shr .W32 (k.eval E) (BitVec.ofNat 64 16)) (BitVec.ofNat 64 8)) = _
  rw [hb, hk, shr16 ha, mul_apply, add_apply, Nat.mul_comm]

/-- **A cell's address**: its page's and thirty-two times its place in it. -/
theorem cell_eval {b k : Sym} {pg : Nat → BitVec 64} {a : Nat} (hb : b.eval E = pg (a / pageCells))
    (hk : k.eval E = UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 a)) :
    (Sym.bin .add .W64 b (.bin .shl .W32 k (.lit 5))).eval E = cellAddr pg a := by
  show BinOp.apply .add .W64 (b.eval E) (BinOp.apply .shl .W32 (k.eval E) (BitVec.ofNat 64 5)) = _
  rw [hb, hk, off32, add_apply]
  rfl

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
