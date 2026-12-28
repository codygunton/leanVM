module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.Leaf

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: the observes' values at a cut

The values the observes' walks read at a cut, from `MulMid`: the segment's words (`seg_*`), an
own cell's slot and its cell, a cell's state byte (`state_eval`), a flag byte written by a leaf
(`flag_byte`), and the page table's slot (`slotS_eval`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (wordAt_lt toNat_ofNat_lt)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Cell CellState)

public section

section
variable [Kraken.Labels] {env : Env}

/-- A byte zero-extended (`movzbl`). -/
theorem zext8_eval {x : Sym} {v : Nat} (hx : x.eval env = BitVec.ofNat 64 v) (hv : v < 256) :
    (Sym.un (.zext .W8) .W32 x).eval env = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  show (UnOp.apply (.zext .W8) .W32 (x.eval env)).toNat = _
  rw [hx]
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    BitVec.zeroExtend_eq_setWidth]
  omega

omit [Kraken.Labels] in
/-- A value's low byte as a number. -/
theorem mod256_low (v : BitVec 64) : v.toNat % 256 = (low .W8 v).toNat := by
  simp only [low, Width.bits, BitVec.toNat_setWidth]

/-- **The page table's slot** of the cell in the ghost `x`, the page table `pt`. -/
theorem slotS_eval {L : Sym} {x c : Nat} {pt : BitVec 64} (hx : Lo32 (env.vars x) c)
    (hL : L.eval env = pt) : (slotS L x).eval env = pt + BitVec.ofNat 64 (8 * (c / 65536)) := by
  have hc := hx.lt
  unfold slotS
  rw [eval_mkAdd64, eval_mkAdd64, eval_mkBin, hL, hiS_eval hx]
  have e : BinOp.apply .mul .W64 (BitVec.ofNat 64 (c / 65536)) ((Sym.lit 8).eval env) =
      BitVec.ofNat 64 (8 * (c / 65536)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [Sym.eval, BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, BitVec.toNat_mul,
      BitVec.toNat_ofNat]
    omega
  rw [e]
  show _ + BitVec.ofNat 64 0 = _
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

end

variable [Host] {k : Nat} {r : PC} {A : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}

/-- The segment, region 1 of every cut. -/
theorem reg1 {more : List (Nat × Nat)} (hrs : A.rs = rsFS ++ more) (hg : r.Gh g) {d : MachineData} :
    (A.envAt k g d).regions[1]? = some (r.c.sa, 272) := by
  rw [PC.regions_gh hrs hg]; rfl

/-- **A word of the segment**, loaded at a cut. -/
theorem seg_load {more : List (Nat × Nat)} (hrs : A.rs = rsFS ++ more) (hg : r.Gh g)
    {off n v : Nat} (hw : WordAt st.data.dmem (r.c.sa + BitVec.ofNat 64 off) n v) :
    (Sym.load 1 off n).eval (A.envAt k g st.data) = BitVec.ofNat 64 v :=
  Get.load_of (PC.base1 hrs hg) hw

/-- **The abandoned flag written** by a leaf (`movb $1, 264(sa)`). -/
theorem flag_byte {more : List (Nat × Nat)} (hrs : A.rs = rsFS ++ more)
    (hg : r.Gh g) (hm : Match (A.envAt k g st.data) S st'.data)
    (hw : findWrite 1 264 S.mem = some (.lit 1, 0)) :
    st'.data.dmem.get? (r.c.sa + 264#64) = some 1 := by
  have := hm.bytesAt_write (r := 1) (o := 264) (n := 1) (reg1 hrs hg) (by decide)
    (v := .lit 1) (fun i hi ↦ by obtain rfl : i = 0 := by omega
                                 exact hw)
  have h0 := this 0 (by simp)
  rw [show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero] at h0
  rw [h0]
  simp [Sym.eval, Sym.byteOf]

/-- **The leaf's writes in the abandoned flag's byte**. -/
theorem flag_same (hA : AtP k r A Q g st) {more : List (Nat × Nat)} (hrs : A.rs = rsFS ++ more)
    (hg : r.Gh g) (hm : Match (A.envAt k g st.data) S st'.data)
    (hw : writesWithin S [(1, 264, 265)] = true) :
    SameOutside st.data.dmem st'.data.dmem (InRange (r.c.sa + 264#64) 1) := by
  have hnw : NoWrap r.c.sa 272 := hA.wf.noWrap 1 r.c.sa 272 (reg1 hrs hg)
  intro p hp
  refine leaf_same hA hm hw p fun hl ↦ hp ?_
  exact inLim_one (lo := 264) (hi := 265) (reg1 hrs hg) hnw (by decide) (by decide) hl

/-! ## Regions inside the machine's -/

omit [Host] in
/-- **Part of a region**, apart from two others: mapped, not wrapping, apart from them. -/
theorem sub_region {d : DataMem} {b : BitVec 64} {n o n' : Nat} (hm : Mapped d b n)
    (hnw : NoWrap b n) (hle : o + n' ≤ n) (hpos : 0 < n') {a1 a2 : BitVec 64} {n1 n2 : Nat}
    (h1 : Apart a1 n1 b n) (h2 : Apart a2 n2 b n) :
    Mapped d (b + BitVec.ofNat 64 o) n' ∧ NoWrap (b + BitVec.ofNat 64 o) n' ∧
      Apart a1 n1 (b + BitVec.ofNat 64 o) n' ∧ Apart a2 n2 (b + BitVec.ofNat 64 o) n' := by
  have e : (b + BitVec.ofNat 64 o).toNat = b.toNat + o := by
    unfold NoWrap at hnw
    exact ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
  refine ⟨hm.shift hle, hnw.shift hle hpos, ?_, ?_⟩ <;> unfold Apart at * <;> rw [e] <;> omega

section
variable [Kraken.Labels] {σ : RtState} {d : DataMem} {sa : BitVec 64} {h : SegHdrs}
  {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr} {R : BitVec 64}

omit [Host] in
/-- **The page table's slot** of page `i`: mapped, not wrapping, apart from the frame and the
segment. -/
theorem slot_region (H : SegHeld σ d sa h s pg pgt ga n gh tb)
    (hF : FrameOk σ d R sa h s pg pgt ga n gh tb) {i : Nat} (hi : i < n) :
    Mapped d (pgt + BitVec.ofNat 64 (8 * i)) 8 ∧ NoWrap (pgt + BitVec.ofNat 64 (8 * i)) 8 ∧
      Apart (R - 8#64) 2808 (pgt + BitVec.ofNat 64 (8 * i)) 8 ∧
      Apart sa 272 (pgt + BitVec.ofNat 64 (8 * i)) 8 := by
  have hT : (pgt, 8 * n) ∈ ((ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n) ++ h.blocks ++
      gh.blocks s.mem.g :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hR : (pgt, 8 * n) ∈ segRegions sa ga pgt n pg h gh s.mem.g := List.mem_cons_of_mem _ hT
  have hS := (List.pairwise_cons.1 (H.disj.2 : List.Pairwise (fun a b : Region ↦ Apart a.1 a.2 b.1 b.2)
    ((sa, segBytes) :: (((ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n) ++ h.blocks ++
      gh.blocks s.mem.g)))).1 _ hT
  exact sub_region (H.mapped _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (H.disj.1 _ hR) (by omega) (by decide) (hF.seg _ hR) hS

omit [Host] in
/-- **An own cell's 29 bytes** in its page: mapped, not wrapping, apart from the frame and the
segment. -/
theorem cell_region (H : SegHeld σ d sa h s pg pgt ga n gh tb)
    (hF : FrameOk σ d R sa h s pg pgt ga n gh tb) {c : Nat} (hc : c / 65536 < n) :
    Mapped d (cellAddr pg c) 29 ∧ NoWrap (cellAddr pg c) 29 ∧ Apart (R - 8#64) 2808 (cellAddr pg c) 29 ∧
      Apart sa 272 (cellAddr pg c) 29 := by
  have hP : (pg (c / 65536), cellBytes * pageCells) ∈ pageRegs pg n :=
    List.mem_map.2 ⟨_, List.mem_range.2 hc, rfl⟩
  have hT : (pg (c / 65536), cellBytes * pageCells) ∈ ((ga, gpowBytes) :: (pgt, 8 * n) ::
      pageRegs pg n) ++ h.blocks ++ gh.blocks s.mem.g :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hP)))
  have hR : (pg (c / 65536), cellBytes * pageCells) ∈ segRegions sa ga pgt n pg h gh s.mem.g :=
    List.mem_cons_of_mem _ hT
  have hS := (List.pairwise_cons.1 (H.disj.2 : List.Pairwise (fun a b : Region ↦ Apart a.1 a.2 b.1 b.2)
    ((sa, segBytes) :: (((ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n) ++ h.blocks ++
      gh.blocks s.mem.g)))).1 _ hT
  have hm := Nat.mod_lt c (show 0 < 65536 by decide)
  exact sub_region (H.mapped _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hP)))) (H.disj.1 _ hR)
    (show cellBytes * (c % pageCells) + 29 ≤ cellBytes * pageCells by
      unfold cellBytes pageCells; omega) (by decide) (hF.seg _ hR) hS

end

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB
