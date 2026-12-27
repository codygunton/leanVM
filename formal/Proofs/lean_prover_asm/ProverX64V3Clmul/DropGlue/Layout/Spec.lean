module

public import ProverX64V3Clmul.DropGlue.Layout.Coords
import ProverAsm.Heavy

/-!
# `drop_glue::<cpu::layout::Layout>` (x86-64)

`layoutDrop_spec`: from the `Layout`'s first 88 bytes at RDI, holding the model's `L` (`LayoutAt`), the drop gives the
heap blocks of the layout (`layoutBlocks`) back in order and returns, the hole left alone. It needs `64 n + 64` bytes
more than `free` below its own frame, for coordinates of height at most `n`.

`vec_spec` is the code for one of the three `Vec<Block>`s: the loop that drops each block's `Vec<Coord>` (`loop_spec`),
then the buffer. `finish_spec` is the placements' buffer.
-/

namespace ProverX64V3Clmul.DropGlue.Layout

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Shim.Drop ProverAsm.Model.End ProverAsm.Model.Layout
open ProverAsm.Statement.Commit (off)
open ProverAsm.Contract.Bus.Callees (LayoutAt)
open ProverAsm.Contract.Bus.LayoutDrop
open ProverX64V3Clmul.DropGlue.RowSet (Same cz cz_eval kept_of_same)

namespace Whole

public section
variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {bl d : List Blk} {m0 mp : MachineData}
  {st : MachineState} {a : BitVec 64} {j : Nat}

omit [Host] in
theorem off_nil (p : BitVec 64) : off p 0 = p := by
  rw [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

omit [Host] in
/-- The capacity of the `Vec` at `o` in the layout. -/
theorem field0 (dm : DataMem) (a : BitVec 64) (o : Nat) :
    BitVec.ofNat 64 (wordOf dm (a + BitVec.ofNat 64 o) 8) = BitVec.ofNat 64 (fieldOf dm (off a o) 0) := by
  rw [fieldOf, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

omit [Host] in
/-- Its buffer. -/
theorem field1 (dm : DataMem) (a : BitVec 64) (o : Nat) :
    BitVec.ofNat 64 (wordOf dm (a + BitVec.ofNat 64 (o + 8)) 8) = bufOf dm (off a o) := by
  rw [bufOf, fieldOf, Nat.mul_one, off, add_add_ofNat]

omit [Host] in
/-- Its length. -/
theorem field2 (dm : DataMem) (a : BitVec 64) (o : Nat) :
    BitVec.ofNat 64 (wordOf dm (a + BitVec.ofNat 64 (o + 16)) 8) = BitVec.ofNat 64 (fieldOf dm (off a o) 2) := by
  rw [fieldOf, show 8 * 2 = 16 from rfl, off, add_add_ofNat]

/-- The registers in the loop of a `Vec<Block>` with the buffer `p`, at the block at `e`, `n` blocks left. -/
structure BlockAt (rt : Runtime) (S : Nat) (σ : RtState) (bl : List Blk) (m0 mp : MachineData) (a p : BitVec 64)
    (d : List Blk) (e : BitVec 64) (n : Nat) (st : MachineState) : Prop where
  tail : Tail cF rt S σ bl m0 mp d st
  rbx : st.data.regs.get64 .rbx = a
  r15 : st.data.regs.get64 .r15 = p
  rdi : st.data.regs.get64 .rdi = e
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (n + 1)

section
variable (hp : Placed lCode k) (hdk : DfKept) (V : Pre cF rt S σ [(a, 88)] bl m0) (P : Pushed cF rt S σ m0 mp)
include hp hdk V P

/-- **The loop's test** (`14 + 19 j`): no block is left, or one is. -/
theorem test_spec (hj : j < 3) {R : MachineState → Prop} {p e : BitVec 64} {n : Nat}
    (I : BlockAt rt S σ bl m0 mp a p d e n st) (hn : n + 1 < 2 ^ 64) (hpc : st.pc = Host.addrOf (k + (14 + 19 * j)))
    (cont : ∀ st', BlockAt rt S σ bl m0 mp a p d e n st' →
      st'.pc = Host.addrOf (k + if n = 0 then 22 + 19 * j else 17 + 19 * j) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hlen := lEnds.1
  obtain ⟨-, l22, -, ⟨S1, x1, hx1, rfl, hmem1, hsame1⟩, -⟩ := lBlocks j hj
  have hm := match_n I.tail 0
  refine I.tail.test hdk (seg_in hp (by omega) (by decide)) hx1 (nEnv_wf V (I.tail.kept P) 0) hm rfl hmem1
    (hsame1 .rsp (by simp)) hpc fun st1 B1 hm1 _ hpc1 ↦ ?_
  have kp : ∀ r ∈ (.rdi :: sRegs : List Reg64), st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦
    kept_of_same hm hm1 hsame1 hr
  have hc : (SBool.cmp .eq .W64 (.reg .r13) (.lit 1)).eval (nEnv m0 st.data 0) = decide (n = 0) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Env.ofMachine_regs, I.r13]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  refine cont st1 ⟨B1, (kp _ (by simp)).trans I.rbx, (kp _ (by simp)).trans I.r15, (kp _ (by simp)).trans I.rdi,
    (kp _ (by simp)).trans I.r13⟩ ?_
  rw [hc] at hpc1
  by_cases h0 : n = 0
  · simp only [h0, decide_true, ↓reduceIte] at hpc1 ⊢
    exact hpc1.trans (hp.label l22)
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1 ⊢
    exact hpc1.trans (by rw [seg_len (by omega)]; congr 1; omega)

/-- **The step to the next block** (`17 + 19 j`): R12 the next block, one block less in R13. -/
theorem inc_spec (hj : j < 3) {R : MachineState → Prop} {p e : BitVec 64} {n : Nat}
    (I : BlockAt rt S σ bl m0 mp a p d e (n + 1) st) (hpc : st.pc = Host.addrOf (k + (17 + 19 * j)))
    (cont : ∀ st', BlockAt rt S σ bl m0 mp a p d e n st' → st'.data.regs.get64 .r12 = off e 40 →
      st'.pc = Host.addrOf (k + (19 + 19 * j)) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hlen := lEnds.1
  obtain ⟨-, -, -, -, ⟨S1, x1, hx1, rfl, hmem1, hsame1, h12, h13⟩, -⟩ := lBlocks j hj
  have hm := match_n I.tail 0
  refine I.tail.write V P hdk (seg_in hp (by omega) (by decide)) hx1 (fun _ h ↦ by cases h)
    (nEnv_wf V (I.tail.kept P) 0) hm rfl rfl (fun w hw ↦ by rw [hmem1] at hw; cases hw) (hsame1 .rsp (by simp)) hpc
    fun st1 B1 hm1 _ hpc1 ↦ ?_
  have kp : ∀ r ∈ [Reg64.rdi, .rsp, .rbx, .r15], st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦
    kept_of_same hm hm1 hsame1 hr
  refine cont st1 ⟨B1, (kp _ (by simp)).trans I.rbx, (kp _ (by simp)).trans I.r15, (kp _ (by simp)).trans I.rdi, ?_⟩ ?_
    (hpc1.trans (by rw [seg_len (by omega)]; congr 1; omega))
  · rw [hm1.regs _ _ h13]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, I.r13]
    rw [BitVec.ofNat_add (n + 1) 1, BitVec.add_sub_cancel]
  · rw [hm1.regs _ _ h12]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, I.rdi]

/-- **The call on a block's `Vec<Coord>`** (`19 + 19 j`), then the jump to the test. -/
theorem call_spec (hj : j < 3) {R : MachineState → Prop} {p e : BitVec 64} {n cap : Nat} {b1 r : List Blk}
    {cs : List Coord} (I : BlockAt rt S σ bl m0 mp a p d e n st) (h12 : st.data.regs.get64 .r12 = off e 40)
    (hB : (p, cap) ∈ bl) (hBn : (p, cap) ∉ d ++ b1) (hW : Within e 24 p cap) (hS : 64 ≤ S)
    (hcallee : CallSpec rt (S - 64) cs) (hR : VecR m0.dmem e cs b1) (hpfx : d ++ b1 ++ r <+: bl)
    (hpc : st.pc = Host.addrOf (k + (19 + 19 * j)))
    (cont : ∀ st', BlockAt rt S σ bl m0 mp a p (d ++ b1) (off e 40) n st' → st'.pc = Host.addrOf (k + (14 + 19 * j)) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hlen := lEnds.1
  obtain ⟨l14, -, -, -, -, ⟨S2, x2, hx2, rfl, ⟨hmem2, hrsp2, hkeep2⟩, hrdi2⟩, ⟨S4, x4, hx4, rfl, hmem4, hsame4, hrdi4⟩,
    -⟩ := lBlocks j hj
  have hBd : (p, cap) ∉ d := fun h ↦ hBn (List.mem_append_left _ h)
  have hnB : NoWrap p cap := (V.blk hB).2.2
  have hga : GotApart e 24 := gotApart_within hW hnB (V.pre.2.2.2.2.1.2.1 (p, cap) (V.live _ hB))
  refine I.tail.callDropIn V P hdk (Fc := cF) (Sc := S - 64) (by show S - 64 + 56 + 8 ≤ S; omega) V.ok
    (objsC := [(e, 24)]) (dsC := b1) (hcallee _ b1) (fun o ho ↦ ?_) (List.pairwise_singleton _ _)
    (seg_in hp (by omega) (by decide)) hx2 (nEnv_wf V (I.tail.kept P) _) rfl (match_n I.tail _) rfl rfl hmem2 hrsp2
    hkeep2 hpc hpfx (fun m hm2 hs ↦ ⟨?_, ?_⟩) fun st3 B3 hpc3 hsv3 _ ↦ ?_
  · rw [List.mem_singleton] at ho
    subst ho
    exact ⟨hW.noWrap hnB, hga, fun i hi ↦ .inr ⟨(p, cap), hB, hBn, hW.inRange hnB hi⟩⟩
  · exact (hm2.regs _ _ hrdi2).trans I.rdi
  · refine hR.congr (fun i hi ↦ pushed_blk V P I.tail hs hB hBd (hW.inRange hnB hi)) fun b hb i hi ↦ ?_
    exact pushed_blk V P I.tail hs (hpfx.subset (List.mem_append_left _ (List.mem_append_right _ hb)))
      (notin_of_pfx ((List.prefix_append _ _).trans hpfx) V.nodup hb) (NativeRustcX64.inRange_lt hi)
  · have hm3 := match_n B3 0
    refine B3.jump hdk (seg_in hp (by omega) (by decide)) hx4 (nEnv_wf V (B3.kept P) 0) hm3 rfl hmem4
      (hsame4 .rsp (by simp)) (hpc3.trans (by rw [seg_len (by omega)]; congr 1; omega)) fun st4 B4 hm4 _ hpc4 ↦ ?_
    have k4 : ∀ r, calleeSaved r = true → st4.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦
      (kept_of_same hm3 hm4 hsame4 (mem_sRegs hr)).trans (hsv3 r hr)
    exact cont st4 ⟨B4, (k4 _ rfl).trans I.rbx, (k4 _ rfl).trans I.r15,
      (hm4.regs _ _ hrdi4).trans ((hsv3 .r12 rfl).trans h12), (k4 _ rfl).trans I.r13⟩ (hpc4.trans (hp.label l14))

/-- **One block** (`14 + 19 j` round to itself): the heap blocks `b1` of its coordinates given back. -/
theorem iter_spec (hj : j < 3) {R : MachineState → Prop} {p e : BitVec 64} {n cap : Nat} {b1 r : List Blk}
    {cs : List Coord} (I : BlockAt rt S σ bl m0 mp a p d e (n + 1) st) (hn : n + 1 + 1 < 2 ^ 64)
    (hB : (p, cap) ∈ bl) (hBn : (p, cap) ∉ d ++ b1) (hW : Within e 24 p cap) (hS : 64 ≤ S)
    (hcallee : CallSpec rt (S - 64) cs) (hR : VecR m0.dmem e cs b1) (hpfx : d ++ b1 ++ r <+: bl)
    (hpc : st.pc = Host.addrOf (k + (14 + 19 * j)))
    (cont : ∀ st', BlockAt rt S σ bl m0 mp a p (d ++ b1) (off e 40) n st' → st'.pc = Host.addrOf (k + (14 + 19 * j)) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  refine test_spec hp hdk V P hj I hn hpc fun st1 I1 hpc1 ↦ ?_
  rw [ite_eq_right (Nat.succ_ne_zero n)] at hpc1
  exact inc_spec hp hdk V P hj I1 hpc1 fun st2 I2 h12 hpc2 ↦
    call_spec hp hdk V P hj I2 h12 hB hBn hW hS hcallee hR hpfx hpc2 cont

omit hp hdk V P [Host] in
/-- The next block of a buffer. -/
theorem next_block (p : BitVec 64) (i : Nat) : off (off p (40 * i)) 40 = off p (40 * (i + 1)) := by
  rw [off, off, off, add_add_ofNat, Nat.mul_succ]

/-- **The loop over the blocks** `rest` of a `Vec` with the buffer `buf` (`cap` blocks of room at `p`), from the one at
`40 i`: the heap blocks `kr` of their coordinates given back. -/
theorem loop_spec (hj : j < 3) {p : BitVec 64} {cap n : Nat} (hcap : cap < 2 ^ 63) (hS : 64 ≤ S)
    (hcallee : ∀ cs, coordsHeight cs ≤ n → CallSpec rt (S - 64) cs) {buf tl : List Blk}
    (hbuf : cap ≠ 0 → buf = [(p, 40 * cap)]) :
    ∀ (rest : List Block) (i : Nat) (d kr : List Blk) (st : MachineState), i + rest.length ≤ cap →
    blocksHeight rest ≤ n → bl = d ++ (kr ++ (buf ++ tl)) →
    BlocksR m0.dmem (off p (40 * i)) rest kr → BlockAt rt S σ bl m0 mp a p d (off p (40 * i)) rest.length st →
    st.pc = Host.addrOf (k + (14 + 19 * j)) →
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + (22 + 19 * j)) ∧
      Tail cF rt S σ bl m0 mp (d ++ kr) st' ∧ st'.data.regs.get64 .rbx = a ∧ st'.data.regs.get64 .r15 = p) st := by
  intro rest
  induction rest with
  | nil =>
    intro i d kr st _ _ _ hR I hpc
    obtain rfl : kr = [] := hR
    refine test_spec hp hdk V P hj I (show 0 + 1 < 2 ^ 64 by decide) hpc fun st1 I1 hpc1 ↦
      .done _ ⟨hpc1, ?_, I1.rbx, I1.r15⟩
    rw [List.append_nil]; exact I1.tail
  | cons b rest ih =>
    intro i d kr st hi hh hbl hR I hpc
    rw [List.length_cons] at hi I
    rw [blocksHeight] at hh
    obtain ⟨b1, b2, hkr, hc, hrest⟩ := hR
    have hpfx : (d ++ b1) ++ (b2 ++ ((p, 40 * cap) :: tl)) <+: bl := by
      rw [hbl, hkr, hbuf (by omega)]
      simp only [List.append_assoc, List.singleton_append]; exact List.prefix_refl _
    have hB : (p, 40 * cap) ∈ bl := hpfx.subset (by simp)
    have hBn : (p, 40 * cap) ∉ d ++ b1 := notin_of_pfx hpfx V.nodup (by simp)
    have hW : Within (off p (40 * i)) 24 p (40 * cap) := within_add (V.blk hB).2.2 (by omega) (by decide)
    refine iter_spec hp hdk V P hj I (by omega) hB hBn hW hS (hcallee b.coords (by omega)) hc hpfx hpc
      fun st3 I3 hpc3 ↦ ?_
    rw [next_block] at I3
    rw [next_block] at hrest
    refine (ih (i + 1) (d ++ b1) b2 st3 (by omega) (by omega) (by rw [hbl, hkr]; simp only [List.append_assoc])
      hrest I3 hpc3).mono fun st4 h4 ↦ ⟨h4.1, ?_, h4.2.2⟩
    rw [hkr, ← List.append_assoc]; exact h4.2.1

/-- **The test of a capacity** at `o` in the layout, by the block at `c`. -/
theorem cap_spec {R : MachineState → Prop} {c o : Nat} {l : Label} (ho8 : o + 8 ≤ 88) (hc : c + 3 ≤ lCode.length)
    (hx : RowSet.Runs (seg lCode c 3) (oS 88 .rbx) fun S x ↦ x = .cond (cz o) l ∧ S.mem = [] ∧
      Same [.rsp, .rbx, .r15] (oS 88 .rbx) S)
    (B : Tail cF rt S σ bl m0 mp d st) (hbx : st.data.regs.get64 .rbx = a) (hpc : st.pc = Host.addrOf (k + c))
    (cont : ∀ st', Tail cF rt S σ bl m0 mp d st' → st'.data.regs.get64 .rbx = a →
      st'.data.regs.get64 .r15 = st.data.regs.get64 .r15 →
      st'.pc = (if fieldOf m0.dmem (off a o) 0 = 0 then Kraken.label! l else Host.addrOf (k + c + 3)) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have ho : (a, 88) ∈ [((a, 88) : Blk)] := List.mem_singleton_self _
  obtain ⟨S1, x1, hx1, rfl, hmem1, hsame1⟩ := hx
  have hm := match_o V P B (o := (a, 88)) hbx 0
  have hl : (oEnv m0 st.data (a, 88) 0).load 1 o 8 = BitVec.ofNat 64 (fieldOf m0.dmem (off a o) 0) :=
    (load_o V P B ho (k := o) ho8 0).trans (field0 m0.dmem a o)
  refine B.test hdk (seg_in hp hc (by decide)) hx1 (oEnv_wf V (B.kept P) ho (Nat.succ_pos _) 0) hm rfl hmem1
    (hsame1 .rsp (by simp)) hpc fun st1 B1 hm1 _ hpc1 ↦ ?_
  rw [cz_eval hl (fieldOf_lt _ _ _), seg_len hc] at hpc1
  refine cont st1 B1 ((kept_of_same hm hm1 hsame1 (by simp)).trans hbx) (kept_of_same hm hm1 hsame1 (by simp)) ?_
  by_cases h0 : fieldOf m0.dmem (off a o) 0 = 0
  · rw [ite_eq_left h0]
    rwa [decide_eq_true h0, ite_eq_left rfl] at hpc1
  · rw [ite_eq_right h0]
    rwa [decide_eq_false h0, ite_eq_right Bool.false_ne_true] at hpc1

/-- **The call of `free` on the buffer in R15**, by the block at `c`. -/
theorem free_spec (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S) {R : MachineState → Prop} {c : Nat} {b : Blk} {tl : List Blk}
    (hc : c + 2 ≤ lCode.length)
    (hx : RowSet.Runs (seg lCode c 2) (oS 88 .rbx) fun S x ↦ x = .call "free" ∧ CallAt (oS 88 .rbx) S ∧
      S.reg .rdi = some (.reg .r15))
    (B : Tail cF rt S σ bl m0 mp d st) (hbx : st.data.regs.get64 .rbx = a) (h15 : st.data.regs.get64 .r15 = b.1)
    (hbl : bl = d ++ b :: tl) (hpc : st.pc = Host.addrOf (k + c))
    (cont : ∀ st', Tail cF rt S σ bl m0 mp (d ++ [b]) st' → st'.data.regs.get64 .rbx = a →
      st'.pc = Host.addrOf (k + c + 2) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have ho : (a, 88) ∈ [((a, 88) : Blk)] := List.mem_singleton_self _
  obtain ⟨S2, x2, hx2, rfl, ⟨hmem2, hrsp2, hkeep2⟩, hrdi2⟩ := hx
  exact B.call V P hdk hSf hfree (seg_in hp hc (by decide)) hx2 (oEnv_wf V (B.kept P) ho (Nat.succ_pos _) _) rfl
    (match_o V P B (o := (a, 88)) hbx _) rfl rfl hmem2 hrsp2 hkeep2 hrdi2 h15 hpc (r := tl)
    (by rw [hbl]) fun st3 B3 hpc3 hsv3 _ ↦
      cont st3 B3 ((hsv3 .rbx rfl).trans hbx) (by rw [hpc3, seg_len hc])

/-- **The buffer of a `Vec<Block>`** (`22 + 19 j`), given back if there is one. -/
theorem buffer_spec (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S) (hj : j < 3) {R : MachineState → Prop} {tl : List Blk}
    (B : Tail cF rt S σ bl m0 mp d st) (hbx : st.data.regs.get64 .rbx = a)
    (h15 : st.data.regs.get64 .r15 = bufOf m0.dmem (off a (24 * j)))
    (hbl : bl = d ++ (vecBuf m0.dmem 40 (off a (24 * j)) ++ tl)) (hpc : st.pc = Host.addrOf (k + (22 + 19 * j)))
    (cont : ∀ st', Tail cF rt S σ bl m0 mp (d ++ vecBuf m0.dmem 40 (off a (24 * j))) st' →
      st'.data.regs.get64 .rbx = a → st'.pc = Host.addrOf (k + (27 + 19 * j)) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hlen := lEnds.1
  obtain ⟨-, -, l27, -, -, -, -, htest, hcall⟩ := lBlocks j hj
  refine cap_spec hp hdk V P (by omega) (by omega) htest B hbx hpc fun st1 B1 hbx1 h151 hpc1 ↦ ?_
  by_cases h0 : fieldOf m0.dmem (off a (24 * j)) 0 = 0
  · rw [ite_eq_left h0] at hpc1
    exact cont st1 (by rw [vecBuf, ite_eq_left h0, List.append_nil]; exact B1) hbx1 (hpc1.trans (hp.label l27))
  · rw [ite_eq_right h0, show k + (22 + 19 * j) + 3 = k + (25 + 19 * j) by omega] at hpc1
    have hvb : vecBuf m0.dmem 40 (off a (24 * j)) =
        [(bufOf m0.dmem (off a (24 * j)), 40 * fieldOf m0.dmem (off a (24 * j)) 0)] := ite_eq_right h0
    rw [hvb] at cont hbl
    refine free_spec hp hdk V P hfree hSf (tl := tl) (by omega) hcall B1 hbx1 (h151.trans h15) hbl hpc1
      fun st2 B2 hbx2 hpc2 ↦ cont st2 B2 hbx2 (by
        rwa [show k + (25 + 19 * j) + 2 = k + (27 + 19 * j) by omega] at hpc2)

/-- **A `Vec<Block>`** (`14 + 19 j` to `27 + 19 j`), the one at `24 j`: its heap blocks `b` given back. -/
theorem vec_spec (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S) (hj : j < 3) {n : Nat} (hS : 64 ≤ S)
    (hcallee : ∀ cs, coordsHeight cs ≤ n → CallSpec rt (S - 64) cs) {R : MachineState → Prop} {bs : List Block}
    {b tl : List Blk} (hR : BlocksVecR m0.dmem (off a (24 * j)) bs b)
        (hcap : fieldOf m0.dmem (off a (24 * j)) 0 < 2 ^ 63)
    (hh : blocksHeight bs ≤ n) (hbl : bl = d ++ (b ++ tl))
    (I : BlockAt rt S σ bl m0 mp a (bufOf m0.dmem (off a (24 * j))) d (bufOf m0.dmem (off a (24 * j))) bs.length st)
    (hpc : st.pc = Host.addrOf (k + (14 + 19 * j)))
    (cont : ∀ st', Tail cF rt S σ bl m0 mp (d ++ b) st' → st'.data.regs.get64 .rbx = a →
      st'.pc = Host.addrOf (k + (27 + 19 * j)) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨-, hle, kids, rfl, hB⟩ := hR
  have e0 : off (bufOf m0.dmem (off a (24 * j))) (40 * 0) = bufOf m0.dmem (off a (24 * j)) := by
    rw [Nat.mul_zero, off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine Eventually.bind (loop_spec hp hdk V P hj hcap hS hcallee (tl := tl)
    (buf := vecBuf m0.dmem 40 (off a (24 * j))) (fun h ↦ ite_eq_right h) bs 0 d kids st (by omega) hh
    (by rw [hbl, List.append_assoc]) (by rw [e0]; exact hB) (by rw [e0]; exact I) hpc) fun st1 h1 ↦ ?_
  obtain ⟨hpc1, B1, hbx1, h151⟩ := h1
  exact buffer_spec hp hdk V P hfree hSf hj (tl := tl) B1 hbx1 h151 (by rw [hbl]; simp only [List.append_assoc]) hpc1
    fun st2 B2 hbx2 hpc2 ↦ cont st2 (by rw [← List.append_assoc]; exact B2) hbx2 hpc2

/-- **The head of a `Vec<Block>`** at `o` in the layout, by the block at `c`. -/
theorem head_spec {R : MachineState → Prop} {c c' o : Nat} (ho8 : o + 24 ≤ 88) (hc : c + 6 ≤ lCode.length)
    (hc' : c' = c + 6)
    (hx : HChk c o)
    (B : Tail cF rt S σ bl m0 mp d st) (hbx : st.data.regs.get64 .rbx = a) {n : Nat}
    (hn : fieldOf m0.dmem (off a o) 2 = n) (hpc : st.pc = Host.addrOf (k + c))
    (cont : ∀ st', BlockAt rt S σ bl m0 mp a (bufOf m0.dmem (off a o)) d (bufOf m0.dmem (off a o)) n st' →
      st'.pc = Host.addrOf (k + c') → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have ho : (a, 88) ∈ [((a, 88) : Blk)] := List.mem_singleton_self _
  obtain ⟨S1, x1, hx1, rfl, hmem1, hsame1, h15, hdi, h13⟩ := hx
  have hm := match_o V P B (o := (a, 88)) hbx 0
  have l1 : (oEnv m0 st.data (a, 88) 0).load 1 (o + 8) 8 = bufOf m0.dmem (off a o) :=
    (load_o V P B ho (k := o + 8) (show o + 8 + 8 ≤ 88 by omega) 0).trans (field1 m0.dmem a o)
  have l2 : (oEnv m0 st.data (a, 88) 0).load 1 (o + 16) 8 = BitVec.ofNat 64 n :=
    (load_o V P B ho (k := o + 16) (show o + 16 + 8 ≤ 88 by omega) 0).trans
      ((field2 m0.dmem a o).trans (by rw [hn]))
  refine B.write V P hdk (seg_in hp hc (by decide)) hx1 (fun _ h ↦ by cases h)
    (oEnv_wf V (B.kept P) ho (Nat.succ_pos _) 0) hm rfl rfl (fun w hw ↦ by rw [hmem1] at hw; cases hw)
    (hsame1 .rsp (by simp)) hpc fun st1 B1 hm1 _ hpc1 ↦ ?_
  have e13 : st1.data.regs.get64 .r13 = BitVec.ofNat 64 (n + 1) := by
    rw [hm1.regs _ _ h13]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [l2, BitVec.ofNat_add n 1]
  exact cont st1 ⟨B1, (kept_of_same hm hm1 hsame1 (by simp)).trans hbx, (hm1.regs _ _ h15).trans l1,
    (hm1.regs _ _ hdi).trans l1, e13⟩ (hpc1.trans (by rw [seg_len hc, hc', Nat.add_assoc]))

/-- **`vec_spec` with its places as numbers.** -/
theorem vec_at (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S) (hj : j < 3) {n c c' o : Nat} (hc : c = 14 + 19 * j)
    (hc' : c' = 27 + 19 * j) (ho : o = 24 * j) (hS : 64 ≤ S)
    (hcallee : ∀ cs, coordsHeight cs ≤ n → CallSpec rt (S - 64) cs) {R : MachineState → Prop} {bs : List Block}
    {b tl : List Blk} (hR : BlocksVecR m0.dmem (off a o) bs b) (hcap : fieldOf m0.dmem (off a o) 0 < 2 ^ 63)
    (hh : blocksHeight bs ≤ n) (hbl : bl = d ++ (b ++ tl))
    (I : BlockAt rt S σ bl m0 mp a (bufOf m0.dmem (off a o)) d (bufOf m0.dmem (off a o)) bs.length st)
    (hpc : st.pc = Host.addrOf (k + c))
    (cont : ∀ st', Tail cF rt S σ bl m0 mp (d ++ b) st' → st'.data.regs.get64 .rbx = a →
      st'.pc = Host.addrOf (k + c') → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  subst hc hc' ho
  exact vec_spec hp hdk V P hfree hSf hj hS hcallee hR hcap hh hbl I hpc cont

/-- **The placements' buffer** (`65`): a tail call of `free`, or the return. -/
theorem finish_spec (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S) (B : Tail cF rt S σ bl m0 mp d st)
    (hbx : st.data.regs.get64 .rbx = a) (hbl : bl = d ++ vecBuf m0.dmem 24 (off a 72))
    (hpc : st.pc = Host.addrOf (k + 65)) : Eventually (step1 Host.exe) (Done cF rt S σ bl m0) st := by
  obtain ⟨hlen, -, l77, -, ⟨S1, x1, hx1, rfl, hmem1, hsame1⟩, hfr, hret⟩ := lEnds
  have ho : (a, 88) ∈ [((a, 88) : Blk)] := List.mem_singleton_self _
  have hm := match_o V P B (o := (a, 88)) hbx 0
  have hl : (oEnv m0 st.data (a, 88) 0).load 1 72 8 = BitVec.ofNat 64 (fieldOf m0.dmem (off a 72) 0) :=
    (load_o V P B ho (k := 72) (show 72 + 8 ≤ 88 by decide) 0).trans (field0 m0.dmem a 72)
  refine B.test hdk (seg_in hp (by omega) (by decide)) hx1 (oEnv_wf V (B.kept P) ho (Nat.succ_pos _) 0) hm rfl hmem1
    (hsame1 .rsp (by simp)) hpc fun st1 B1 hm1 _ hpc1 ↦ ?_
  have hbx1 : st1.data.regs.get64 .rbx = a := (kept_of_same hm hm1 hsame1 (by simp)).trans hbx
  rw [cz_eval hl (fieldOf_lt _ _ _)] at hpc1
  by_cases h0 : fieldOf m0.dmem (off a 72) 0 = 0
  · simp only [h0, decide_true, ↓reduceIte] at hpc1
    obtain ⟨S2, x2, hx2, rfl, hmem2, hrsp2, hsv2⟩ := hret
    have hd : d = bl := by rw [hbl, vecBuf, ite_eq_left h0, List.append_nil]
    rw [hd] at B1
    exact ret_done V P hdk B1 (rest := [(a, 88), (gotAddr "free", 8)]) (seg_in hp (by omega) (by decide)) hx2
      (oEnv_wf V (B1.kept P) ho (Nat.succ_pos _) 0) (match_o V P B1 (o := (a, 88)) hbx1 0) hmem2 hrsp2 hsv2 cover
      (hpc1.trans (hp.label l77))
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    rw [seg_len (by omega)] at hpc1
    obtain ⟨S2, x2, hx2, rfl, ⟨hmem2, hrsp2, hsv2⟩, hrdi2⟩ := hfr
    refine free_done V P hdk hSf hfree (b := (bufOf m0.dmem (off a 72), 24 * fieldOf m0.dmem (off a 72) 0))
      (by rw [hbl, vecBuf, ite_eq_right h0]) B1 (rest := [(a, 88), (gotAddr "free", 8)])
      (seg_in hp (by omega) (by decide)) hx2 (oEnv_wf V (B1.kept P) ho (Nat.succ_pos _) 0)
      (match_o V P B1 (o := (a, 88)) hbx1 0) hmem2 hrsp2 hsv2 cover hrdi2 ?_ hpc1
    exact (load_o V P B1 ho (k := 80) (show 80 + 8 ≤ 88 by decide) 0).trans (field1 m0.dmem a 72)

end

/-- **The prologue** (`0`). -/
theorem entry_spec (hp : Placed lCode k) (hdk : DfKept) (V : Pre cF rt S σ [(reg m0 .rdi, 88)] bl m0) {n : Nat}
    (hn : fieldOf m0.dmem (reg m0 .rdi) 2 = n) {R : MachineState → Prop}
    (cont : ∀ st, Pushed cF rt S σ m0 st.data → BlockAt rt S σ bl m0 st.data (reg m0 .rdi)
      (bufOf m0.dmem (reg m0 .rdi)) [] (bufOf m0.dmem (reg m0 .rdi)) n st → st.pc = Host.addrOf (k + 14) →
      Eventually (step1 Host.exe) R st) : Eventually (step1 Host.exe) R ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hlen, -, -, ⟨S1, x1, hx1, rfl, ⟨hfind, hwr, hrsp1⟩, hbx1, h151, hdi1, h131⟩, -⟩ := lEnds
  have ho : (reg m0 .rdi, 88) ∈ [((reg m0 .rdi, 88) : Blk)] := List.mem_singleton_self _
  have hk0 : Left σ bl [] m0 m0.dmem := Left.of_kept fun _ h ↦ h
  have hwf : (FE cF m0 m0 [(reg m0 .rdi, 88)] 0).WF :=
    wf1 ⟨V.frm_mapped (st := ⟨m0, 0⟩) hk0, V.frm_noWrap⟩
      (V.area_obj (st := ⟨m0, 0⟩) hk0 ho within_self (Nat.succ_pos _))
  have hm0 : Match (FE cF m0 m0 [(reg m0 .rdi, 88)] 0) (eS 88) m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨((frame_rsp (m := m0) (rest := [(reg m0 .rdi, 88)]) (cF.P + 8) 0).trans (BitVec.add_zero _)).symm,
        (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  have l8 : (FE cF m0 m0 [(reg m0 .rdi, 88)] 0).load 1 8 8 = bufOf m0.dmem (reg m0 .rdi) := load_rest (r := 0) rfl
  have l16 : (FE cF m0 m0 [(reg m0 .rdi, 88)] 0).load 1 16 8 = BitVec.ofNat 64 n := by
    rw [← hn]; exact load_rest (r := 0) rfl
  refine df_then hdk (exec_at (R := fun st ↦ Match (FE cF m0 m0 [(reg m0 .rdi, 88)] 0) S1 st.data ∧
      PcOk (FE cF m0 m0 [(reg m0 .rdi, 88)] 0) .fall (Host.addrOf (k + 0 + (seg lCode 0 14).length)) st)
    (seg_in hp (by omega) (by decide)) hx1 hwf (fun _ h ↦ by cases h) rfl hm0 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  have P := V.pushed hwf hm1 hfind hwr hrsp1
  refine cont st1 P ⟨⟨P.rsp, hdf1.trans V.df, ⟨σ, Frame.refl P.pre, rfl⟩, List.nil_prefix, HoleKept.refl _⟩,
    (hm1.regs _ _ hbx1).trans (BitVec.add_zero _), (hm1.regs _ _ h151).trans l8, (hm1.regs _ _ hdi1).trans l8, ?_⟩ ?_
  · rw [hm1.regs _ _ h131]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [l16, BitVec.ofNat_add n 1]
  · exact hpc1.trans (by rw [seg_len (by omega)])

/-- **What the drop reads of the `Vec<Block>` at `o`** in the layout: its blocks `bs`, with the heap blocks `b`. -/
structure VecAtR (d : DataMem) (a : BitVec 64) (n o : Nat) (bs : List Block) (b : List Blk) : Prop where
  rel : BlocksVecR d (off a o) bs b
  cap : fieldOf d (off a o) 0 < 2 ^ 63
  height : blocksHeight bs ≤ n

/-- **The third `Vec<Block>` and the placements**, from `46`. -/
theorem last_spec (hp : Placed lCode k) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S) {n : Nat} (hS : 64 ≤ S)
    (hcallee : ∀ cs, coordsHeight cs ≤ n → CallSpec rt (S - 64) cs) (V : Pre cF rt S σ [(a, 88)] bl m0)
    (P : Pushed cF rt S σ m0 mp) {bs : List Block} {b : List Blk} (h : VecAtR m0.dmem a n 48 bs b)
    (hbl : bl = d ++ (b ++ vecBuf m0.dmem 24 (off a 72))) (B : Tail cF rt S σ bl m0 mp d st)
    (hbx : st.data.regs.get64 .rbx = a) (hpc : st.pc = Host.addrOf (k + 46)) :
    Eventually (step1 Host.exe) (Done cF rt S σ bl m0) st := by
  have hlen := lEnds.1
  refine head_spec hp hdk V P (c := 46) (c' := 52) (o := 48) (by decide) (by omega) (by decide) lHead2 B hbx h.rel.1 hpc
    fun st5 I5 hpc5 ↦ ?_
  refine vec_at hp hdk V P hfree hSf (j := 2) (by decide) (c := 52) (c' := 65) (o := 48) (by decide) (by decide)
    (by decide) hS hcallee h.rel h.cap h.height (tl := vecBuf m0.dmem 24 (off a 72)) hbl I5 hpc5
    fun st6 B6 hbx6 hpc6 ↦ ?_
  exact finish_spec hp hdk V P hfree hSf B6 hbx6 (by rw [hbl, List.append_assoc]) hpc6

/-- **The second `Vec<Block>`**, from `27`, and the rest. -/
theorem mid_spec (hp : Placed lCode k) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S) {n : Nat} (hS : 64 ≤ S)
    (hcallee : ∀ cs, coordsHeight cs ≤ n → CallSpec rt (S - 64) cs) (V : Pre cF rt S σ [(a, 88)] bl m0)
    (P : Pushed cF rt S σ m0 mp) {bs1 bs2 : List Block} {b1 b2 : List Blk} (h1 : VecAtR m0.dmem a n 24 bs1 b1)
    (h2 : VecAtR m0.dmem a n 48 bs2 b2) (hbl : bl = d ++ (b1 ++ (b2 ++ vecBuf m0.dmem 24 (off a 72))))
    (B : Tail cF rt S σ bl m0 mp d st) (hbx : st.data.regs.get64 .rbx = a) (hpc : st.pc = Host.addrOf (k + 27)) :
    Eventually (step1 Host.exe) (Done cF rt S σ bl m0) st := by
  have hlen := lEnds.1
  refine head_spec hp hdk V P (c := 27) (c' := 33) (o := 24) (by decide) (by omega) (by decide) lHead1 B hbx h1.rel.1
    hpc fun st3 I3 hpc3 ↦ ?_
  refine vec_at hp hdk V P hfree hSf (j := 1) (by decide) (c := 33) (c' := 46) (o := 24) (by decide) (by decide)
    (by decide) hS hcallee h1.rel h1.cap h1.height (tl := b2 ++ vecBuf m0.dmem 24 (off a 72)) hbl I3 hpc3
    fun st4 B4 hbx4 hpc4 ↦ ?_
  exact last_spec hp hdk hfree hSf hS hcallee V P h2 (by rw [hbl, List.append_assoc]) B4 hbx4 hpc4

/-- **The first `Vec<Block>`**, from `14`, and the rest. -/
theorem first_spec (hp : Placed lCode k) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S) {n : Nat} (hS : 64 ≤ S)
    (hcallee : ∀ cs, coordsHeight cs ≤ n → CallSpec rt (S - 64) cs) (V : Pre cF rt S σ [(a, 88)] bl m0)
    (P : Pushed cF rt S σ m0 mp) {bs0 bs1 bs2 : List Block} {b0 b1 b2 : List Blk} (h0 : VecAtR m0.dmem a n 0 bs0 b0)
    (h1 : VecAtR m0.dmem a n 24 bs1 b1) (h2 : VecAtR m0.dmem a n 48 bs2 b2)
    (hbl : bl = [] ++ (b0 ++ (b1 ++ (b2 ++ vecBuf m0.dmem 24 (off a 72)))))
    (I : BlockAt rt S σ bl m0 mp a (bufOf m0.dmem (off a 0)) [] (bufOf m0.dmem (off a 0)) bs0.length st)
    (hpc : st.pc = Host.addrOf (k + 14)) : Eventually (step1 Host.exe) (Done cF rt S σ bl m0) st :=
  vec_at hp hdk V P hfree hSf (j := 0) (by decide) (c := 14) (c' := 27) (o := 0) (by decide) (by decide) (by decide) hS
    hcallee h0.rel h0.cap h0.height (d := []) (tl := b1 ++ (b2 ++ vecBuf m0.dmem 24 (off a 72))) hbl I hpc
    fun _ B2 hbx2 hpc2 ↦ mid_spec hp hdk hfree hSf hS hcallee V P h1 h2 (by rw [hbl, List.append_assoc]) B2 hbx2 hpc2

/-- **The drop's run**, on a layout as it reads it. -/
theorem run_spec (hp : Placed lCode k) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S) {n : Nat} (hS : 64 ≤ S)
    (hcallee : ∀ cs, coordsHeight cs ≤ n → CallSpec rt (S - 64) cs) (V : Pre cF rt S σ [(reg m0 .rdi, 88)] bl m0)
    {bs0 bs1 bs2 : List Block} {b0 b1 b2 : List Blk} (h0 : VecAtR m0.dmem (reg m0 .rdi) n 0 bs0 b0)
    (h1 : VecAtR m0.dmem (reg m0 .rdi) n 24 bs1 b1) (h2 : VecAtR m0.dmem (reg m0 .rdi) n 48 bs2 b2)
    (hbl : bl = b0 ++ b1 ++ b2 ++ vecBuf m0.dmem 24 (off (reg m0 .rdi) 72)) :
    Eventually (step1 Host.exe) (Done cF rt S σ bl m0) ⟨m0, Host.addrOf k⟩ := by
  have hbl' : bl = [] ++ (b0 ++ (b1 ++ (b2 ++ vecBuf m0.dmem 24 (off (reg m0 .rdi) 72)))) := by
    rw [List.nil_append, ← List.append_assoc, ← List.append_assoc]; exact hbl
  have e0 := off_nil (reg m0 .rdi)
  have hn := h0.rel.1
  have hI := fun (st : MachineState) (P : Pushed cF rt S σ m0 st.data) ↦
    first_spec (st := st) hp hdk hfree hSf hS hcallee V P h0 h1 h2 hbl'
  rw [e0] at hn hI
  exact entry_spec hp hdk V hn hI

end

end Whole

@[expose] public section

/-- **The contract of `drop_glue::<Layout>`** for layouts of height at most `n`, with `S` bytes below its frame for its
calls: the `Layout` at RDI is the model's `L`, its heap blocks are given back (`Shim.Drop.Post`), the hole is left
alone. -/
def LayoutDropSpec [Host] (rt : Runtime) (S n : Nat) : Prop :=
  ∀ (L : LayoutRs) (σ : RtState), layoutHeight L ≤ n →
    Spec (Kraken.label! ProverX64V3Clmul.Witness.LayoutLayoutLayout.entryLabel)
      (fun m ↦ Pre cF rt S σ [(reg m .rdi, 88)] (layoutBlocks L m.dmem (reg m .rdi)) m ∧ LayoutAt m.dmem (reg m .rdi) L)
      (fun m m' ↦ Post cF rt S σ (layoutBlocks L m.dmem (reg m .rdi)) m m' ∧ HoleKept m m')

end

public section
variable [Host] {k k2 : Nat} {rt : Runtime} {S Sf n : Nat}

omit [Host] in
/-- The capacity of a `Vec` in memory is below `2^63`. -/
theorem cap_lt {d : DataMem} {v p : BitVec 64} {n : Nat} (h : ProverAsm.Statement.Commit.VecAt d v p n) :
    fieldOf d v 0 < 2 ^ 63 := by
  obtain ⟨cap, h0, -, -, -, hc, -⟩ := h
  rw [fieldOf, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
    ProverX64V3Clmul.Shim.Drop.Trace.wordOf_of_usizeAt h0]
  exact hc

/-- **`drop_glue::<Layout>` meets its contract**, from `free`'s with `Sf` bytes of stack. -/
theorem layoutDrop_spec (hp : Placed lCode k) (hp2 : Placed cCode k2) (hdk : DfKept) (hfree : FreeSpec rt Sf)
    (hS : Sf + 64 * n + 64 ≤ S) : LayoutDropSpec rt S n := by
  intro L σ hh m0 ⟨V, hL⟩
  have hl : Kraken.label! ProverX64V3Clmul.Witness.LayoutLayoutLayout.entryLabel = Host.addrOf k :=
    hp.label (j := 0) lEnds.2.1
  rw [hl]
  obtain ⟨h1, h2, h3, -⟩ := hL
  unfold layoutHeight at hh
  have e0 := Whole.off_nil (reg m0 .rdi)
  have hD : Eventually (step1 Host.exe) (Done cF rt S σ (layoutBlocks L m0.dmem (reg m0 .rdi)) m0)
      ⟨m0, Host.addrOf k⟩ :=
    Whole.run_spec hp hdk hfree (by omega) (n := n) (by omega)
      (fun cs hc ↦ coordsDrop_done hp2 hdk hfree n cs hc (S - 64) (by omega)) V
      (by rw [← e0] at h1; exact ⟨blocksVecR_of h1, cap_lt h1.choose_spec.1, by omega⟩)
      ⟨blocksVecR_of h2, cap_lt h2.choose_spec.1, by omega⟩ ⟨blocksVecR_of h3, cap_lt h3.choose_spec.1, by omega⟩
      (by unfold layoutBlocks; rw [e0])
  exact hD.mono fun st hd ↦ ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2⟩

end

#guard_axioms layoutDrop_spec

end ProverX64V3Clmul.DropGlue.Layout
