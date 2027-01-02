module

public import ProverAsm.Bus.X64.Table.Prove.Evals.State
public import ProverAsm.Bus.X64.BodyKit.Libc
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.BodyKit.InTask
import ProverAsm.Bus.X64.Table.Prove.Evals.Walks
import all ProverAsm.Bus.X64.Table.Prove.Evals.Walks
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# The values of a table's columns: the buffer (5090 to 5135)

`head`: from the head of the loop over the claims, the buffer of the values is there and the job's words are written, at the store that sets `IN_TASK`; or the buffer was refused. The table's height, its number
of columns and `IN_TASK` exclude the three panics.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Evals

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

/-- The test `above`. -/
theorem above {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (!(CmpOp.ult.apply .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) && !(CmpOp.eq.apply .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b))) = decide (b < a) := by
  rw [ult64, eq64, ofNat_word ha, ofNat_word hb, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ⟨by omega, fun e ↦ ?_⟩⟩
  · rcases Nat.lt_or_ge b a with h | h
    · exact h
    · exact absurd (by rw [show a = b by omega]) h2
  · have := congrArg BitVec.toNat e
    rw [ofNat_word ha, ofNat_word hb] at this
    omega

/-- The bytes of `n` values, as the code computes them. -/
theorem bytes24 (n : Nat) :
    BinOp.add.apply .W64 (BinOp.mul.apply .W64 (BitVec.ofNat 64 n) 8#64) (BinOp.mul.apply .W64 (BinOp.mul.apply .W64 (BitVec.ofNat 64 n) 8#64) 2#64) = BitVec.ofNat 64 (24 * n) := by
  rw [add64, mul64, mul64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem malloc_site : ((callsIn tableCode 0 tableCode.length).contains (5112, some "malloc@GOTPCREL")) = true := by set_option maxRecDepth 100000 in decide +kernel

/-- **`malloc` at 5112 was refused.** -/
theorem evals_refused [Host] {k : Nat} {s0 st : MachineState} (hx : RefusedExit st) (ha : AnsweredVia s0 "malloc" (Host.addrOf (k + 5113)) (· = 0) (fun _ _ ↦ True) st) : TableRefused k s0 st :=
  refused_of malloc_site rfl hx ha

/-- **From the head of the loop to the store that sets `IN_TASK`.** -/
public theorem head [Host] {c : TCall} {k i Sr : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {res : BitVec 64} {cb : List ClaimBufs} {sp : Sponge} {bytes : List UInt8}
    {pv : VecHdr} (he : Entry c) (hp : Placed tableCode k) (hmal : MallocSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) :
    Stretch k 5090 (ClaimCut c i σ' lines P d res cb sp bytes pv)
      (At k 5135 fun m ↦ ∃ σ'' evp, Mid c i σ'' lines P d res cb evp sp bytes pv m ∧ Regs c i P evp m ∧ reg m .rax = c.tb + addrOf inTaskDtpoffLabel) := by
  intro m h
  have H : HomeC c := he.home (by omega)
  have hF := h.finals
  have hi := h.lt
  have k0 := hF.body.keptC H
  obtain ⟨_, _, hdr⟩ := sentAt_driver h.run
  obtain ⟨h6, hl⟩ := he.sizes le_rfl hdr
  have hn := he.small
  obtain ⟨n0, n1, htau, -⟩ := Entry.inp_sizes he hi
  obtain ⟨e1, e2⟩ := Entry.final_table he hi h.run
  have hsm : "malloc" ∈ runtimeSyms := by decide +kernel
  have z0 : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
  -- The table's record.
  have hT : TableAt m.dmem (off P.tables (tableBytes * i)) (P.bufs.getD i default) (sliceOf c i) (rowsAt c.a c.a.n) (d.tables.getD i default) := by
    have := hF.tables.2 i (by omega)
    rwa [show d.tables[i]'(by omega) = d.tables.getD i default by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl] at this
  have hcl : (d.tables.getD i default).cols.length = ncols c i := by rw [e2, List.length_map]
  have hbt : (P.tables, 6 * tableBytes) ∈ P.blocks c.a.n ++ claimBlocks res cb ++ pv.block 1 := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (.head _)))
  have hrec : Seen c.S c.m0 m.dmem (off P.tables (tableBytes * i), 224) := (own_seen H k0 hbt).part (o := tableBytes * i) (k := 224) (by simp only [tableBytes]; omega) (by decide)
  let X : BitVec 64 := BitVec.ofNat 64 (ncols c i)
  let it : BitVec 64 := c.tb + addrOf inTaskDtpoffLabel
  have hrs1 : headT.regions (gh c [off P.tables (tableBytes * i), gotAddr "malloc", BitVec.ofNat 64 i, P.tables, BitVec.ofNat 64 c.a.n, P.chi, BitVec.ofNat 64 (inp c i).tau, X, sliceOf c i]) =
    frameReg c.m0 :: [(off P.tables (tableBytes * i), 224), (gotAddr "malloc", 8)] := rfl
  have rec8 := fun {o v : Nat} (hw : UsizeAt m.dmem (off (off P.tables (tableBytes * i)) o) v) ↦ ByteWord.ofNat (ProverAsm.Bus.X64.wordAt_of_usizeAt hw)
  have u1 : UsizeAt m.dmem (off (off P.tables (tableBytes * i)) 192) (inp c i).tau := e1 ▸ hT.tau
  have u2 : UsizeAt m.dmem (off (off P.tables (tableBytes * i)) 184) (ncols c i) := hcl ▸ hT.cols.2
  have idx : P.tables + BitVec.ofNat 64 i * 224#64 = off P.tables (tableBytes * i) := by
    rw [off, show (224#64 : BitVec 64) = BitVec.ofNat 64 224 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]
  refine table_walk (st := ⟨m, _⟩) H k0 hF.body.rbp hp wHead hrs1 ⟨hrec, got_seen H k0 hsm, trivial⟩ ⟨⟨.inl (by decide), trivial⟩, trivial, trivial⟩ rfl rfl ⟨h.r13, h.r15, h.rbx, trivial⟩
    ⟨frame_in H hrs1 (.of hF.words1.chi.1 rfl), frame_in H hrs1 (.ofNat hF.words1.limit), rec8 (o := 192) u1, rec8 (o := 184) u2, ?_, ?_, trivial⟩ ⟨rfl, trivial⟩ ⟨?_, ?_, trivial⟩
    (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, trivial, trivial, rfl, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, ⟨8, [(704, 736), (576, 584), (256, 264)], depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩,
      ⟨8, [(704, 736), (576, 584), (256, 264)], depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩,
      ⟨0, [(704, 736), (576, 584), (256, 264)], depth c.m0 + 8, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, trivial⟩
  · have := rec8 (o := 176) hT.cols.1
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  · show ByteWord m.dmem (gotAddr "malloc" + BitVec.ofNat 64 0) 8 (Kraken.Labels.label! "malloc").toBitVec
    rw [z0]
    exact got_label k0 hsm
  · show BinOp.add.apply .W64 P.tables (BinOp.mul.apply .W64 (BitVec.ofNat 64 i) 224#64) = off P.tables (tableBytes * i) + BitVec.ofInt 64 0
    rw [add64, mul64, idx, add_ofInt_zero]
  · show BinOp.add.apply .W64 (BinOp.mul.apply .W64 (BitVec.ofNat 64 i) 224#64) P.tables = off P.tables (tableBytes * i) + BitVec.ofInt 64 0
    rw [add64, mul64, BitVec.add_comm, idx, add_ofInt_zero]
  -- The height is at most the number of rounds.
  · have h := hl1.2.1.1
    change (!(CmpOp.ult.apply .W64 (BitVec.ofNat 64 (inp c i).tau) (BitVec.ofNat 64 c.a.n)) && !(CmpOp.eq.apply .W64 (BitVec.ofNat 64 (inp c i).tau) (BitVec.ofNat 64 c.a.n))) = true at h
    rw [above (by omega) (by omega)] at h
    exact absurd (of_decide_eq_true h) (by omega)
  -- The values' bytes are few.
  · have h := hl1.2.1.1
    change (!(CmpOp.ult.apply .W64 X (BitVec.ofNat 64 384307168202282325)) && !(CmpOp.eq.apply .W64 X (BitVec.ofNat 64 384307168202282325))) = true at h
    rw [above (by omega) (by decide)] at h
    exact absurd (of_decide_eq_true h) (by omega)
  -- There is a column.
  · have h := hl1.2.1.1
    change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BinOp.add.apply .W64 (BinOp.mul.apply .W64 X 8#64) (BinOp.mul.apply .W64 (BinOp.mul.apply .W64 X 8#64) 2#64))
      (BinOp.add.apply .W64 (BinOp.mul.apply .W64 X 8#64) (BinOp.mul.apply .W64 (BinOp.mul.apply .W64 X 8#64) 2#64))) (BitVec.ofNat 64 0) = true at h
    rw [bytes24 _, zero64] at h
    have := congrArg BitVec.toNat (of_decide_eq_true h)
    rw [ofNat_word (by omega)] at this
    exact absurd this (by show ¬ 24 * ncols c i = 0; omega)
  have rg1 := fun {q v} (hx : wHead.S3.reg q = some v) ↦ tmpl_reg hl1 hx
  have tw1 := fun {o v} (hx : hasWord headT wHead.S3 0 (o + 8) v = true) ↦ tmpl_word H hrs1 hl1 (o := o) (v := v) hx
  have tn1 := fun {o n v} (hx : hasWord headT wHead.S3 0 (o + 8) v = true) (hv : v.eval _ = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) ↦ (by have := tw1 hx; rwa [hv, ofNat_word hn] at this : FW c st1.data o n)
  have hdi : reg st1.data .rdi = BitVec.ofNat 64 (24 * ncols c i) :=
    (rg1 (v := .bin .add .W64 (.bin .mul .W64 (.var 26) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 26) (.lit 8)) (.lit 2))) (by decide +kernel)).trans (bytes24 _)
  have h12 : reg st1.data .r12 = BitVec.ofNat 64 (24 * ncols c i) :=
    (rg1 (v := .bin .add .W64 (.bin .mul .W64 (.var 26) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 26) (.lit 8)) (.lit 2))) (by decide +kernel)).trans (bytes24 _)
  refine malloc_step (n := 24 * ncols c i) H hmal hSr k1 hl1.2.2.1 (by rw [hdi, ofNat_word (by omega)]) (by omega) r1 fun st2 σ2 own2 hown k2 a2 ↦ ?_
  have s2 : Stay c [] (P.blocks c.a.n ++ claimBlocks res cb ++ pv.block 1) st1.data st2.data := .after a2
  have hpc2 : st2.pc = Host.addrOf (k + 5113) := a2.pc.trans hl1.2.2.2
  have s12 := s1.trans s2 fun _ h ↦ h
  have w2 : WordsC c res st2.data := h.words.stay s12
  have hwn : FW c st1.data 256 (ncols c i) := tn1 (o := 256) (v := .var 26) (by decide +kernel) rfl (by omega)
  have hi2 : (st2.data.dmem.get? it).isSome := by rw [show st2.data.dmem.get? it = some 0 from k2.task_some]; rfl
  have hrs2 : bufT.regions (gh c [it, reg st2.data .rax, BitVec.ofNat 64 i, P.tables, BitVec.ofNat 64 c.a.n, BitVec.ofNat 64 (24 * ncols c i), 0, X]) = frameReg c.m0 :: [(it, 1)] := rfl
  have hit : ∀ q, InRange it 1 q → q = it := fun q hq ↦ by
    have := (eq_add_off (a := it) (q := q)).symm
    have h0 : (q - it).toNat = 0 := by have : (q - it).toNat < 1 := hq; omega
    rwa [h0, z0] at this
  refine table_walk H k2 (s12.rbp.trans hF.body.rbp) hp wBuf hrs2
    ⟨⟨Nat.one_pos, by unfold NoWrap; have := it.isLt; simp only; omega, fun j hj ↦ by obtain rfl : j = 0 := (by simp only at hj; omega); rw [z0]; exact hi2, fun q hq hx ↦ H.taskOff.1 (by rw [hit q hq] at hx; exact hx)⟩, trivial⟩ ⟨trivial, trivial⟩ hpc2 rfl
    ⟨(a2.regs .r13 rfl).trans (rg1 (v := .var 21) (by decide +kernel)), (a2.regs .r15 rfl).trans (rg1 (v := .var 22) (by decide +kernel)), (a2.regs .rbx rfl).trans (rg1 (v := .var 23) (by decide +kernel)),
      (a2.regs .r12 rfl).trans h12, rfl, trivial⟩
    ⟨frame_in H hrs2 (.ofNat (s2.word (os := [256]) (by decide) (by decide) hwn)), frame_in H hrs2 (.of w2.inTask ?_), ?_, trivial⟩ trivial trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩, ⟨8, [(160, 168), (640, 648), (1536, 1552), (1488, 1496), (96, 104)], depth c.m0, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩, trivial⟩
  · show (it + BitVec.ofInt 64 0).toNat = _
    rw [add_ofInt_zero]
  · intro j hj
    obtain rfl : j = 0 := by simp only at hj; omega
    show st2.data.dmem.get? (it + BitVec.ofNat 64 0 + BitVec.ofNat 64 0) = some _
    rw [z0, z0, k2.task_some]
    exact congrArg some (show (0 : UInt8) = Sym.byteOf 0#64 0 by decide)
  -- The buffer was refused.
  · have hax : reg st2.data .rax = 0 := by
      have h := hl3.2.1.1
      change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0) = true at h
      rw [zero64] at h
      exact of_decide_eq_true h
    refine table_walk (vs := [0, 0, 0, 0, 0, reg st3.data .r12]) H k3 (s3.rbp.trans (s12.rbp.trans hF.body.rbp)) hp wNull (rs := []) rfl trivial trivial hl3.2.2 rfl ⟨rfl, trivial⟩ trivial trivial trivial
      (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨rfl, trivial⟩ r3 ⟨⟨0, [], depth c.m0 + 8, by decide +kernel, by omega, fun st4 hl4 r4 k4 s4 ↦ .done _ (.inr ?_)⟩, trivial⟩
    have hx : RefusedExit st4 := refused_raw hl4.2.2.1 (by
      rw [show reg st4.data .rdi = BitVec.ofNat 64 8 from tmpl_reg hl4 (show wNull.S0.reg .rdi = some (.lit 8) by decide +kernel)]
      decide) (hown.resolve_right fun h ↦ h.1 hax).2.2
    exact evals_refused hx (hl1.2.2.2 ▸ a2.answered (· = 0) hax st4 r4)
  obtain ⟨hax, rfl, -⟩ | ⟨hax, hal, rfl⟩ := hown
  · have h := hl3.2.1.1
    change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0) = false at h
    rw [zero64] at h
    exact absurd hax (of_decide_eq_false h)
  generalize hq : reg st2.data .rax = evp at *
  have rg3 := fun {q v} (hx : wBuf.S1.reg q = some v) ↦ tmpl_reg hl3 hx
  have tw3 := fun {o v} (hx : hasWord bufT wBuf.S1 0 (o + 8) v = true) ↦ tmpl_word H hrs2 hl3 (o := o) (v := v) hx
  have tn3 := fun {o n v} (hx : hasWord bufT wBuf.S1 0 (o + 8) v = true) (hv : v.eval _ = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) ↦ (by have := tw3 hx; rwa [hv, ofNat_word hn] at this : FW c st3.data o n)
  have ptr3 := fun {o o' : Nat} (hx : hasWord bufT wBuf.S1 0 (o + 8) (.ptr 0 ((o' + 8 : Nat) : Int)) = true) ↦ (frame_ptr H hrs2 (st := st2) (k := k) o' ▸ tw3 hx : WordAt st3.data.dmem (gf c.m0 o) 8 (gf c.m0 o').toNat)
  have s3' := s3.sub (bs' := P.blocks c.a.n ++ claimBlocks res cb ++ pv.block 1) fun _ h ↦ List.mem_cons_of_mem _ h
  have s := s12.trans s3' fun _ h ↦ h
  have hpm : (P.blocks c.a.n ++ evalBlocks res cb (evp, ncols c i) ++ pv.block 1).Perm ((evp, 24 * ncols c i) :: (P.blocks c.a.n ++ claimBlocks res cb ++ pv.block 1)) := by
    simp only [evalBlocks, List.append_assoc]
    rw [← List.append_assoc, ← List.append_assoc (P.blocks c.a.n) (claimBlocks res cb) (pv.block 1)]
    exact List.perm_middle
  have hB := hF.body.stay he H s (k3.perm hpm) fun _ hb ↦ List.mem_append_right _ hb
  have s23 := s2.trans s3' fun _ h ↦ h
  have t1 : FW c st1.data 576 (inp c i).tau := tn1 (o := 576) (v := .var 25) (by decide +kernel) rfl (by omega)
  have t2 : FW c st1.data 728 (inp c i).tau := tn1 (o := 728) (v := .var 25) (by decide +kernel) rfl (by omega)
  have t3 : FW c st1.data 712 (ncols c i) := tn1 (o := 712) (v := .var 26) (by decide +kernel) rfl (by omega)
  have t4 : FW c st3.data 160 (ncols c i) := tn3 (o := 160) (v := .var 26) (by decide +kernel) rfl (by omega)
  have w13 := fun {o v : Nat} (ho : o ∈ [256, 576, 704, 712, 720, 728]) (hw : FW c st1.data o v) ↦ s23.word (os := [256, 576, 704, 712, 720, 728]) (by decide) ho hw
  refine .done _ (.inl ⟨hl3.2.2, σ2, evp, ⟨hi, h.count, h.run, hF.stay hB s h6.le hl.le fun _ hb ↦ List.mem_append_left _ (List.mem_append_left _ hb), h.words.stay s, ?_, ⟨?_, t4⟩, w13 (by decide) hwn, w13 (by decide) t1,
    hal 3 (by decide) (by omega), ⟨ptr3 (by decide +kernel), ptr3 (by decide +kernel), ptr3 (by decide +kernel), ?_⟩, ⟨w13 (by decide) (tw1 (v := .var 27) (by decide +kernel)), w13 (by decide) t3,
      w13 (by decide) (tw1 (v := .var 24) (by decide +kernel)), w13 (by decide) t2⟩⟩,
    ⟨rg3 (v := .var 21) (by decide +kernel), rg3 (v := .var 22) (by decide +kernel), rg3 (v := .var 23) (by decide +kernel), rg3 (v := .var 24) (by decide +kernel), rg3 (v := .var 20) (by decide +kernel)⟩, ?_⟩)
  · refine claims_keep h.claims (fun j hj ↦ ?_) fun b hx ↦ s.blocks.same (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ hx))) le_rfl
    have hct := h.count
    exact (s.blocks.same (b := (res, 6 * claimsBytes)) (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)) le_rfl).part (claimsBytes * j) claimsBytes (by simp only [claimsBytes]; omega)
  · exact tw3 (v := .var 20) (by decide +kernel)
  · exact tw3 (v := .var 20) (by decide +kernel)
  · refine (rg3 (v := .ptr 1 0) (by decide +kernel)).trans ?_
    show it + BitVec.ofInt 64 0 = it
    rw [add_ofInt_zero]

#guard_axioms head

end ProverAsm.Bus.X64.Table.Prove.Evals
