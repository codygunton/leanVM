module

public import ProverAsm.Bus.X64.Table.Prove.Sizes
public import ProverAsm.Bus.X64.Table.Prove.Step
public import ProverAsm.Bus.X64.BodyKit.Libc
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.Table.Prove.Final.Walks
import all ProverAsm.Bus.X64.Table.Prove.Final.Walks
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Model.Gkr.Products.Rounds
import ProverAsm.Heavy

/-!
# After the rounds (5066 to 5090)

`final`: from the end of the rounds to the head of the loop over the claims, with no claim built, or the allocation of the claims' buffer was refused.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Final

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

/-- No value is sent yet. -/
theorem sent_zero {a : TableArgs} {sp sp' : Sponge} {d : Driver} {bytes : List UInt8} (h : transcriptRun (driverAt a a.n) sp = some (d, sp', bytes)) : transcriptRun (sentAt a 0 0) sp = some (d, sp', bytes) := by
  rw [sentAt, transcriptRun_bind, h]
  simp [transcriptRun, Script.sendList]

/-- **From the end of the rounds to the loop over the claims.** -/
public theorem final [Host] {c : TCall} {k Sr : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr} (he : Entry c)
    (hp : Placed tableCode k) (hmal : MallocSpec c.rt Sr) (htls : TlsGetAddrSpec c.rt Sr c.tb) (hplt : PltJmp "__tls_get_addr") (hSr : Sr + 3840 + 112 ≤ c.S) :
    Stretch k 5066 (FinalCut c σ' lines P d sp bytes pv) (At k 5090 fun m ↦ ∃ σ'' res, ClaimCut c 0 σ'' lines P d res [] sp bytes pv m) := by
  intro m h
  have H : HomeC c := he.home (by omega)
  have hF := h.finals
  have k0 := hF.body.keptC H
  obtain ⟨h6, hl⟩ := he.sizes le_rfl h.run
  have hsy : "malloc" ∈ runtimeSyms := by decide +kernel
  let N : BitVec 64 := BitVec.ofNat 64 c.a.n
  have hrs1 : finalT.regions (gh c [N, P.tables, gotAddr "malloc"]) = frameReg c.m0 :: [(gotAddr "malloc", 8)] := rfl
  refine table_walk (st := ⟨m, _⟩) H k0 hF.body.rbp hp wFinal hrs1 ⟨got_seen H k0 hsy, trivial⟩ ⟨trivial, trivial⟩ rfl rfl ⟨h.rbx, trivial⟩
    ⟨frame_in H hrs1 (.ofNat hF.words1.tables.2.2), frame_in H hrs1 (.of hF.words1.tables.2.1 rfl), ?_, trivial⟩ ⟨rfl, trivial⟩ trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨rfl, trivial⟩ (Reaches.refl _)
    ⟨⟨0, [(352, 360)], depth c.m0 + 8, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, trivial⟩
  · show ByteWord m.dmem (gotAddr "malloc" + BitVec.ofNat 64 0) 8 (Kraken.Labels.label! "malloc").toBitVec
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact got_label k0 hsy
  have rg1 := fun {q v} (hx : wFinal.S0.reg q = some v) ↦ tmpl_reg hl1 hx
  have six1 : FW c st1.data 352 6 := tmpl_word H hrs1 hl1 (o := 352) (v := .lit 6) (by decide +kernel)
  have hdi : (reg st1.data .rdi).toNat = 288 := congrArg BitVec.toNat (rg1 (q := .rdi) (v := .lit 288) (by decide +kernel))
  refine malloc_step H hmal hSr k1 hl1.2.2.1 hdi (by decide) r1 fun st2 σ2 own2 hown k2 a2 ↦ ?_
  have s2 : Stay c [] (P.blocks c.a.n ++ [] ++ pv.block 1) st1.data st2.data := .after a2
  have s12 := s1.trans s2 fun _ h ↦ h
  have hpc2 : st2.pc = Host.addrOf (k + 5078) := a2.pc.trans hl1.2.2.2
  have hrs2 : bufT.regions (gh c [N, P.tables, reg st2.data .rax]) = frameReg c.m0 :: [] := rfl
  refine table_walk H k2 (s12.rbp.trans hF.body.rbp) hp wBuf hrs2 trivial trivial hpc2 rfl
    ⟨(a2.regs .rbx rfl).trans (rg1 (v := .var 19) (by decide +kernel)), (a2.regs .r15 rfl).trans (rg1 (v := .var 20) (by decide +kernel)), rfl, (a2.regs .r14 rfl).trans (rg1 (v := .lit 288) (by decide +kernel)), trivial⟩
    trivial trivial trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, rfl, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [(224, 232)], depth c.m0, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩, ⟨0, [(224, 232)], depth c.m0 + 8, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩, trivial⟩
  -- The buffer was refused.
  · have h0 : reg st2.data .rax = 0 := by
      have h := hl3.2.1.1
      change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0) = true at h
      rw [zero64] at h
      exact of_decide_eq_true h
    refine table_walk (vs := []) H k3 (s3.rbp.trans (s12.rbp.trans hF.body.rbp)) hp wNull (rs := []) rfl trivial trivial hl3.2.2 rfl trivial trivial trivial trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl
      ⟨rfl, trivial⟩ r3 ⟨⟨0, [], depth c.m0 + 8, by decide +kernel, by omega, fun st4 hl4 r4 k4 s4 ↦ .done _ (.inr ?_)⟩, trivial⟩
    have hx : RefusedExit st4 := refused_raw hl4.2.2.1 (by
      rw [show reg st4.data .rdi = BitVec.ofNat 64 8 from tmpl_reg hl4 (show wNull.S0.reg .rdi = some (.lit 8) by decide +kernel)]
      decide) ((hown.resolve_right fun h ↦ h.1 h0).2.2)
    exact refused_malloc (i := 5077) (by decide) hx (hl1.2.2.2 ▸ a2.answered (· = 0) h0 st4 r4)
  obtain ⟨h0, rfl, -⟩ | ⟨-, hal, rfl⟩ := hown
  · have h := hl3.2.1.1
    change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0) = false at h
    rw [zero64] at h
    exact absurd h0 (of_decide_eq_false h)
  have s123 := s12.trans (s3.sub (bs' := P.blocks c.a.n ++ [] ++ pv.block 1) fun _ h ↦ List.mem_cons_of_mem _ h) fun _ h ↦ h
  have rg3 := fun {q v} (hx : wBuf.S1.reg q = some v) ↦ tmpl_reg hl3 hx
  have res3 : FW c st3.data 224 (reg st2.data .rax).toNat := tmpl_word H hrs2 hl3 (o := 224) (v := .var 21) (by decide +kernel)
  -- The thread's block.
  have hdi3 : reg st3.data .rdi = addrOf inTaskTlsIndexLabel := rg3 (v := .label inTaskTlsIndexLabel) (by decide +kernel)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ht, -, -⟩ := he.pre
  have hti : TlsIndexAt st3.data.dmem (reg st3.data .rdi) := hdi3 ▸ he.ro.tlsIndexAt H k3
    (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (.head _))))) ht
  refine tls_step H htls hplt hSr k3 hl3.2.2.1 hti (Reaches.refl _) fun st4 σ4 hax k4 a4 ↦ ?_
  have s4 : Stay c [] _ st3.data st4.data := (Stay.after (c := c) a4 :)
  have s1234 := s123.trans (s4.sub (bs' := P.blocks c.a.n ++ [] ++ pv.block 1) fun _ h ↦ List.mem_cons_of_mem _ h) fun _ h ↦ h
  have hpc4 : st4.pc = Host.addrOf (k + 5083) := a4.pc.trans hl3.2.2.2
  have hrs4 : tlsT.regions (gh c [N, P.tables, c.tb, reg c.m0 .r8, reg st2.data .rax]) = frameReg c.m0 :: [] := rfl
  have w4 : Words0 c st4.data := hF.words0.stay s1234
  have res4 := s4.word (os := [224]) (by decide) (by decide) res3
  refine table_walk H k4 (s1234.rbp.trans hF.body.rbp) hp wTls hrs4 trivial trivial hpc4 rfl
    ⟨(a4.regs .rbx rfl).trans (rg3 (v := .var 19) (by decide +kernel)), (a4.regs .r15 rfl).trans (rg3 (v := .var 20) (by decide +kernel)), hax, trivial⟩
    ⟨frame_in H hrs4 (.of w4.ps rfl), frame_in H hrs4 (.of res4 rfl), trivial⟩ trivial trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [(1120, 1128), (32, 40)], depth c.m0, by decide +kernel, by omega, fun st5 hl5 r5 k5 s5 ↦ .done _ (.inl ⟨hl5.2.2, σ4, reg st2.data .rax, ?_⟩)⟩, trivial⟩
  have rg5 := fun {q v} (hx : wTls.S0.reg q = some v) ↦ tmpl_reg hl5 hx
  have tw5 := fun {o v} (hx : hasWord tlsT wTls.S0 0 (o + 8) v = true) ↦ tmpl_word H hrs4 hl5 (o := o) (v := v) hx
  have s := s1234.trans (s5.sub (bs' := P.blocks c.a.n ++ [] ++ pv.block 1) fun _ h ↦ List.mem_cons_of_mem _ h) fun _ h ↦ h
  have hpm : ((P.blocks c.a.n ++ claimBlocks (reg st2.data .rax) []) ++ pv.block 1).Perm ((reg st2.data .rax, 288) :: (P.blocks c.a.n ++ [] ++ pv.block 1)) := by
    rw [List.append_nil, List.append_assoc]
    exact List.perm_middle
  have hB := hF.body.stay he H s (k5.perm hpm) fun _ hb ↦ List.mem_append_right _ hb
  refine ⟨by decide, rfl, sent_zero h.run, hF.stay hB s h6.le hl.le fun _ hb ↦ List.mem_append_left _ (List.mem_append_left _ hb), ⟨hal 3 (by decide) (by decide), ?_, ?_, ?_, ?_⟩, rg5 (v := .lit 0) (by decide +kernel),
    rg5 (v := .var 20) (by decide +kernel), rg5 (v := .var 19) (by decide +kernel), fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  · have := tw5 (o := 32) (v := .bin .add .W64 (.var 21) (.label inTaskDtpoffLabel)) (by decide +kernel)
    exact (congrArg (fun x : BitVec 64 ↦ WordAt st5.data.dmem (gf c.m0 32) 8 x.toNat) (add64 c.tb (addrOf inTaskDtpoffLabel))).mp this
  · exact s5.word (os := [224]) (by decide) (by decide) res4
  · exact ((((s2.trans (s3.sub (bs' := P.blocks c.a.n ++ [] ++ pv.block 1) fun _ h ↦ List.mem_cons_of_mem _ h) fun _ h ↦ h).trans (s4.sub fun _ h ↦ List.mem_cons_of_mem _ h) fun _ h ↦ h).trans
      (s5.sub fun _ h ↦ List.mem_cons_of_mem _ h) fun _ h ↦ h)).word (os := [352]) (by decide) (by decide) six1
  · have := tw5 (o := 1120) (v := .bin .add .W64 (.lit 240) (.var 22)) (by decide +kernel)
    exact (congrArg (fun x : BitVec 64 ↦ WordAt st5.data.dmem (gf c.m0 1120) 8 x.toNat) ((add64 240#64 (reg c.m0 .r8)).trans (BitVec.add_comm _ _))).mp this

#guard_axioms final

end ProverAsm.Bus.X64.Table.Prove.Final
