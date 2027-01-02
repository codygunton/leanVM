module

public import ProverAsm.Bus.X64.Table.Prove.Claim.Record
public import ProverAsm.Bus.X64.BodyKit.Libc
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.Table.Prove.Claim.Walks
import all ProverAsm.Bus.X64.Table.Prove.Claim.Walks
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# The claim of a table from its values (5392 to 5090 or 5523)

`claim`: the values are sent. The code copies the table's part of the point to a new buffer (none for a table of height zero), writes the claim's record (`record`), and goes to the next table or to the end; or
the allocation of the copy was refused.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Claim

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

set_option Elab.async false

/-- The test of a small number with itself. -/
theorem small_zero {n : Nat} (h : n < 2 ^ 64) : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 n)) (BitVec.ofNat 64 0) = decide (n = 0) := by
  rw [zero64, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  exact ⟨fun hx ↦ by rw [← ofNat_word h, hx]; rfl, fun hx ↦ hx ▸ rfl⟩

/-- **The claim of a table.** -/
public theorem claim [Host] {c : TCall} {k i Sr : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {res : BitVec 64} {cb : List ClaimBufs} {ev : BitVec 64 × Nat} {sp : Sponge}
    {bytes : List UInt8} {pv : VecHdr} (he : Entry c) (hp : Placed tableCode k) (hmal : MallocSpec c.rt Sr) (hcpy : MemcpySpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) :
    Stretch k 5392 (SentCut c i σ' lines P d res cb ev sp bytes pv) (Next c k i lines P d res sp bytes pv) := by
  intro m h
  have H : HomeC c := he.home (by omega)
  have hF := h.finals
  have k0 := hF.body.keptC H
  obtain ⟨_, _, hdr⟩ := sentAt_driver h.run
  obtain ⟨-, hl⟩ := he.sizes le_rfl hdr
  have hn := he.small
  have htau := he.tau_le h.lt hdr
  generalize hT : (d.tables.getD i default).tau = tau at *
  have htl : (d.chi.take tau).length = tau := by rw [List.length_take, hl, Nat.min_eq_left htau]
  have hsm : "malloc" ∈ runtimeSyms := by decide +kernel
  have hsc : "memcpy" ∈ runtimeSyms := by decide +kernel
  have z0 : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
  let X : BitVec 64 := BitVec.ofNat 64 tau
  have hX : X.toNat = tau := ofNat_word (by omega)
  have hrs1 : sentT.regions (gh c [gotAddr "malloc", X, BitVec.ofNat 64 i, P.tables, BitVec.ofNat 64 c.a.n]) = frameReg c.m0 :: [(gotAddr "malloc", 8)] := rfl
  refine table_walk (st := ⟨m, _⟩) H k0 hF.body.rbp hp wSent hrs1 ⟨got_seen H k0 hsm, trivial⟩ ⟨trivial, trivial⟩ rfl rfl ⟨h.r13, h.r15, h.rbx, trivial⟩
    ⟨frame_in H hrs1 (.ofNat (hT ▸ h.evals.tau)), ?_, trivial⟩ ⟨rfl, trivial⟩ trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, rfl, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, ⟨0, [], depth c.m0 + 8, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, trivial⟩
  · show ByteWord m.dmem (gotAddr "malloc" + BitVec.ofNat 64 0) 8 (Kraken.Labels.label! "malloc").toBitVec
    rw [z0]
    exact got_label k0 hsm
  -- A table of height zero.
  · have h0 : tau = 0 := by
      have h := hl1.2.1.1
      change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 tau) (BitVec.ofNat 64 tau)) (BitVec.ofNat 64 0) = true at h
      rw [small_zero (by omega)] at h
      exact of_decide_eq_true h
    have rg := fun {q v} (hx : wSent.S0.reg q = some v) ↦ tmpl_reg hl1 hx
    have hev := (own_live k0 (b := (ev.1, 24 * ev.2)) (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _))))).2.2.2.2.1
    refine record (p := 8#64) he H hp h hl1.2.2 k1 s1 ?_ (by decide) (by decide) ?_ (rg (v := .var 21) (by decide +kernel)) (rg (v := .var 22) (by decide +kernel)) (rg (v := .var 23) (by decide +kernel))
      (rg (v := .lit 8) (by decide +kernel)) r1
    · rw [hT, claimBlocks_snoc, h0]
      simp only [evalBlocks, List.filter_cons, List.filter_nil, Nat.mul_zero, Nat.lt_irrefl, decide_false, decide_eq_true hev, ite_true, Bool.false_eq_true, ite_false]
      exact .refl _
    · rw [hT, h0]
      exact ⟨by unfold NoWrap; rw [List.take_zero]; decide, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  have h0 : 0 < tau := by
    have h := hl1.2.1.1
    change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 tau) (BitVec.ofNat 64 tau)) (BitVec.ofNat 64 0) = false at h
    rw [small_zero (by omega)] at h
    have := of_decide_eq_false h
    omega
  have rg1 := fun {q v} (hx : wSent.S1.reg q = some v) ↦ tmpl_reg hl1 hx
  have size : (BinOp.add.apply .W64 (BinOp.mul.apply .W64 X 8#64) (BinOp.mul.apply .W64 (BinOp.mul.apply .W64 X 8#64) 2#64)).toNat = 24 * tau := by
    have e8 : (X * 8#64).toNat = tau * 8 := by rw [BitVec.toNat_mul, hX]; exact Nat.mod_eq_of_lt (by show _ * 8 < _; omega)
    rw [add64, mul64, mul64, BitVec.toNat_add, e8, BitVec.toNat_mul, e8, show (2#64 : BitVec 64).toNat = 2 from rfl]
    omega
  have hdi : (reg st1.data .rdi).toNat = 24 * tau := (congrArg BitVec.toNat (rg1 (v := .bin .add .W64 (.bin .mul .W64 (.var 20) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 20) (.lit 8)) (.lit 2))) (by decide +kernel))).trans size
  have h12 : (reg st1.data .r12).toNat = 24 * tau := (congrArg BitVec.toNat (rg1 (v := .bin .add .W64 (.bin .mul .W64 (.var 20) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 20) (.lit 8)) (.lit 2))) (by decide +kernel))).trans size
  refine malloc_step H hmal hSr k1 hl1.2.2.1 hdi (by omega) r1 fun st2 σ2 own2 hown k2 a2 ↦ ?_
  have s2 : Stay c [] (P.blocks c.a.n ++ evalBlocks res cb ev ++ pv.block 1) st1.data st2.data := .after a2
  have s12 := s1.trans s2 fun _ h ↦ h
  have hpc2 : st2.pc = Host.addrOf (k + 5400) := a2.pc.trans hl1.2.2.2
  have hchi : FW c st2.data 312 P.chi.toNat := (hF.words1.stay s12).chi.1
  have hrs2 : copyT.regions (gh c [gotAddr "memcpy", reg st2.data .rax, BitVec.ofNat 64 i, P.tables, BitVec.ofNat 64 c.a.n, reg st2.data .r12, P.chi]) = frameReg c.m0 :: [(gotAddr "memcpy", 8)] := rfl
  refine table_walk H k2 (s12.rbp.trans hF.body.rbp) hp wCopy hrs2 ⟨got_seen H k2 hsc, trivial⟩ ⟨trivial, trivial⟩ hpc2 rfl
    ⟨(a2.regs .r13 rfl).trans (rg1 (v := .var 21) (by decide +kernel)), (a2.regs .r15 rfl).trans (rg1 (v := .var 22) (by decide +kernel)), (a2.regs .rbx rfl).trans (rg1 (v := .var 23) (by decide +kernel)), rfl, rfl, trivial⟩
    ⟨frame_in H hrs2 (.of hchi rfl), ?_, trivial⟩ ⟨rfl, trivial⟩ trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, rfl, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩, ⟨0, [], depth c.m0 + 8, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩, trivial⟩
  · show ByteWord st2.data.dmem (gotAddr "memcpy" + BitVec.ofNat 64 0) 8 (Kraken.Labels.label! "memcpy").toBitVec
    rw [z0]
    exact got_label k2 hsc
  -- The buffer was refused.
  · have hax : reg st2.data .rax = 0 := by
      have h := hl3.2.1.1
      change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0) = true at h
      rw [zero64] at h
      exact of_decide_eq_true h
    refine table_walk (vs := []) H k3 (s3.rbp.trans (s12.rbp.trans hF.body.rbp)) hp wNull (rs := []) rfl trivial trivial hl3.2.2 rfl trivial trivial trivial trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl
      ⟨rfl, trivial⟩ r3 ⟨⟨0, [], depth c.m0 + 8, by decide +kernel, by omega, fun st4 hl4 r4 k4 s4 ↦ .done _ (.inr ?_)⟩, trivial⟩
    have hx : RefusedExit st4 := refused_raw hl4.2.2.1 (by
      rw [show reg st4.data .rdi = BitVec.ofNat 64 8 from tmpl_reg hl4 (show wNull.S0.reg .rdi = some (.lit 8) by decide +kernel)]
      decide) ((hown.resolve_right fun h ↦ h.1 hax).2.2)
    exact refused_malloc (i := 5399) (by decide) hx (hl1.2.2.2 ▸ a2.answered (· = 0) hax st4 r4)
  obtain ⟨hax, rfl, -⟩ | ⟨hax, hal, rfl⟩ := hown
  · have h := hl3.2.1.1
    change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0) = false at h
    rw [zero64] at h
    exact absurd hax (of_decide_eq_false h)
  generalize hq : reg st2.data .rax = p at *
  have rg3 := fun {q v} (hx : wCopy.S1.reg q = some v) ↦ tmpl_reg hl3 hx
  have s123 := s12.trans (s3.sub (bs' := P.blocks c.a.n ++ evalBlocks res cb ev ++ pv.block 1) fun _ h ↦ List.mem_cons_of_mem _ h) fun _ h ↦ h
  have hnd := List.nodup_cons.mp (own_nodup k3)
  -- The point and its copy.
  have hcb : (P.chi, 24 * c.a.n) ∈ P.blocks c.a.n ++ evalBlocks res cb ev ++ pv.block 1 :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨.tail _ (.head _), by simp only [decide_eq_true_eq]; omega⟩)))
  obtain ⟨cm, cw, -⟩ := own_live k3 (.tail _ hcb)
  simp only at cm cw
  have hap := own_apart k3 (.head _) (.tail _ hcb) fun e ↦ hnd.1 (e ▸ hcb)
  have hchi3 : Statement.Bus.EsAt st3.data.dmem P.chi d.chi := chi_stay hF.chi hl.le s123 fun _ hb ↦ List.mem_append_left _ (List.mem_append_left _ hb)
  have hpw := (own_live k3 (.head _)).2.1
  refine memcpy_step (a := P.chi) (n := 24 * tau) H hcpy hSr k3 (.head _) hl3.2.2.1 (rg3 (v := .var 20) (by decide +kernel)) (rg3 (v := .var 25) (by decide +kernel))
    ((congrArg BitVec.toNat (rg3 (q := .rdx) (v := .var 24) (by decide +kernel))).trans ((congrArg BitVec.toNat (a2.regs .r12 rfl)).trans h12)) (by omega) le_rfl (fun j hj ↦ cm j (by omega))
    (by unfold NoWrap at cw ⊢; omega) (by unfold Apart at hap ⊢; simp only at hap ⊢; omega) (Reaches.refl _) fun st4 hby k4 a4 ↦ ?_
  have s4 : Stay c [] _ st3.data st4.data := .after a4
  have s1234 := s123.trans (s4.sub (bs' := P.blocks c.a.n ++ evalBlocks res cb ev ++ pv.block 1) fun b hb ↦ List.mem_filter.mpr ⟨.tail _ hb, by
    simpa using fun e : b = (p, 24 * tau) ↦ hnd.1 (e ▸ hb)⟩) fun _ h ↦ h
  refine table_walk (vs := [0, p, BitVec.ofNat 64 i, P.tables, BitVec.ofNat 64 c.a.n]) H k4 (s1234.rbp.trans hF.body.rbp) hp wCopied (rs := []) rfl trivial trivial (a4.pc.trans hl3.2.2.2) rfl
    ⟨(a4.regs .r13 rfl).trans (rg3 (v := .var 21) (by decide +kernel)), (a4.regs .r15 rfl).trans (rg3 (v := .var 22) (by decide +kernel)), (a4.regs .rbx rfl).trans (rg3 (v := .var 23) (by decide +kernel)),
      (a4.regs .r14 rfl).trans (rg3 (v := .var 20) (by decide +kernel)), trivial⟩
    trivial trivial trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, trivial⟩ (Reaches.refl _) ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st5 hl5 r5 k5 s5 ↦ ?_⟩, trivial⟩
  have rg5 := fun {q v} (hx : wCopied.S0.reg q = some v) ↦ tmpl_reg hl5 hx
  refine record (p := p) he H hp h hl5.2.2 k5 (s1234.trans (s5.sub fun _ h ↦ List.mem_cons_of_mem _ h) fun _ h ↦ h) ?_ hax (hal 3 (by decide) (by omega)) ?_ (rg5 (v := .var 21) (by decide +kernel))
    (rg5 (v := .var 22) (by decide +kernel)) (rg5 (v := .var 23) (by decide +kernel)) (rg5 (v := .var 20) (by decide +kernel)) r5
  · have hev := (own_live k0 (b := (ev.1, 24 * ev.2)) (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _))))).2.2.2.2.1
    have e1 : P.blocks c.a.n ++ claimBlocks res (cb ++ [((p, tau), ev)]) ++ pv.block 1 = (P.blocks c.a.n ++ claimBlocks res cb) ++ (p, 24 * tau) :: ((ev.1, 24 * ev.2) :: pv.block 1) := by
      rw [claimBlocks_snoc]
      simp only [List.filter_cons, List.filter_nil, decide_eq_true hev, decide_eq_true (show 0 < 24 * tau by omega), ite_true, List.append_assoc, List.cons_append, List.nil_append]
    have e2 : P.blocks c.a.n ++ evalBlocks res cb ev ++ pv.block 1 = (P.blocks c.a.n ++ claimBlocks res cb) ++ ((ev.1, 24 * ev.2) :: pv.block 1) := by
      simp only [evalBlocks, List.append_assoc, List.cons_append, List.nil_append]
    rw [hT, e1, e2]
    exact List.perm_middle
  · rw [hT]
    have h4 : Statement.Bus.EsAt st4.data.dmem p (d.chi.take tau) := copy_es (es_take hchi3 tau) (by rw [htl]; exact hpw) (by rw [htl]; exact hby)
    refine es_keep h4 (s5.blocks.same (b := (p, 24 * tau)) (.head _) ?_)
    rw [htl]

#guard_axioms claim

end ProverAsm.Bus.X64.Table.Prove.Claim
