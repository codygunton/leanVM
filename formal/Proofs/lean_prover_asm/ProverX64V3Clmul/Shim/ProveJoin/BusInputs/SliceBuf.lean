import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Slices
import ProverAsm.Heavy

/-!
# The columns: the buffer of the slices, and the loop

`Made.slices`: from 4579 the code takes the buffer of the slices; at 4661 it has the slices of the 210 columns, where a column that the stack does not have is still empty.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Bus.X64.BodyKit hiding FrSame After FrSame.trans FrSame.mono callee_step rt_step pure_step malloc_step free_step
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Protocol.Verifier (Placement)

set_option linter.unusedSectionVars false
set_option maxRecDepth 4000

/-- **The array of slices is made**: the slice of column `i` is `V i`. -/
structure Sliced [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks W : List (BitVec 64 × Nat)) (m0 : MachineData) (lines' : Nat → BitVec 64 × Nat) (own0 : List (BitVec 64 × Nat)) (d0 : DataMem) (s0 : MachineState)
    (V : Nat → BitVec 64 × Nat) (sl sp q0 q1 q2 : BitVec 64) (σ' : RtState) (own : List (BitVec 64 × Nat)) (st : MachineState) : Prop where
  made : Made rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0 (colXs sl sp q0 q1 q2) (ownOs q0 q1 q2) (colWs sl sp q0 q1 q2) 2936 σ' own st
  spans : SpanTo st.data.dmem sp 12
  slices : SliceL st.data.dmem sl V 210

section
variable [Host] {pl q sp q0 q1 q2 : BitVec 64} {len tau qk : Nat} {P : List (Option Placement)} {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own own'' own0 Xs Xs' Ys : List (BitVec 64 × Nat)} {d0 : DataMem} {k tc f f' : Nat} {s0 st st' : MachineState} {R : MachineState → Prop} {ws ws' : List (Nat × Nat)}

local notation "Now" => Nw rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "Md" => Made rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "Sd" => Sliced rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

set_option maxHeartbeats 1000000 in
/-- **The buffer of the slices**, and the loop over the columns: from 4579 to 4661. -/
theorem Made.slices (hpl : Placed peCode k) (F : Libs rt S Sr) (E : Ends s0 k R) (D : PlAt m0 own0 d0 pl q len tau P qk) (M : Md ((sp, 96) :: ownXs q0 q1 q2) (ownOs q0 q1 q2) ((96, sp.toNat) :: vecs1344 q0 q1 q2) 2936 σ' own st) (hS : SpanTo st.data.dmem sp 12) (hpc : st.pc = Host.addrOf (k + 4579))
    (cont : ∀ st' σ'' own'' sl, MallocAligned 3360 sl → Sd (colV P qk tau q) sl sp q0 q1 q2 σ'' own'' st' → st'.pc = Host.addrOf (k + 4661) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hSr : Sr + 2888 + 112 ≤ S := by have := F.room; omega
  have N := M.now
  have V := M.ws
  obtain ⟨z, hz, hz2⟩ := D.block
  have mp : (pl, z) ∈ own := N.mem _ (List.mem_append_right _ hz)
  obtain ⟨sn, si⟩ := part_seen H N.kept (n := 5040) mp hz2 (by omega)
  have sg := got_seen H N.kept (l := "malloc") (by decide)
  obtain ⟨px, hpx, hqk⟩ := D.first
  have h5 := D.entry 5 (by omega)
  rw [hpx] at h5
  obtain ⟨t0, -, t2⟩ := h5
  rw [hqk] at t2
  have w0 := word_byte (N.same0 H hz (o := 24 * 5) (by simp only; omega) t0) (by omega)
  have w2 := word_ofNat (N.same0 H hz (o := 24 * 5 + 16) (by simp only; omega) t2)
  have fw : ∀ {o v : Nat}, (o, v) ∈ [(1984, 210), (1976, pl.toNat), (2048, tau), (1832, q.toNat), (1840, len)] → WordAt st.data.dmem (fr m0 o) 8 v := fun {o v} h ↦ by
    have h0 := D.ws (o, v) h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact N.first_word H h0 rfl (by omega)
  have b0 : ∀ E : Env, E.base 1 = pl → (Sym.ptr 1 0).eval E = pl := fun E h ↦ (ptr_eval (p := pl) _ 1 0 h).trans (BitVec.add_zero _)
  refine go H hpl N.kept okSpans [0, 0, 59, q0, 59, 59, q1, 59, 49, q2, 49, 0, BitVec.ofNat 64 qk, BitVec.ofNat 64 tau, 0, 0, 0, 0, 0, 0, 0, 0, pl, gotAddr "malloc"] 0 rfl rfl hpc (fun r hr ↦ ?_) ?_ (.inl rfl) N.reach trivial
    ⟨V (1344, 59) (by simp), V (1352, q0.toNat) (by simp), V (1360, 59) (by simp), V (1368, 59) (by simp), V (1376, q1.toNat) (by simp), V (1384, 59) (by simp), V (1392, 49) (by simp), V (1400, q2.toNat) (by simp), V (1408, 49) (by simp),
      word_ofNat (fw (o := 1984) (by simp)), (congrArg (fun v : BitVec 64 ↦ WordAt st.data.dmem (fr m0 1976) 8 v.toNat) (b0 _ rfl)).mpr (fw (o := 1976) (by simp)), w0, w2, word_ofNat (fw (o := 2048) (by simp)), got_word H N.kept (by decide), trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨rfl, trivial⟩ rfl
    ⟨fun st1 G k1 ↦ ?_, trivial⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact sn
    · rw [List.mem_singleton.mp hr]; exact sg
  · refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton.mp hr]
    exact got_off H N.kept mp (by decide) sn sg fun x hx ↦ Nat.lt_of_lt_of_le hx (by simp only; omega)
  obtain ⟨N1, O1⟩ := N.walk H G k1 rfl rfl
  have M1 := M.keep H [(144, 152), (1264, 1336)] (ws' := [(96, sp.toNat)]) N1 (fun _ h ↦ h) O1 (G.frame.mono rfl) (fun _ h ↦ by simp [List.mem_singleton.mp h]) rfl
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, -⟩ := G.words
  have V1 : Ws m0 st1.data.dmem ((144, 210) :: (96, sp.toNat) :: vecs1264 q0 q1 q2) := Ws.cons y0 (Ws.cons (M1.ws (96, sp.toNat) (by simp)) (Ws.cons y1 (Ws.cons y2 (Ws.cons y3 (Ws.cons y4 (Ws.cons y5 (Ws.cons y6 (Ws.cons y7 (Ws.cons y8 (Ws.cons y9 fun _ h ↦ absurd h List.not_mem_nil))))))))))
  have S1 := hS.keep fun x hx ↦ O1 (sp, 96) (by simp) _ (inRange_lt' (by simp only; omega))
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := G.regs
  have a4' := a4.trans (b0 _ rfl)
  have f1 : ∀ {o v : Nat}, (o, v) ∈ [(1984, 210), (1976, pl.toNat), (2048, tau), (1832, q.toNat), (1840, len)] → WordAt st1.data.dmem (fr m0 o) 8 v := fun {o v} h ↦ by
    have h0 := fw h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    have hf : FrSame m0 [(144, 152), (1264, 1336)] st.data.dmem st1.data.dmem := G.frame.mono rfl
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact hf.word rfl (by omega) h0
  refine N1.malloc H (n := 3360) F.malloc hSr G.pc.1 (congrArg BitVec.toNat a2) (by omega) (fun st2 hz2 why A2 σ2 K2 ↦ ?_) fun st2 σ2 own2 hz2 hal N2 A2 O2 ↦ ?_
  all_goals
    have s1 := (A2.regs .rbx rfl).trans a1
    have s2 := (A2.regs .r12 rfl).trans a3
    have s3 := (A2.regs .r14 rfl).trans a4'
    have s4 := (A2.regs .r15 rfl).trans a5
    have t1 := A2.frame.word (o := 1832) (n := 8) rfl (by omega) (f1 (o := 1832) (v := q.toNat) (by simp))
    have t2 := word_ofNat (A2.frame.word (o := 1840) (n := 8) rfl (by omega) (f1 (o := 1840) (v := len) (by simp)))
  · refine go H hpl K2 okSlN [reg st2.data .rax, pl, q, BitVec.ofNat 64 len, 0, 0, 0, 0, 0, 0, 0, 0, BitVec.ofNat 64 qk, BitVec.ofNat 64 tau] 0 rfl rfl (A2.pc.trans G.pc.2) (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil (.inl rfl) (s0 := st2) (.refl _) ⟨rfl, s1, s2, s3, s4, trivial⟩ ⟨t1, t2, trivial⟩ rfl trivial trivial trivial ⟨rfl, trivial, trivial⟩ rfl
      ⟨fun st3 G3 _ ↦ E.refused (c := ("malloc", 4599)) (by simp) A2 G.pc.2 hz2 G3.reach (.inl ⟨G3.pc.1, by rw [G3.regs.1]; exact (by decide : (8#64 : BitVec 64) ≠ 0), why⟩), fun st3 G3 _ ↦ absurd ((isZ_iff G3.conds.1).mpr hz2) (by decide), trivial⟩
  generalize hq : reg st2.data .rax = sl at *
  refine go H hpl N2.kept okSlN [sl, pl, q, BitVec.ofNat 64 len, 0, 0, 0, 0, 0, 0, 0, 0, BitVec.ofNat 64 qk, BitVec.ofNat 64 tau] 0 rfl rfl (A2.pc.trans G.pc.2) (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil (.inl rfl) N2.reach ⟨hq, s1, s2, s3, s4, trivial⟩ ⟨t1, t2, trivial⟩ rfl trivial trivial trivial ⟨rfl, trivial, trivial⟩ rfl
    ⟨fun st3 G3 _ ↦ absurd ((isZ_iff G3.conds.1).mp rfl) hz2, fun st3 G3 k3 ↦ ?_, trivial⟩
  obtain ⟨N3, O3⟩ := N2.walk H G3 k3 rfl rfl
  have M2 : Md (colXs sl sp q0 q1 q2) (ownOs q0 q1 q2) [(96, sp.toNat)] 2936 σ2 own2 st2 := M1.keep H [] N2 (fun _ h ↦ List.mem_cons_of_mem _ h) O2 (A2.frame.mono rfl) (fun _ h ↦ h) rfl
  have M3 : Md (colXs sl sp q0 q1 q2) (ownOs q0 q1 q2) [(96, sp.toNat)] _ σ2 own2 st3 := M2.keep H [(120, 128)] N3 (fun _ h ↦ h) O3 (G3.frame.mono rfl) (fun _ h ↦ h) rfl
  have V3 : Ws m0 st3.data.dmem (colWs sl sp q0 q1 q2) := Ws.cons G3.words.1 ((V1.keep (L := []) (A2.frame.mono rfl) rfl).keep (L := [(120, 128)]) (G3.frame.mono rfl) rfl)
  have S3 := (S1.keep fun x hx ↦ O2 (sp, 96) (by simp) _ (inRange_lt' (by simp only; omega))).keep fun x hx ↦ O3 (sp, 96) (by simp) _ (inRange_lt' (by simp only; omega))
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, -⟩ := G3.regs
  have lo : ∀ E : Env, (Sym.var 31).eval E = BitVec.ofNat 64 tau → low6.eval E = BitVec.ofNat 64 tau := fun E h ↦ by
    show BinOp.and.apply .W32 ((Sym.var 31).eval E) 63#64 = _
    rw [h, low_count tau D.tau]
  refine col_from H hpl D (σ' := σ2) (own := own2) (sl := sl) (sp := sp) (q0 := q0) (q1 := q1) (q2 := q2) (fun st4 A4 p4 ↦ cont st4 σ2 own2 sl hal ⟨A4.made, A4.spans, A4.slices⟩ p4) 209 0 st3 rfl
    ⟨⟨M3.now, M3.mine, V3⟩, S3, fun _ h ↦ absurd h (Nat.not_lt_zero _), c3, c4, c6, c7.trans (lo _ rfl), c1.trans ?_, c9, c2, c5.trans ((bv_add64 _ _).trans ?_), c8.trans ((bv_add64 _ _).trans ?_)⟩ G3.pc
  · show BinOp.shl.apply .W64 1#64 (low6.eval _) = _
    rw [lo _ rfl, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, shl_nat 1 D.tau, Nat.one_mul]
  · rw [show sl + BitVec.ofNat 64 (16 * 0) = sl from BitVec.add_zero _]; rfl
  · rw [show pl + BitVec.ofNat 64 (24 * 0) = pl from BitVec.add_zero _, BitVec.add_comm]; rfl

end

#guard_axioms Made.slices

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
