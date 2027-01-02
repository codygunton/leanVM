import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Virtual
import ProverAsm.Heavy

/-!
# The arguments of the call of `prove_balance`

`Sliced.call`: from 4831 the code loads the arguments, and calls.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Bus.X64.BodyKit hiding FrSame After FrSame.trans FrSame.mono callee_step rt_step pure_step malloc_step free_step
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Protocol.Verifier (Placement)

set_option linter.unusedSectionVars false
set_option maxRecDepth 4000

/-- The words that the call passes on the stack. -/
abbrev argWs (m0 : MachineData) (sl sp b : BitVec 64) (bl : Nat) : List (Nat × Nat) := [(0, 49), (8, sl.toNat), (16, 210), (24, b.toNat), (32, bl), (40, (fr m0 1264).toNat), (48, sp.toNat), (56, (fr m0 960).toNat)]

/-- **The code is at the call of `prove_balance`**, with the array of slices `V`. -/
structure AtBus [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks W : List (BitVec 64 × Nat)) (m0 : MachineData) (lines' : Nat → BitVec 64 × Nat) (own0 : List (BitVec 64 × Nat)) (d0 : DataMem) (s0 : MachineState)
    (k : Nat) (V : Nat → BitVec 64 × Nat) (sl sp q0 q1 q2 bP bQ bC b : BitVec 64) (bl : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (st : MachineState) : Prop where
  made : Made rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0 (colXs sl sp q0 q1 q2) (ownOs q0 q1 q2) (argWs m0 sl sp b bl ++ colWs sl sp q0 q1 q2) 2944 σ' own st
  spans : SpanTo st.data.dmem sp 12
  slices : SliceL st.data.dmem sl V 210
  pc : st.pc = Kraken.label! balanceL
  ret : retOf st.data = Host.addrOf (k + 4854)
  rdi : reg st.data .rdi = fr m0 480
  rsi : reg st.data .rsi = bP
  rdx : reg st.data .rdx = 59#64
  rcx : reg st.data .rcx = bQ
  r8 : reg st.data .r8 = 59#64
  r9 : reg st.data .r9 = bC
  rbx : reg st.data .rbx = sp

section
variable [Host] {pg sl sp q0 q1 q2 bP bQ bC by' : BitVec 64} {V : Nat → BitVec 64 × Nat} {bl : Nat} {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own own'' own0 Xs Xs' Ys : List (BitVec 64 × Nat)} {d0 : DataMem} {k tc f f' : Nat} {s0 st st' : MachineState} {R : MachineState → Prop} {ws ws' : List (Nat × Nat)}

local notation "Now" => Nw rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "Sd" => Sliced rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- **From 4831 to the call.** -/
theorem Sliced.call (hpl : Placed peCode k) (Ro : RoAt S σ T pool wp tb cell sc blocks rw m0 [(pg, 152)]) (p1 : WordAt m0.dmem (pg + BitVec.ofNat 64 136) 8 by'.toNat) (p2 : WordAt m0.dmem (pg + BitVec.ofNat 64 144) 8 bl)
    (L : Ws m0 d0 [(1904, bP.toNat), (1912, 59), (1928, bQ.toNat), (1936, 59), (1952, bC.toNat), (1960, 49)]) (M : Sd V sl sp q0 q1 q2 σ' own st) (hpc : st.pc = Host.addrOf (k + 4831)) (r14 : reg st.data .r14 = pg) (r15 : reg st.data .r15 = fr m0 1264) (r12 : reg st.data .r12 = sl)
    (cont : ∀ st', AtBus rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0 k V sl sp q0 q1 q2 bP bQ bC by' bl σ' own st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have N := M.made.now
  obtain ⟨sg, -⟩ := ro_seen H N.kept Ro (List.mem_singleton_self _) (show 0 < 152 by decide)
  have w1 := Ro.word H N.kept (List.mem_singleton_self _) (show 136 + 8 ≤ 152 by decide) p1
  have w2 := word_ofNat (Ro.word H N.kept (List.mem_singleton_self _) (show 144 + 8 ≤ 152 by decide) p2)
  have b0 : ∀ E : Env, E.base 1 = pg → (Sym.ptr 1 0).eval E = pg := fun E h ↦ (ptr_eval (p := pg) _ 1 0 h).trans (BitVec.add_zero _)
  have l1 := N.first_word H (L (1904, bP.toNat) (by simp)) rfl (by omega)
  have l2 := N.first_word H (L (1912, 59) (by simp)) rfl (by omega)
  have l3 := N.first_word H (L (1928, bQ.toNat) (by simp)) rfl (by omega)
  have l4 := N.first_word H (L (1936, 59) (by simp)) rfl (by omega)
  have l5 := N.first_word H (L (1952, bC.toNat) (by simp)) rfl (by omega)
  have l6 := N.first_word H (L (1960, 49) (by simp)) rfl (by omega)
  refine go H hpl N.kept okCallB [sl, 0, bP, bQ, bC, sp, by', BitVec.ofNat 64 bl, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, pg] 0 rfl rfl hpc (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact sg) (List.pairwise_singleton _ _) (.inl rfl) N.reach ⟨r14.trans (b0 _ (Env.base_eq rfl)).symm, r15.trans (fp_eval H rfl 1264).symm, r12, trivial⟩
    ⟨l1, l2, l3, l4, l5, l6, M.made.ws (96, sp.toNat) (by simp), M.made.ws (144, 210) (by simp), w1, w2, trivial⟩ rfl trivial trivial trivial ⟨rfl, trivial⟩ rfl ⟨fun st1 G k1 ↦ ?_, trivial⟩
  obtain ⟨N1, O1⟩ := N.walk H G k1 rfl rfl
  have M1 := M.made.keep H [(0, 64), (1344, 1352), (1376, 1384)] (ws' := colWs sl sp q0 q1 q2) N1 (fun _ h ↦ h) O1 (G.frame.mono rfl) (fun _ h ↦ h) rfl
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, -⟩ := G.regs
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, -⟩ := G.words
  have fw : ∀ {o : Nat} {s : Sym} {x : BitVec 64} {E : Env}, WordAt st1.data.dmem (fr m0 o) 8 (s.eval E).toNat → s.eval E = x → WordAt st1.data.dmem (fr m0 o) 8 x.toNat := fun h e ↦ e ▸ h
  exact cont st1 ⟨⟨M1.now, M1.mine, Ws.cons y0 (Ws.cons y1 (Ws.cons y2 (Ws.cons y3 (Ws.cons (ofNat_lt (word_lt p2) ▸ y4) (Ws.cons (fw y5 (fp_eval H rfl 1264)) (Ws.cons y6 (Ws.cons (fw y7 (fp_eval H rfl 960)) M1.ws)))))))⟩,
    M.spans.keep fun x hx ↦ O1 (sp, 96) (by simp) _ (inRange_lt' (by simp only; omega)), M.slices.keep fun x hx ↦ O1 (sl, 3360) (by simp) _ (inRange_lt' (by simp only; omega)), G.pc.1, G.pc.2, g5.trans (fp_eval H rfl 480), g4, g2, g1, g6, g7, g3⟩

end

#guard_axioms Sliced.call

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
