module

public import ProverAsm.Bus.X64.Products.Two.ParCuts
public import ProverAsm.Bus.X64.Products.Kit.PathRo
public import ProverAsm.Bus.X64.Products.Kit.Stops
import ProverAsm.Bus.X64.Products.Kit.PathEq
import ProverAsm.Bus.X64.Products.Kit.Heap
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.Products.Split.Run
import ProverAsm.Bus.X64.Products.Two.LoopFacts
import ProverAsm.Bus.X64.Products.Round.WeightsFacts
import ProverAsm.Heavy

/-!
# The slots of the parallel vertical path

`par_tree`: from 3235 through `posix_memalign` to the clearing of the slots' tags, with a block of 128 bytes for each thread; the overflow and the count zero are refuted, and a refused allocation is the one stop.
`clear_tree`: the two loops that clear the tags, to 3512.
-/

namespace ProverAsm.Bus.X64.Products.Two

open ProverAsm.Statement.TranscriptTier (VecHdr)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Statement.Transcript ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open ProverAsm.Bus.X64.Products.Round (ofNat_of_toNat shl_apply)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **The registers through the clearing**: the block in R8, the counts of the threads in RBX and R14, that of the tasks in R12. -/
structure SlotRegs (m : MachineData) (q : BitVec 64) (e T : Nat) (n : BitVec 64) : Prop where
  r8 : reg m .r8 = q
  rbx : reg m .rbx = BitVec.ofNat 64 e
  r14 : reg m .r14 = BitVec.ofNat 64 T
  r12 : reg m .r12 = n

/-- The tags of the first `c` slots are zero. -/
def Cleared (d : DataMem) (q : BitVec 64) (c : Nat) : Prop := ∀ w < c, WordAt d (off q (128 * w)) 8 0

end

public section

theorem ptr_eval {env : Env} [Kraken.Labels] (r : Nat) (i : Int) : (Sym.ptr r i).eval env = env.base r + BitVec.ofInt 64 i := rfl

theorem over_zero {env : Env} [Kraken.Labels] {a : Sym} {x b : Nat} (h : a.eval env = BitVec.ofNat 64 x) (hx : x ≤ b) (hb : b < 2 ^ 64) : (LoopW.over a b).eval env = BinOp.apply .merge .W8 (BitVec.ofNat 64 b) (BitVec.ofNat 64 0) := by
  show BinOp.apply .merge .W8 (BitVec.ofNat 64 b) (if (!CmpOp.ult.apply .W64 (a.eval env) (BitVec.ofNat 64 b) && !CmpOp.eq.apply .W64 (a.eval env) (BitVec.ofNat 64 b)) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
  rw [h, cmp_ult (by omega) hb rfl, cmp_eq (by omega) hb rfl]
  congr 1
  refine ite_eq_right ?_
  rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_false_iff_not]
  omega

private theorem test32 (x : BitVec 64) : CmpOp.eq.apply .W32 (BinOp.apply .and .W32 x x) (BitVec.ofNat 64 0) = decide (x.setWidth 32 = 0) := by
  show (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 x &&& BitVec.setWidth 32 x)) == 0#32) = _
  rw [BitVec.and_self, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  rfl

private theorem test64 (x : BitVec 64) : CmpOp.eq.apply .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = decide (x = 0) := by
  rw [Lin.and_apply, BitVec.and_self]
  show (BitVec.setWidth 64 x == 0#64) = _
  rw [BitVec.setWidth_eq]
  rfl

theorem thr_eval {env : Env} [Kraken.Labels] {p e : Nat} (h1 : env.vars 30 = BitVec.ofNat 64 p) (h2 : env.vars 31 = BitVec.ofNat 64 e) : LoopW.thr.eval env = BitVec.ofNat 64 (p + e) := by
  show BinOp.apply .add .W64 (env.vars 30) (env.vars 31) = _
  rw [h1, h2, Lin.add_apply, ← BitVec.ofNat_add]

theorem thr7_eval {env : Env} [Kraken.Labels] {p e : Nat} (h1 : env.vars 30 = BitVec.ofNat 64 p) (h2 : env.vars 31 = BitVec.ofNat 64 e) : LoopW.thr7.eval env = BitVec.ofNat 64 (128 * (p + e)) := by
  show BinOp.apply .shl .W64 (LoopW.thr.eval env) (BitVec.ofNat 64 7) = _
  rw [thr_eval h1 h2, shl_apply _ (by decide), BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 7 = BitVec.ofNat 64 128 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]

theorem quotS_eval {env : Env} [Kraken.Labels] {T : Nat} (h : env.vars 32 = BitVec.ofNat 64 T) (hT : T < 2 ^ 56) : LoopW.quotS.eval env = BitVec.ofNat 64 (4 * (T / 4)) := by
  show BinOp.apply .and .W64 (env.vars 32) (BitVec.ofNat 64 144115188075855868) = _
  rw [h, Lin.and_apply]
  refine ofNat_of_toNat ?_
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show T < 2 ^ 64 by omega), show 144115188075855868 % 2 ^ 64 = 144115188075855868 from rfl]
  have h1 := Nat.div_add_mod (T &&& 144115188075855868) 4
  have h2 : (T &&& 144115188075855868) / 4 = T / 4 % 2 ^ 55 := by
    have := @Nat.and_div_two_pow T 144115188075855868 2
    rw [show 2 ^ 2 = 4 from rfl] at this
    rw [this]
    exact Nat.and_two_pow_sub_one_eq_mod _ 55
  have h3 : (T &&& 144115188075855868) % 4 = 0 := by
    have := @Nat.and_mod_two_pow T 144115188075855868 2
    rw [show 2 ^ 2 = 4 from rfl] at this
    rw [this, show 144115188075855868 % 4 = 0 from rfl, Nat.and_zero]
  omega

theorem restS_eval {env : Env} [Kraken.Labels] {T : Nat} (h : env.vars 32 = BitVec.ofNat 64 T) : LoopW.restS.eval env = BitVec.ofNat 64 (T % 4) := by
  show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (env.vars 32)) (BitVec.ofNat 64 3) = _
  rw [h]
  show BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 T))) &&& BitVec.setWidth 32 (BitVec.ofNat 64 3)) = _
  refine ofNat_of_toNat ?_
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show 3 % 2 ^ 64 % 2 ^ 32 = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {Q : MachineState → Prop} {l1 l2 hold : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8}

local notation "Path'" => Kit.Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

set_option maxHeartbeats 1000000 in
/-- **The block for the slots.** -/
theorem par_tree (H : Home') (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) (hp : Placed productsCode k) (hpm : PosixMemalignSpec rt Sr) (hSr : Sr + 3184 ≤ S) (hfew : FewThreads T)
    (P : Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) (hpc : st.pc = Host.addrOf (k + 3235)) (hs : Reaches s0 st) (stop : ∀ st', ProductsRefused k s0 st' → Q st')
    (cont : ∀ st' σ'' q p e, p + e = T → 1 ≤ T → q.toNat % 128 = 0 → Path' LoopW.wr hold h0 lines (depth m0) l1 ((q, 128 * T) :: l2) σ'' pv sp bytes st'.data →
      FrSame m0 [(96, 104), (128, 136), (1472, 1480), (2128, 2144)] st.data.dmem st'.data.dmem → OwnSame hold st.data.dmem st'.data.dmem → SlotRegs st'.data q e T (reg st.data .r12) → reg st'.data .rcx = 0 → reg st'.data .rax = BitVec.ofNat 64 (T % 4) →
      (T < 4 ∧ st'.pc = Host.addrOf (k + 3503) ∨ 4 ≤ T ∧ st'.pc = Host.addrOf (k + 3491) ∧ reg st'.data .rdx = BitVec.ofNat 64 (4 * (T / 4)) ∧ reg st'.data .rsi = off q 384) →
      FW m0 st'.data 96 T → FW m0 st'.data 128 p → FW m0 st'.data 2128 (gf m0 1728).toNat → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hT56 : T < 2 ^ 56 := hfew
  have nat : ∀ {x : Nat}, x < 2 ^ 64 → (BitVec.ofNat 64 x).toNat = x := fun h ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  obtain ⟨p, e, hT, h1, sTopo, tw0, tw1, tw2⟩ := topo_at H P.kept
  have hpmS : "posix_memalign" ∈ runtimeSyms := by decide
  have sGot := got_seen H P.kept hpmS
  let vs : List (BitVec 64) := [addrOf topologyLabel, gotAddr "posix_memalign"] ++ List.replicate 10 0 ++ [BitVec.ofNat 64 p, BitVec.ofNat 64 e]
  have hrs : LoopW.par.regions (ghosts m0 vs) = frameReg m0 :: [(addrOf topologyLabel, 20), (gotAddr "posix_memalign", 8)] := rfl
  refine P.walk H (psIn g m0) hp LoopW.par_ok (bs := []) (xs := []) (fs := []) ⟨rfl, rfl, rfl, rfl, rfl⟩ hrs (fun r hr ↦ ?_) (.cons (fun r hr ↦ ?_) (List.pairwise_singleton _ _)) hpc trivial trivial ⟨?_, ?_, ?_, ?_, trivial⟩ ⟨rfl, rfl, trivial⟩ trivial (c := (0, 0))
    (.inl rfl) (fun w hw p hp' ↦ ?_) hs ⟨fun st1 G hs1 hlv ↦ ?_, fun st1 G hs1 hlv ↦ ?_, fun st1 G hs1 hlv ↦ ?_, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [sTopo, sGot]
  · rw [List.mem_singleton.mp hr]
    exact topo_got H hpmS sGot.noWrap
  · show ByteWord st.data.dmem (addrOf topologyLabel + 0#64) 8 (BitVec.ofNat 64 p)
    rw [BitVec.add_zero]
    exact .ofNat tw0
  · exact .ofNat tw1
  · exact ByteWord.of tw2 rfl
  · show ByteWord st.data.dmem (gotAddr "posix_memalign" + 0#64) 8 _
    rw [BitVec.add_zero]
    exact got_label P.kept hpmS
  · simp only [LoopW.wPar, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> cases hp'
  · -- The size does not overflow.
    exfalso
    have hc : (!CmpOp.eq.apply .W8 (BinOp.apply .or .W8 ((LoopW.over LoopW.thr7 9223372036854775680).eval _) ((LoopW.over LoopW.thr 144115188075855871).eval _)) (BitVec.ofNat 64 0)) = true := G.conds.1
    rw [over_zero (thr7_eval (p := p) (e := e) rfl rfl) (by omega) (by decide), over_zero (thr_eval (p := p) (e := e) rfl rfl) (by omega) (by decide)] at hc
    exact absurd hc (by decide)
  · -- There is a thread.
    exfalso
    have := zeroS_eval (thr7_eval (p := p) (e := e) rfl rfl) (by omega) G.conds.1
    have := of_decide_eq_true this.symm
    omega
  obtain ⟨P1, q1⟩ := hlv rfl
  obtain ⟨-, f1, -, r1, w1, -⟩ := G.live rfl
  have v7 := thr7_eval (env := LoopW.par.envAt k (ghosts m0 vs) st.data) (p := p) (e := e) rfl rfl
  have vT := thr_eval (env := LoopW.par.envAt k (ghosts m0 vs) st.data) (p := p) (e := e) rfl rfl
  rw [← hT] at v7 vT
  obtain ⟨g1, g2⟩ := G.stop _ rfl
  have b1 : ∀ x ∈ hold, ∀ q, InRange x.1 x.2 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun x hx q hq ↦ q1 q (P.kept.own_stk H (P.mem hx) hq) fun h ↦ (h rfl).elim
  -- `posix_memalign`'s answer.
  have given : ∀ (st2 : MachineState) (σ2 : RtState) (q0 : BitVec 64) (l2' : List (BitVec 64 × Nat)), Path' LoopW.wr hold h0 lines (depth m0) l1 l2' σ2 pv sp bytes st2.data → FW m0 st2.data 1472 q0.toNat → ∀ {L : List (Nat × Nat)},
      After m0 (Kit.written g m0) s0 st1 "posix_memalign" L (l1 ++ pv.block 1 ++ l2) st2 → clear L 128 8 = true → clear L 2128 8 = true → ((reg st2.data .rax).setWidth 32 ≠ 0 ∨ q0 = 0 → ∀ st', Reaches st2 st' → (Host.refuses → RefusedExit st') → Eventually (step1 Host.exe) Q st') →
      ((reg st2.data .rax).setWidth 32 = 0 → ∀ st3, Path' LoopW.wr hold h0 lines (depth m0) l1 l2' σ2 pv sp bytes st3.data → FrSame m0 [(96, 104)] st2.data.dmem st3.data.dmem → OwnSame hold st2.data.dmem st3.data.dmem →
        SlotRegs st3.data q0 e T (reg st.data .r12) → reg st3.data .rcx = 0 → reg st3.data .rax = BitVec.ofNat 64 (T % 4) →
        (T < 4 ∧ st3.pc = Host.addrOf (k + 3503) ∨ 4 ≤ T ∧ st3.pc = Host.addrOf (k + 3491) ∧ reg st3.data .rdx = BitVec.ofNat 64 (4 * (T / 4)) ∧ reg st3.data .rsi = off q0 384) → FW m0 st3.data 96 T → Reaches s0 st3 →
        Eventually (step1 Host.exe) Q st3) → Eventually (step1 Host.exe) Q st2 := fun st2 σ2 q0 l2' P2 hq L A c1 c2 bad good ↦ by
    let vs2 : List (BitVec 64) := [0, 0, q0, reg st2.data .rax] ++ List.replicate 8 0 ++ [BitVec.ofNat 64 p, BitVec.ofNat 64 e, BitVec.ofNat 64 T]
    have hrs2 : LoopW.given.regions (ghosts m0 vs2) = frameReg m0 :: [] := rfl
    have t32 := test32 (reg st2.data .rax)
    have t64 := test64 q0
    have exit : ∀ {st3 : MachineState} {w : Want}, Got rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 σ2 lines (l1 ++ pv.block 1 ++ l2') LoopW.given (ghosts m0 vs2) k st2.data w st3 → w.dead = false →
        w.stop = some (.call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" 8757) → (Reg64.rdi, Sym.lit 128) ∈ w.regs → Host.refuses → RefusedExit st3 := fun G hd h1 h2 hr ↦ .inl ⟨(G.stop _ h1).1, by
      obtain ⟨-, -, -, r1, -⟩ := G.live hd
      rw [mem_of_allOf r1 h2]
      show BitVec.ofNat 64 128 ≠ 0
      decide, hr⟩
    have v3 : (Sym.bin .sub .W64 (.bin .add .W64 (.var 31) (.var 30)) (.lit 1)).eval (LoopW.given.envAt k (ghosts m0 vs2) st2.data) = BitVec.ofNat 64 (T - 1) := by
      show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 e) (BitVec.ofNat 64 p)) (BitVec.ofNat 64 1) = _
      rw [Lin.add_apply, ← BitVec.ofNat_add, Round.sub_apply]
      refine ofNat_of_toNat ?_
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have vq := quotS_eval (env := LoopW.given.envAt k (ghosts m0 vs2) st2.data) (T := T) rfl hT56
    have vr := restS_eval (env := LoopW.given.envAt k (ghosts m0 vs2) st2.data) (T := T) rfl
    have four : ∀ {b : Bool}, LoopW.fourC.eval (LoopW.given.envAt k (ghosts m0 vs2) st2.data) = b → b = decide (4 ≤ T) := fun {b} h ↦ by
      have h : (!CmpOp.ult.apply .W64 ((Sym.bin .sub .W64 (.bin .add .W64 (.var 31) (.var 30)) (.lit 1)).eval (LoopW.given.envAt k (ghosts m0 vs2) st2.data)) (BitVec.ofNat 64 3)) = b := h
      rw [v3, cmp_ult (by omega) (by decide) rfl] at h
      rw [← h, ← decide_not]
      exact decide_eq_decide.mpr (by omega)
    refine P2.walk H (psIn g m0) hp LoopW.given_ok (bs := []) (fs := [(1472, .var 20), (128, .var 30)]) (ms := []) ⟨rfl, rfl, rfl, rfl, rfl⟩ hrs2 (fun _ h ↦ by cases h) .nil (A.pc.trans g2) ⟨rfl, (A.regs .rbx rfl).trans r1.2.2.2.1, (A.regs .r14 rfl).trans (r1.2.2.2.2.1.trans vT), trivial⟩
      ⟨hq, A.frame.word c1 (by decide) w1.1, trivial⟩ trivial trivial trivial (c := (0, 0)) (.inl rfl) (fun w hw p hp' ↦ ?_) (Reaches.refl st2)
      ⟨fun st3 G hs3 _ ↦ bad (.inl ?_) st3 hs3 (exit G rfl rfl (.head _)), fun st3 G hs3 _ ↦ bad (.inr ?_) st3 hs3 (exit G rfl rfl (.head _)), fun st3 G hs3 _ ↦ ?_, fun st3 G hs3 hlv3 ↦ ?_, fun st3 G hs3 hlv3 ↦ ?_, trivial⟩
    · simp only [LoopW.wGiven, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> cases hp'
    · have e2 : (!CmpOp.eq.apply .W32 (BinOp.apply .and .W32 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0)) = true := G.conds.1
      rw [t32] at e2
      simpa using e2
    · have e2 : CmpOp.eq.apply .W64 (BinOp.apply .and .W64 q0 q0) (BitVec.ofNat 64 0) = true := G.conds.1
      rw [t64] at e2
      exact of_decide_eq_true e2
    · exfalso
      have := of_decide_eq_true (zeroS_eval (env := LoopW.given.envAt k (ghosts m0 vs2) st2.data) (a := .var 32) (x := T) rfl (by omega) G.conds.1).symm
      omega
    all_goals
      have e2 : (!CmpOp.eq.apply .W32 (BinOp.apply .and .W32 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0)) = false := G.conds.2.1
      rw [t32] at e2
      obtain ⟨P3, q3⟩ := hlv3 rfl
      obtain ⟨-, f3, -, r3, w3, -⟩ := G.live rfl
      have e3 := four G.conds.1
      have w96 : FW m0 st3.data 96 T := by
        have h : FW m0 st3.data 96 (BitVec.ofNat 64 T).toNat := w3.1
        rwa [nat (by omega)] at h
      have o3 : OwnSame hold st2.data.dmem st3.data.dmem := fun x hx q hq ↦ q3 q (P2.kept.own_stk H (P2.mem hx) hq) fun h ↦ (h rfl).elim
    · obtain ⟨a1, a2, a3, a4, b1, b2, b3, b4, -⟩ := r3
      refine good (by simpa using e2) st3 P3 f3 o3 ⟨b1, b2, b3, b4.trans ((A.regs .r12 rfl).trans r1.2.2.2.2.2.1)⟩ a2 (a1.trans vr) (.inr ⟨of_decide_eq_true e3.symm, G.stop _ rfl, a3.trans vq, a4.trans ?_⟩) w96 (A.reach.trans hs3)
      show BinOp.apply .add .W64 q0 (BitVec.ofNat 64 384) = _
      rw [Lin.add_apply]
    · obtain ⟨a1, a2, b1, b2, b3, b4, -⟩ := r3
      exact good (by simpa using e2) st3 P3 f3 o3 ⟨b1, b2, b3, b4.trans ((A.regs .r12 rfl).trans r1.2.2.2.2.2.1)⟩ a2 (a1.trans vr) (.inl ⟨Nat.lt_of_not_le (of_decide_eq_false e3.symm), G.stop _ rfl⟩) w96 (A.reach.trans hs3)
  have v1472 : FW m0 st1.data 1472 (0 : BitVec 64).toNat := w1.2.2.1
  refine P1.memalign H (psIn g m0) hpm hSr hop g1 (o := 1472) (i := 7) (n := 128 * T) (r1.1.trans (frame_ptr H hrs 1472)) (by decide) (by rw [r1.2.1]; rfl) (by decide) (by rw [r1.2.2.1, v7, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) (by omega) (by decide) hs1
    (fun st2 σ2 hx href P2 h2 ↦ ?_) fun st2 σ2 q0 hx hq wq P2 h2 ↦ ?_
  · -- The allocation was refused.
    refine given st2 σ2 0 l2 P2 (h2.frame.word rfl (by decide) v1472) h2 rfl rfl (fun _ st4 s4 he ↦ ?_) fun hx' ↦ absurd hx' hx
    have := h2.answered (fun v ↦ v.setWidth 32 ≠ 0) hx st4 s4
    rw [g2] at this
    exact .done _ (stop _ (lib_stop (i := 3266) (l := "posix_memalign@GOTPCREL") (f := "posix_memalign") (by decide +kernel) rfl this (he href)))
  · -- The block is there.
    have mq : (q0, 128 * T) ∈ l1 ++ pv.block 1 ++ ((q0, 128 * T) :: l2) := List.mem_append_right _ List.mem_cons_self
    have hq0 : q0 ≠ 0 := (own_live P2.kept mq).2.2.1
    refine given st2 σ2 q0 _ P2 wq h2 rfl rfl (fun h ↦ (h.elim (absurd hx) (absurd · hq0))) fun _ st3 P3 f3 o3 R3 c3 a3 h3 w3 s3 ↦ ?_
    have f12 := f1.trans (h2.frame.trans f3)
    refine cont st3 σ2 q0 p e hT.symm h1 hq P3 (f12.mono (by decide)) ((show OwnSame hold st.data.dmem st1.data.dmem from b1).trans ((h2.blocks.sub fun x hx ↦ P.mem hx).trans o3)) R3 c3 a3 h3 w3 (f3.word rfl (by decide) (h2.frame.word rfl (by decide) ?_)) (f3.word rfl (by decide) (h2.frame.word rfl (by decide) ?_)) s3
    · have h : FW m0 st1.data 128 (BitVec.ofNat 64 p).toNat := w1.1
      rwa [nat (by omega)] at h
    · rw [← frame_ptr (k := k) (st := st) H hrs 1728]
      exact w1.2.1

/-! ## The tags -/

omit [Host] in
/-- A tag that a turn leaves alone: it writes `n` bytes from the slot `c` on. -/
theorem cleared_keep {d d' : DataMem} {q : BitVec 64} {c n : Nat} (hw : q.toNat + 128 * T < 2 ^ 64) (hc : c ≤ T) (h : Cleared d q c) (hd : ∀ x, InRange q (128 * T) x → x.toNat < q.toNat + 128 * c → d'.get? x = d.get? x) (hn : n = c) : Cleared d' q n := fun w hw' ↦ by
  subst hn
  refine (h w hw').of_agree fun i hi ↦ hd _ ?_ ?_
  · rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)
  · rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
    omega

omit [Host] in
/-- A part of the block for the slots. -/
theorem slots_sub {q : BitVec 64} {o n z : Nat} (h : o + n ≤ z) : ∀ x, InRange (off q o) n x → InRange q z x := fun x hx ↦ by
  have h1 : (x - off q o).toNat < n := hx
  have e : x = q + BitVec.ofNat 64 (o + (x - off q o).toNat) := by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact eq_add_off.symm
  rw [e]; exact inRange_lt' (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- **A turn over four slots.** -/
theorem zero4_turn (H : Home') (hp : Placed productsCode k) (P : Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) {q : BitVec 64} {e c : Nat} {N : BitVec 64} (hT56 : T < 2 ^ 56) (hq : (q, 128 * T) ∈ l1 ++ l2)
    (hh : (q, 128 * T) ∉ hold) (hc : c + 4 ≤ 4 * (T / 4)) (hpc : st.pc = Host.addrOf (k + 3491)) (R : SlotRegs st.data q e T N) (C : Cleared st.data.dmem q c) (rcx : reg st.data .rcx = BitVec.ofNat 64 c) (rdx : reg st.data .rdx = BitVec.ofNat 64 (4 * (T / 4)))
    (rsi : reg st.data .rsi = off q (384 + 128 * c)) (rax : reg st.data .rax = BitVec.ofNat 64 (T % 4)) (hs : Reaches s0 st)
    (cont : ∀ st', Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data → FrSame m0 [] st.data.dmem st'.data.dmem → OwnSame hold st.data.dmem st'.data.dmem → SlotRegs st'.data q e T N → Cleared st'.data.dmem q (c + 4) →
      reg st'.data .rcx = BitVec.ofNat 64 (c + 4) → reg st'.data .rax = BitVec.ofNat 64 (T % 4) →
      (c + 4 = 4 * (T / 4) ∧ T % 4 = 0 ∧ st'.pc = Host.addrOf (k + 3512) ∨ c + 4 = 4 * (T / 4) ∧ T % 4 ≠ 0 ∧ st'.pc = Host.addrOf (k + 3503) ∨
        c + 4 < 4 * (T / 4) ∧ st'.pc = Host.addrOf (k + 3491) ∧ reg st'.data .rdx = BitVec.ofNat 64 (4 * (T / 4)) ∧ reg st'.data .rsi = off q (384 + 128 * (c + 4))) → Reaches s0 st' → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  have mid : (q, 128 * T) ∈ l1 ++ pv.block 1 ++ l2 := (List.mem_append.mp hq).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)
  have sB := own_seen H P.kept mid
  have hw : q.toNat + 128 * T < 2 ^ 64 := (own_live P.kept mid).2.2.2.2.2
  have s1 : Seen S m0 st.data.dmem (off q (128 * c), 512) := sB.part (by simp only; omega) (by decide)
  let vs : List (BitVec 64) := [off q (128 * c), 0, BitVec.ofNat 64 c, BitVec.ofNat 64 (4 * (T / 4)), BitVec.ofNat 64 (T % 4), q]
  have hrs : LoopW.zero4.regions (ghosts m0 vs) = frameReg m0 :: [(off q (128 * c), 512)] := rfl
  have vn : LoopW.nextS.eval (LoopW.zero4.envAt k (ghosts m0 vs) st.data) = BitVec.ofNat 64 (c + 4) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 4) (BitVec.ofNat 64 c) = _
    rw [Lin.add_apply, ← BitVec.ofNat_add, Nat.add_comm]
  have vc : ∀ {b : Bool}, (SBool.not (.cmp .eq .W64 (.var 21) LoopW.nextS)).eval (LoopW.zero4.envAt k (ghosts m0 vs) st.data) = b → b = decide (c + 4 ≠ 4 * (T / 4)) := fun {b} h ↦ by
    have h : (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 (4 * (T / 4))) (LoopW.nextS.eval (LoopW.zero4.envAt k (ghosts m0 vs) st.data))) = b := h
    rw [vn, cmp_eq (by omega) (by omega) rfl] at h
    rw [← h, ← decide_not]
    exact decide_eq_decide.mpr (by omega)
  have vz : ∀ {b : Bool}, (LoopW.zeroS (.var 22)).eval (LoopW.zero4.envAt k (ghosts m0 vs) st.data) = b → b = decide (T % 4 = 0) := fun h ↦ zeroS_eval rfl (by omega) h
  have hb : (off q (128 * c)).toNat = q.toNat + 128 * c := toNat_add_ofNat _ _ (by omega)
  -- The tags after the turn.
  have tags : ∀ {w : Want} {st1 : MachineState}, Got rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 σ' lines (l1 ++ pv.block 1 ++ l2) LoopW.zero4 (ghosts m0 vs) k st.data w st1 → w.dead = false → w.wrR = [(1, 0, 8), (1, 128, 136), (1, 256, 264), (1, 384, 392)] →
      w.wordsR = [(1, 0, .lit 0), (1, 128, .lit 0), (1, 256, .lit 0), (1, 384, .lit 0)] → Cleared st1.data.dmem q (c + 4) := fun {w st1} G hd h1 h2 ↦ by
    obtain ⟨-, -, q2, -, -, wR⟩ := G.live hd
    rw [h1] at q2
    rw [h2] at wR
    obtain ⟨t0, t1, t2, t3, -⟩ := wR
    have old : Cleared st1.data.dmem q c := cleared_keep hw (by omega) C (fun x hx hlt ↦ q2 x (P.kept.own_stk H mid hx) fun p hp' b' n' hb' ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hrs ▸ hb')) <;> rw [hb] <;> simp only <;> omega) rfl
    intro w hw'
    by_cases hwc : w < c
    · exact old w hwc
    obtain ⟨j, hj, rfl⟩ : ∃ j, j < 4 ∧ w = c + j := ⟨w - c, by omega, by omega⟩
    have e : off q (128 * (c + j)) = off q (128 * c) + BitVec.ofNat 64 (128 * j) := by rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
    rw [e]
    match j, hj with
    | 0, _ => exact t0 _ _ rfl
    | 1, _ => exact t1 _ _ rfl
    | 2, _ => exact t2 _ _ rfl
    | 3, _ => exact t3 _ _ rfl
  refine P.walk H (psIn g m0) hp LoopW.zero4_ok (bs := []) (fs := []) (ms := []) (c := (q, 128 * T)) ⟨rfl, rfl, rfl, rfl, rfl⟩ hrs (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact s1) (List.pairwise_singleton _ _) hpc
    ⟨rsi.trans ?_, rcx, rdx, rax, R.r8, trivial⟩ trivial trivial trivial trivial (.inr ⟨hq, hh⟩) (fun w hw' p hp' b' n' hb' x hx ↦ ?_) hs ⟨fun st1 G hs1 hlv ↦ ?_, fun st1 G hs1 hlv ↦ ?_, fun st1 G hs1 hlv ↦ ?_, trivial⟩
  · refine Eq.trans ?_ (ptr_eval 1 384).symm
    rw [base_at (i := 0) (r := (off q (128 * c), 512)) hrs rfl, off, off, BitVec.add_assoc, show BitVec.ofInt 64 384 = BitVec.ofNat 64 384 by decide +kernel, ← BitVec.ofNat_add, Nat.add_comm 384]
  · have h1 : p.1 = 1 := by
      simp only [LoopW.wZero4, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hp' <;> rcases hp' with rfl | rfl | rfl | rfl <;> rfl
    rw [h1, hrs] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    exact slots_sub (o := 128 * c) (n := 512) (by omega) x hx
  all_goals
    obtain ⟨P1, q1⟩ := hlv rfl
    obtain ⟨-, f1, -, r1, -, -⟩ := G.live rfl
    have T1 := tags G rfl rfl rfl
    have o1 : OwnSame hold st.data.dmem st1.data.dmem := fun x hx q' hq' ↦ q1 q' (P.kept.own_stk H (P.mem hx) hq') fun _ hin ↦ hh ((own_eq P.kept (P.mem hx) mid hq' hin) ▸ hx)
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := r1
    have := of_decide_eq_true (vc G.conds.1).symm
    refine cont st1 P1 f1 o1 ⟨a3, a6.2.2.2.1.trans R.rbx, a6.2.2.1.trans R.r14, a6.2.2.2.2.1.trans R.r12⟩ T1 (a5.trans vn) a4 (.inr (.inr ⟨by omega, G.stop _ rfl, a1, (a2.trans (ptr_eval 1 896)).trans ?_⟩)) hs1
    rw [base_at (i := 0) (r := (off q (128 * c), 512)) hrs rfl, off, off, BitVec.add_assoc, show BitVec.ofInt 64 896 = BitVec.ofNat 64 896 by decide +kernel, ← BitVec.ofNat_add]
    congr 2
    omega
  · obtain ⟨a3, a4, a5, a6⟩ := r1
    have h1 := of_decide_eq_false (vc G.conds.2.1).symm
    exact cont st1 P1 f1 o1 ⟨a3, a6.2.2.2.1.trans R.rbx, a6.2.2.1.trans R.r14, a6.2.2.2.2.1.trans R.r12⟩ T1 (a5.trans vn) a4 (.inl ⟨by omega, of_decide_eq_true (vz G.conds.1).symm, G.stop _ rfl⟩) hs1
  · obtain ⟨a3, a4, a5, a6⟩ := r1
    have h1 := of_decide_eq_false (vc G.conds.2.1).symm
    exact cont st1 P1 f1 o1 ⟨a3, a6.2.2.2.1.trans R.rbx, a6.2.2.1.trans R.r14, a6.2.2.2.2.1.trans R.r12⟩ T1 (a5.trans vn) a4 (.inr (.inl ⟨by omega, of_decide_eq_false (vz G.conds.1).symm, G.stop _ rfl⟩)) hs1

/-- **The turns of four slots**, with `n + 1` turns left. -/
theorem zero4_turns (H : Home') (hp : Placed productsCode k) {q : BitVec 64} {e : Nat} {N : BitVec 64} {d0 : MachineData} (hT56 : T < 2 ^ 56) (hq : (q, 128 * T) ∈ l1 ++ l2) (hh : (q, 128 * T) ∉ hold)
    (cont : ∀ st', (T % 4 = 0 ∧ st'.pc = Host.addrOf (k + 3512) ∨ T % 4 ≠ 0 ∧ st'.pc = Host.addrOf (k + 3503)) → reg st'.data .rcx = BitVec.ofNat 64 (4 * (T / 4)) → reg st'.data .rax = BitVec.ofNat 64 (T % 4) →
      Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data → FrSame m0 [] d0.dmem st'.data.dmem → OwnSame hold d0.dmem st'.data.dmem → SlotRegs st'.data q e T N → Cleared st'.data.dmem q (4 * (T / 4)) → Reaches s0 st' →
      Eventually (step1 Host.exe) Q st') : ∀ (n c : Nat) (st : MachineState), c + 4 * (n + 1) = 4 * (T / 4) → st.pc = Host.addrOf (k + 3491) → Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data → FrSame m0 [] d0.dmem st.data.dmem →
      OwnSame hold d0.dmem st.data.dmem → SlotRegs st.data q e T N → Cleared st.data.dmem q c → reg st.data .rcx = BitVec.ofNat 64 c → reg st.data .rdx = BitVec.ofNat 64 (4 * (T / 4)) → reg st.data .rsi = off q (384 + 128 * c) →
      reg st.data .rax = BitVec.ofNat 64 (T % 4) → Reaches s0 st → Eventually (step1 Host.exe) Q st
  | n, c, st, hn, hpc, P, f, o, R, C, rcx, rdx, rsi, rax, hs =>
    zero4_turn H hp P hT56 hq hh (by omega) hpc R C rcx rdx rsi rax hs fun st1 P1 f1 o1 R1 C1 rcx1 rax1 h hs1 ↦ by
      rcases h with ⟨a, b, c'⟩ | ⟨a, b, c'⟩ | ⟨a, b, c', d⟩
      · rw [a] at C1 rcx1
        exact cont st1 (.inl ⟨b, c'⟩) rcx1 rax1 P1 (f.trans f1) (o.trans o1) R1 C1 hs1
      · rw [a] at C1 rcx1
        exact cont st1 (.inr ⟨b, c'⟩) rcx1 rax1 P1 (f.trans f1) (o.trans o1) R1 C1 hs1
      · match n with
        | 0 => omega
        | n + 1 => exact zero4_turns H hp hT56 hq hh cont n (c + 4) st1 (by omega) b P1 (f.trans f1) (o.trans o1) R1 C1 rcx1 c' d rax1 hs1

set_option maxHeartbeats 1000000 in
/-- **A turn over one slot**, the slot `c` with `j` done since 3503. -/
theorem zero1_turn (H : Home') (hp : Placed productsCode k) (P : Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) {q : BitVec 64} {e c j r : Nat} {N : BitVec 64} (hT56 : T < 2 ^ 56) (hq : (q, 128 * T) ∈ l1 ++ l2)
    (hh : (q, 128 * T) ∉ hold) (hc : c + r = T) (hj : j < r) (hpc : st.pc = Host.addrOf (k + 3508)) (R : SlotRegs st.data q e T N) (C : Cleared st.data.dmem q (c + j)) (rcx : reg st.data .rcx = off q (128 * c)) (rdx : reg st.data .rdx = BitVec.ofNat 64 (128 * j))
    (rax : reg st.data .rax = BitVec.ofNat 64 (128 * r)) (hs : Reaches s0 st)
    (cont : ∀ st', Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data → FrSame m0 [] st.data.dmem st'.data.dmem → OwnSame hold st.data.dmem st'.data.dmem → SlotRegs st'.data q e T N → Cleared st'.data.dmem q (c + (j + 1)) →
      (j + 1 = r ∧ st'.pc = Host.addrOf (k + 3512) ∨ j + 1 < r ∧ st'.pc = Host.addrOf (k + 3508) ∧ reg st'.data .rcx = off q (128 * c) ∧ reg st'.data .rdx = BitVec.ofNat 64 (128 * (j + 1)) ∧ reg st'.data .rax = BitVec.ofNat 64 (128 * r)) → Reaches s0 st' →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have mid : (q, 128 * T) ∈ l1 ++ pv.block 1 ++ l2 := (List.mem_append.mp hq).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)
  have sB := own_seen H P.kept mid
  have hw : q.toNat + 128 * T < 2 ^ 64 := (own_live P.kept mid).2.2.2.2.2
  have s1 : Seen S m0 st.data.dmem (off q (128 * (c + j)), 128) := sB.part (by simp only; omega) (by decide)
  let vs : List (BitVec 64) := [off q (128 * (c + j)), 0, off q (128 * c), BitVec.ofNat 64 (128 * j), BitVec.ofNat 64 (128 * r), q]
  have hrs : LoopW.zero1.regions (ghosts m0 vs) = frameReg m0 :: [(off q (128 * (c + j)), 128)] := rfl
  have vn : (Sym.bin .sub .W64 (.var 21) (.lit 18446744073709551488)).eval (LoopW.zero1.envAt k (ghosts m0 vs) st.data) = BitVec.ofNat 64 (128 * (j + 1)) := by
    show BinOp.apply .sub .W64 (BitVec.ofNat 64 (128 * j)) (BitVec.ofNat 64 18446744073709551488) = _
    rw [Round.sub_apply]
    refine ofNat_of_toNat ?_
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have vc : ∀ {b : Bool}, (SBool.not (.cmp .eq .W64 (.var 22) (.bin .sub .W64 (.var 21) (.lit 18446744073709551488)))).eval (LoopW.zero1.envAt k (ghosts m0 vs) st.data) = b → b = decide (j + 1 ≠ r) := fun {b} h ↦ by
    have h : (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 (128 * r)) ((Sym.bin .sub .W64 (.var 21) (.lit 18446744073709551488)).eval (LoopW.zero1.envAt k (ghosts m0 vs) st.data))) = b := h
    rw [vn, cmp_eq (by omega) (by omega) rfl] at h
    rw [← h, ← decide_not]
    exact decide_eq_decide.mpr (by omega)
  have hb : (off q (128 * (c + j))).toNat = q.toNat + 128 * (c + j) := toNat_add_ofNat _ _ (by omega)
  have tags : ∀ {w : Want} {st1 : MachineState}, Got rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 σ' lines (l1 ++ pv.block 1 ++ l2) LoopW.zero1 (ghosts m0 vs) k st.data w st1 → w.dead = false → w.wrR = [(1, 0, 8)] →
      w.wordsR = [(1, 0, .lit 0)] → Cleared st1.data.dmem q (c + (j + 1)) := fun {w st1} G hd h1 h2 ↦ by
    obtain ⟨-, -, q2, -, -, wR⟩ := G.live hd
    rw [h1] at q2
    rw [h2] at wR
    have old : Cleared st1.data.dmem q (c + j) := cleared_keep hw (by omega) C (fun x hx hlt ↦ q2 x (P.kept.own_stk H mid hx) fun p hp' b' n' hb' ↦ by
      rw [List.mem_singleton.mp hp'] at hb' ⊢
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hrs ▸ hb'))
      rw [hb]; simp only; omega) rfl
    intro w hw'
    by_cases hwc : w < c + j
    · exact old w hwc
    obtain rfl : w = c + j := by omega
    have := wR.1 _ _ rfl
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  refine P.walk H (psIn g m0) hp LoopW.zero1_ok (bs := []) (fs := []) (ms := []) (c := (q, 128 * T)) ⟨rfl, rfl, rfl, rfl, rfl⟩ hrs (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact s1) (List.pairwise_singleton _ _) hpc
    ⟨rcx, rdx, rax, R.r8, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩ (.inr ⟨hq, hh⟩) (fun w hw' p hp' b' n' hb' x hx ↦ ?_) hs ⟨fun st1 G hs1 hlv ↦ ?_, fun st1 G hs1 hlv ↦ ?_, trivial⟩
  · show BinOp.apply .add .W64 (off q (128 * c)) (BitVec.ofNat 64 (128 * j)) = (LoopW.zero1.envAt k (ghosts m0 vs) st.data).base 1 + BitVec.ofInt 64 0
    rw [base_at (i := 0) (r := (off q (128 * (c + j)), 128)) hrs rfl, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero, Lin.add_apply, off, off, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
  · have h1 : p.1 = 1 := by
      simp only [LoopW.wZero1, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl <;> rw [List.mem_singleton.mp hp']
    rw [h1, hrs] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    exact slots_sub (o := 128 * (c + j)) (n := 128) (by omega) x hx
  all_goals
    obtain ⟨P1, q1⟩ := hlv rfl
    obtain ⟨-, f1, -, r1, -, -⟩ := G.live rfl
    have T1 := tags G rfl rfl rfl
    have h1 := (vc G.conds.1).symm
    have o1 : OwnSame hold st.data.dmem st1.data.dmem := fun x hx q' hq' ↦ q1 q' (P.kept.own_stk H (P.mem hx) hq') fun _ hin ↦ hh ((own_eq P.kept (P.mem hx) mid hq' hin) ▸ hx)
  · obtain ⟨a1, a2, a3, a4, a6⟩ := r1
    have := of_decide_eq_true h1
    exact cont st1 P1 f1 o1 ⟨a4, a6.2.2.2.1.trans R.rbx, a6.2.2.1.trans R.r14, a6.2.2.2.2.1.trans R.r12⟩ T1 (.inr ⟨by omega, G.stop _ rfl, a2, a3.trans vn, a1⟩) hs1
  · obtain ⟨a4, a6⟩ := r1
    have := of_decide_eq_false h1
    exact cont st1 P1 f1 o1 ⟨a4, a6.2.2.2.1.trans R.rbx, a6.2.2.1.trans R.r14, a6.2.2.2.2.1.trans R.r12⟩ T1 (.inl ⟨by omega, G.stop _ rfl⟩) hs1

/-- **The turns of one slot**, with `n + 1` turns left. -/
theorem zero1_turns (H : Home') (hp : Placed productsCode k) {q : BitVec 64} {e c r : Nat} {N : BitVec 64} {d0 : MachineData} (hT56 : T < 2 ^ 56) (hq : (q, 128 * T) ∈ l1 ++ l2) (hh : (q, 128 * T) ∉ hold) (hc : c + r = T)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 3512) → Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data → FrSame m0 [] d0.dmem st'.data.dmem → OwnSame hold d0.dmem st'.data.dmem → SlotRegs st'.data q e T N →
      Cleared st'.data.dmem q T → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : ∀ (n j : Nat) (st : MachineState), j + (n + 1) = r → st.pc = Host.addrOf (k + 3508) → Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data →
      FrSame m0 [] d0.dmem st.data.dmem → OwnSame hold d0.dmem st.data.dmem → SlotRegs st.data q e T N → Cleared st.data.dmem q (c + j) → reg st.data .rcx = off q (128 * c) → reg st.data .rdx = BitVec.ofNat 64 (128 * j) →
      reg st.data .rax = BitVec.ofNat 64 (128 * r) → Reaches s0 st → Eventually (step1 Host.exe) Q st
  | n, j, st, hn, hpc, P, f, o, R, C, rcx, rdx, rax, hs =>
    zero1_turn H hp P hT56 hq hh hc (by omega) hpc R C rcx rdx rax hs fun st1 P1 f1 o1 R1 C1 h hs1 ↦ by
      rcases h with ⟨a, b⟩ | ⟨a, b, c1, c2, c3⟩
      · rw [a, hc] at C1
        exact cont st1 b P1 (f.trans f1) (o.trans o1) R1 C1 hs1
      · match n with
        | 0 => omega
        | n + 1 => exact zero1_turns H hp hT56 hq hh hc cont n (j + 1) st1 (by omega) b P1 (f.trans f1) (o.trans o1) R1 C1 c1 c2 c3 hs1

set_option maxHeartbeats 1000000 in
/-- **The tags are cleared**: from the end of `par_tree` to 3512. -/
theorem clear_tree (H : Home') (hp : Placed productsCode k) (P : Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) {q : BitVec 64} {e : Nat} {N : BitVec 64} (hT56 : T < 2 ^ 56) (hq : (q, 128 * T) ∈ l1 ++ l2) (hh : (q, 128 * T) ∉ hold)
    (h1 : 1 ≤ T) (R : SlotRegs st.data q e T N) (rcx : reg st.data .rcx = 0) (rax : reg st.data .rax = BitVec.ofNat 64 (T % 4))
    (at4 : T < 4 ∧ st.pc = Host.addrOf (k + 3503) ∨ 4 ≤ T ∧ st.pc = Host.addrOf (k + 3491) ∧ reg st.data .rdx = BitVec.ofNat 64 (4 * (T / 4)) ∧ reg st.data .rsi = off q 384) (hs : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 3512) → Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data → FrSame m0 [] st.data.dmem st'.data.dmem → OwnSame hold st.data.dmem st'.data.dmem → SlotRegs st'.data q e T N →
      Cleared st'.data.dmem q T → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  -- The rest one by one.
  have rest : ∀ st1, T % 4 ≠ 0 → st1.pc = Host.addrOf (k + 3503) → reg st1.data .rcx = BitVec.ofNat 64 (4 * (T / 4)) → reg st1.data .rax = BitVec.ofNat 64 (T % 4) → Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st1.data →
      FrSame m0 [] st.data.dmem st1.data.dmem → OwnSame hold st.data.dmem st1.data.dmem → SlotRegs st1.data q e T N → Cleared st1.data.dmem q (4 * (T / 4)) → Reaches s0 st1 → Eventually (step1 Host.exe) Q st1 := fun st1 h4 hpc c1 a1 P1 f1 o1 R1 C1 hs1 ↦ by
    let vs : List (BitVec 64) := [0, 0, BitVec.ofNat 64 (4 * (T / 4)), 0, BitVec.ofNat 64 (T % 4), q]
    have hrs : LoopW.zeroR.regions (ghosts m0 vs) = frameReg m0 :: [] := rfl
    refine P1.walk H (psIn g m0) hp LoopW.zeroR_ok (bs := []) (fs := []) (ms := []) ⟨rfl, rfl, rfl, rfl, rfl⟩ hrs (fun _ h ↦ by cases h) .nil hpc ⟨c1, a1, R1.r8, trivial⟩ trivial trivial trivial trivial (c := (0, 0)) (.inl rfl)
      (fun w hw p hp' ↦ by rw [List.mem_singleton.mp hw] at hp'; cases hp') hs1 ⟨fun st2 G hs2 hlv ↦ ?_, trivial⟩
    obtain ⟨P2, q2⟩ := hlv rfl
    obtain ⟨-, f2, -, r2, -, -⟩ := G.live rfl
    obtain ⟨a1, a2, a3, a4, a6⟩ := r2
    have o2 : OwnSame hold st1.data.dmem st2.data.dmem := fun x hx q' hq' ↦ q2 q' (P1.kept.own_stk H (P1.mem hx) hq') fun h ↦ (h rfl).elim
    have mid : (q, 128 * T) ∈ l1 ++ pv.block 1 ++ l2 := (List.mem_append.mp hq).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)
    have hw : q.toNat + 128 * T < 2 ^ 64 := (own_live P1.kept mid).2.2.2.2.2
    have C2 : Cleared st2.data.dmem q (4 * (T / 4)) := cleared_keep hw (by omega) C1 (fun x hx _ ↦ q2 x (P1.kept.own_stk H mid hx) fun h ↦ (h rfl).elim) rfl
    refine zero1_turns H hp hT56 hq hh (c := 4 * (T / 4)) (r := T % 4) (by omega) cont (T % 4 - 1) 0 st2 (by omega) (G.stop _ rfl) P2 (f1.trans f2) (o1.trans o2)
      ⟨a4, a6.2.2.2.1.trans R1.rbx, a6.2.2.1.trans R1.r14, a6.2.2.2.2.1.trans R1.r12⟩ C2 (a2.trans ?_) a3 (a1.trans ?_) hs2
    · show BinOp.apply .add .W64 q (BinOp.apply .shl .W64 (BitVec.ofNat 64 (4 * (T / 4))) (BitVec.ofNat 64 7)) = _
      rw [Lin.add_apply, shl_apply _ (by decide), BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 7 = BitVec.ofNat 64 128 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]
    · exact (by decide : ∀ r < 4, BinOp.apply .shl .W32 (BitVec.ofNat 64 r) (BitVec.ofNat 64 7) = BitVec.ofNat 64 (128 * r)) _ (Nat.mod_lt _ (by decide))
  have none : Cleared st.data.dmem q 0 := fun _ h ↦ absurd h (Nat.not_lt_zero _)
  rcases at4 with ⟨h4, hpc⟩ | ⟨h4, hpc, rdx, rsi⟩
  · have e0 : 4 * (T / 4) = 0 := by omega
    exact rest st (by omega) hpc (by rw [e0]; exact rcx) rax P (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) R (by rw [e0]; exact none) hs
  · refine zero4_turns H hp hT56 hq hh (fun st1 h c1 a1 P1 f1 o1 R1 C1 hs1 ↦ ?_) (T / 4 - 1) 0 st (by omega) hpc P (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) R none rcx rdx rsi rax hs
    rcases h with ⟨h, pc⟩ | ⟨h, pc⟩
    · exact cont st1 pc P1 f1 o1 R1 (by rwa [show 4 * (T / 4) = T by omega] at C1) hs1
    · exact rest st1 h pc c1 a1 P1 f1 o1 R1 C1 hs1

end

end

#guard_axioms par_tree
#guard_axioms clear_tree

end ProverAsm.Bus.X64.Products.Two
