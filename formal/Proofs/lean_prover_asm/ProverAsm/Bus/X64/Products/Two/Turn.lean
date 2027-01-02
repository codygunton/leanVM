module

public import ProverAsm.Bus.X64.Products.Two.ParTree
import ProverAsm.Model.Gkr.Vertical.Message
import ProverAsm.Heavy

/-!
# A turn of the loop over the first messages, with 1024 rows or more

`vertical_turn`: from 3207 over the serial or the parallel vertical path to the next turn, or to the loop's end, with the tree's message (`msg4` of its table's round polynomial) at its place. A tree of fewer rows leaves at 3271,
where the scalar path starts.
-/

namespace ProverAsm.Bus.X64.Products.Two

open ProverAsm.Statement.TranscriptTier (VecHdr)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Statement.Transcript ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open ProverAsm.Runtime.X64.DispSite
open ProverAsm.Model.Gkr (SplitEq Msg add4 msg4 treeRound)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

public section

/-- **The vertical kernel's message is the table's**, for a tree that has no groups. -/
theorem vertical_msg {s : Layer} {u : Array E} {i : Nat} (h : ProverAsm.Model.Gkr.TreeOk s u i) (hg : s.groups = #[]) (hi : 10 ≤ i) {x : E} {vars : List E} (hv : vars.length + 1 = i) :
    ProverAsm.Model.Gkr.Vertical.message s.values s.ones (SplitEq.new vars) = msg4 (treeRound u (x :: vars)) := by
  have hr : s.rows = s.values := ProverAsm.Model.Gkr.rows_of_groups s hg
  have hn : s.logicalRows = 2 * 2 ^ vars.length := by rw [h.rows, ← hv, Nat.pow_succ]; omega
  have h1 := h.rep
  have h2 := h.table
  rw [hr, hn] at h1 h2
  rw [← h2]
  exact ProverAsm.Model.Gkr.Vertical.message_eq s.values s.ones vars x h1 (by omega)

section
variable [Host] {rt : Runtime} {S Sr Sd St : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {Q : MachineState → Prop} {l1 l2 hold : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {W : EqBufs} {t : Nat} {b : TreeBufs} {s : Layer} {u : Array E} {i : Nat} {x : E} {vars : List E}

local notation "Path'" => Kit.Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

set_option maxHeartbeats 1000000 in
/-- **A turn with the vertical kernel.** -/
theorem vertical_turn (H : Home') (hC : ProductsCall rt S σ T pool wp tb cell sc g m0) (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) (hp : Placed productsCode k) (Rt : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 readOnly)
    (hT : TablesAt m0 S productsRodata) (hVt : VtablesAt m0.dmem gkrVtables) (hsp : VMessageSpec rt St) (hSt : St + 3184 ≤ S) (hpm : PosixMemalignSpec rt Sr) (hfree : FreeSpec rt Sr) (hSr : Sr + 3184 ≤ S) (hd : DrainSpecMachine rt Sd cell sc.off)
    (hrun : VMessageRunIn rt Sd cell) (hjob : VMessageJobSpec rt Sd sc.off cell) (hbud : rt.budget ≤ Sd + drainFrame) (hSd : Sd + drainFrame + 3192 ≤ S) (P : Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) (ht : t < 3)
    (A : AtTree m0 W (SplitEq.new vars) t b s u i st.data) (hv : vars.length + 1 = i) (hpc : st.pc = Host.addrOf (k + 3207)) (hcx : reg st.data .rcx = gf m0 (1344 + 8 * t)) (hdx : reg st.data .rdx = BitVec.ofNat 64 t)
    (h14 : reg st.data .r14 = BitVec.ofNat 64 (SplitEq.new vars).loBits) (w72 : FW m0 h0 72 (tb + addrOf inTaskDtpoffLabel).toNat) (hW : ∀ x ∈ W.blocks, x ∈ hold) (hb : ∀ x ∈ b.blocks, x ∈ hold) (hs : Reaches s0 st)
    (stop : ∀ st', ProductsRefused k s0 st' → Q st')
    (scalar : ∀ st', s.logicalRows ≤ 1023 → st'.pc = Host.addrOf (k + 3271) → Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data → AtTree m0 W (SplitEq.new vars) t b s u i st'.data →
      FW m0 st'.data 368 t → FW m0 st'.data 416 (gf m0 (1344 + 8 * t)).toNat → reg st'.data .rcx = gf m0 (1808 + 104 * t) → reg st'.data .r14 = BitVec.ofNat 64 (SplitEq.new vars).loBits → Reaches s0 st' → Eventually (step1 Host.exe) Q st')
    (cont : ∀ st' st3 σ1 lines1, st'.pc = Host.addrOf (k + if t = 2 then 5067 else 3207) → Path' LoopW.wr hold h0 lines1 (depth m0) l1 l2 σ1 pv sp bytes st'.data → AtTree m0 W (SplitEq.new vars) t b s u i st3 →
      FrSame m0 [(672 + 96 * t, 672 + 96 * t + 96)] st3.dmem st'.data.dmem → OwnSame hold st3.dmem st'.data.dmem → reg st'.data .rcx = gf m0 (1344 + 8 * (t + 1)) → reg st'.data .rdx = BitVec.ofNat 64 (t + 1) →
      reg st'.data .r14 = BitVec.ofNat 64 (SplitEq.new vars).loBits → MsgAt st'.data.dmem (gf m0 (672 + 96 * t)) (msg4 (treeRound u (x :: vars))) → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  refine head_tree H hp P ht A hpc hcx hdx h14 hW hb hs scalar fun st1 hrows hv1 P1 A1 w368 w416 henv hg h12 r14 s1 ↦ ?_
  have hi : 10 ≤ i := by
    by_contra hlt
    have h1 := A.state.ok.rows
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show i ≤ 9 by omega)
    omega
  have hm := vertical_msg (x := x) A.state.ok A.groups hi hv
  have hfit := v_fits A.state.ok A.groups hi hv A.first.bits.2
  rcases hv1 with ⟨hn, pc1⟩ | ⟨hn, pc1⟩
  · refine small_tree H hop hp Rt hT hsp hSt P1 ht A1 pc1 hn hfit henv hg h12 hW hb s1 fun st2 pc2 P2 A2 kw r2 G2 s2 ↦ ?_
    rw [hm] at G2
    exact store_tree H hp P2 ht pc2 G2 (kw 368 (.inl rfl) _ w368) (kw 416 (.inr rfl) _ w416) s2 fun st3 pc3 P3 f3 o3 c3 d3 r3 M3 s3 ↦ cont st3 st2.data σ' lines pc3 P3 A2 f3 o3 c3 d3 (r3.trans (r2.trans r14)) M3 s3
  · have w72' : FW m0 st1.data 72 (tb + addrOf inTaskDtpoffLabel).toNat := P1.frame.word rfl (by decide) w72
    refine parallel_tree H hC hop hp hT hVt hpm hfree hSr hd hrun hjob hbud hSd P1 ht A1 pc1 hn hfit henv hg h12 w72' hW hb s1 stop fun st2 σ2 lines2 pc2 P2 A2 kw r2 G2 s2 ↦ ?_
    rw [hm] at G2
    exact store_tree H hp P2 ht pc2 G2 (kw 368 (.inl rfl) _ w368) (kw 416 (.inr (.inl rfl)) _ w416) s2 fun st3 pc3 P3 f3 o3 c3 d3 r3 M3 s3 ↦ cont st3 st2.data σ2 lines2 pc3 P3 A2 f3 o3 c3 d3 (r3.trans r2) M3 s3

end

end

#guard_axioms vertical_turn

end ProverAsm.Bus.X64.Products.Two
