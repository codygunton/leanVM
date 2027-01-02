module

public import ProverAsm.Bus.X64.Products.Two.Turn
public import ProverAsm.Bus.X64.Products.Two.ScalLoop
public import ProverAsm.Bus.X64.Products.Two.Odd.Row
import ProverAsm.Model.Gkr.Products.Message
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Heavy

/-!
# A turn of the loop over the first messages

`scal_turn`: a tree of fewer than 1024 rows, from 3271 over the windows (`scal_tree`), the odd last row (`odd_tree`) and the free of the coarsened runs (`drop_runs`) to the next turn. `tree_turn`: a turn for any tree (`vertical_turn`
with `scal_turn`).
-/

namespace ProverAsm.Bus.X64.Products.Two

open ProverAsm.Statement.TranscriptTier (VecHdr)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Runtime hiding windowRows
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Statement.Transcript ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open ProverAsm.Runtime.X64.DispSite
open ProverAsm.Bus.X64.Coarsen (CoarsenAbort)
open ProverAsm.Model.Gkr (SplitEq Msg add4 msg4 treeRound coarsen)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

@[expose] public section

namespace ScalW

/-- **The coarsened runs are freed** (4824): ghosts 20 and 21 are the capacity and the address. Region 1 is the GOT slot. -/
def drop : Cut2 where
  i := 4824
  rs := [(17, frameSize), (18, 8)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 992 (.var 20), fw 1000 (.var 21), ⟨1, 0, 8, .label "free"⟩]
  labels := [(gotLabel "free", 1)]
  ro := [1]
  ret := 4830

/-- After the call (4830). -/
def dropped : Cut2 where
  i := 4830
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8)]
  words := []

/-- What the walk from `drop` gives: no block, or the call. -/
def wDrop : List Want :=
  [{ stop := some (.at 3192), conds := [(.cmp .eq .W64 (.var 20) (.lit 0), true)], regs := LoopW.three }, { call := true, stop := some (.call "free" 4830), conds := [(.cmp .eq .W64 (.var 20) (.lit 0), false)], regs := (.rdi, .var 21) :: LoopW.three }]

/-- What the walk from `dropped` gives. -/
def wDropped : List Want := [{ stop := some (.at 3192), regs := LoopW.three }]

end ScalW

/-- The message of a tree by rows, as the model has it. -/
def scalMsg (T : Nat) (s : Layer) (eq : SplitEq) : Msg :=
  if s.values.size / 4 % 2 = 0 then fullMsg T s eq else add4 (fullMsg T s eq) (Odd.rowMsg eq s.values (s.values.size / 8))

end

public section

theorem ScalW.drop_ok : walkOk ProverX64V3Clmul.Bus.GkrProveProductsWith.code ProverX64V3Clmul.Bus.GkrProveProductsWith.jumpTargets [3192] ScalW.drop ScalW.wDrop = true ∧ stays LoopW.wr ScalW.wDrop = true := by decide +kernel

theorem ScalW.dropped_ok : walkOk ProverX64V3Clmul.Bus.GkrProveProductsWith.code ProverX64V3Clmul.Bus.GkrProveProductsWith.jumpTargets [3192] ScalW.dropped ScalW.wDropped = true ∧ stays LoopW.wr ScalW.wDropped = true := by decide +kernel

/-- The block of a tree's scalars is one of the tree's. -/
theorem values_block {b : TreeBufs} {x : BitVec 64 × Nat} (hx : x ∈ (Buf.mk b.vp b.vcap).block 24) : x ∈ b.toLayerBufs.blocks := by
  rw [Buf.block] at hx
  split at hx
  · cases hx
  · rename_i h0
    rw [List.mem_singleton.mp hx]
    exact List.mem_filter.mpr ⟨List.mem_cons_self, decide_eq_true (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero h0))⟩

/-- **The message by rows is the table's**, for a tree that has no groups. -/
theorem scal_msg (T : Nat) {s : Layer} {u : Array E} {i : Nat} (h : ProverAsm.Model.Gkr.TreeOk s u i) (hg : s.groups = #[]) {x : E} {vars : List E} (hv : vars.length + 1 = i) : scalMsg T s (SplitEq.new vars) = msg4 (treeRound u (x :: vars)) := by
  have hr : s.rows = s.values := ProverAsm.Model.Gkr.rows_of_groups s hg
  have hn : s.logicalRows = 2 * 2 ^ vars.length := by rw [h.rows, ← hv, Nat.pow_succ]; omega
  have h1 := h.rep
  have h2 := h.table
  rw [hr] at h1 h2
  rw [← h2, ← ProverAsm.Model.Gkr.roundMessageScalar_eq T s vars x h1 h.sorted hn]
  have e : s.values.size / 4 / 2 = s.values.size / 8 := Nat.div_div_eq_div_mul _ _ _
  unfold scalMsg fullMsg Odd.rowMsg ProverAsm.Model.Gkr.LayerState.roundMessageScalar
  simp only [e]
  rfl

section
variable [Host] {rt : Runtime} {S Sr Sc Sm : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {Q : MachineState → Prop} {l1 l2 hold : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {W : EqBufs} {t : Nat} {b : TreeBufs} {s : Layer} {u : Array E} {i : Nat} {x : E} {vars : List E} {c : Buf}

local notation "Path'" => Kit.Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

set_option maxHeartbeats 1000000 in
/-- **The coarsened runs are freed** (4824 to 3192). -/
theorem drop_runs (H : Home') (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) (hp : Placed productsCode k) (hfree : FreeSpec rt Sr) (hSr : Sr + 3184 ≤ S) (P : Path' LoopW.wr hold h0 lines (depth m0) l1 (c.block 16 ++ l2) σ' pv sp bytes st.data)
    (hh : ∀ b ∈ hold, b ∈ l1 ++ l2) (hpc : st.pc = Host.addrOf (k + 4824)) {n : Nat} (hc : c.At st.data.dmem (gf m0 992) n) (hs : Reaches s0 st)
    (cont : ∀ st' σ1, st'.pc = Host.addrOf (k + 3192) → Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ1 pv sp bytes st'.data → FrSame m0 [] st.data.dmem st'.data.dmem → OwnSame hold st.data.dmem st'.data.dmem → reg st'.data .r14 = reg st.data .r14 →
      Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hfr : "free" ∈ runtimeSyms := by decide
  have w0 : FW m0 st.data 992 c.cap := ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt hc.cap
  have w1 : FW m0 st.data 1000 c.ptr.toNat := by
    have := ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt hc.ptr
    rwa [off, ← gf_add] at this
  have hcap : c.cap < 2 ^ 64 := hc.small.trans (by decide)
  let vs : List (BitVec 64) := [gotAddr "free", 0, BitVec.ofNat 64 c.cap, c.ptr]
  have hrs : ScalW.drop.regions (ghosts m0 vs) = frameReg m0 :: [(gotAddr "free", 8)] := rfl
  have b1 : (ScalW.drop.envAt k (ghosts m0 vs) st.data).base 1 = gotAddr "free" := base_at (i := 0) hrs rfl
  have cap0 : ∀ {z : Bool}, CmpOp.eq.apply .W64 (BitVec.ofNat 64 c.cap) (BitVec.ofNat 64 0) = z → z = decide (c.cap = 0) := fun h ↦ cmp_eq hcap (by decide) h
  refine P.walk H (psIn g m0) hp ScalW.drop_ok (bs := []) (xs := []) (fs := [(992, .var 20), (1000, .var 21)]) (ms := [⟨1, 0, 8, .label "free"⟩]) ⟨rfl, rfl, rfl, rfl, rfl⟩ hrs (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H P.kept hfr)
    (List.pairwise_singleton _ _) hpc trivial ⟨by show FW _ _ _ (BitVec.ofNat 64 c.cap).toNat; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap]; exact w0, w1, trivial⟩ ⟨?_, trivial⟩ ⟨b1, trivial⟩ trivial (c := (0, 0)) (.inl rfl) (no_block (by decide +kernel)) hs
    ⟨fun st1 G hs1 hlv ↦ ?_, fun st1 G hs1 hlv ↦ ?_, trivial⟩
  · simp only [b1]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact got_label P.kept hfr
  · obtain ⟨P1, q1⟩ := hlv rfl
    obtain ⟨-, f1, -, r1, -, -⟩ := G.live rfl
    have hb : c.block 16 = [] := by rw [Buf.block, ite_eq_left (by rw [of_decide_eq_true (cap0 G.conds.1).symm])]
    rw [hb, List.nil_append] at P1
    exact cont st1 σ' (G.stop _ rfl) P1 f1 (fun x hx y hy ↦ q1 y (P.kept.own_stk H (P.mem hx) hy) fun h ↦ (h rfl).elim) r1.2.2.1 hs1
  · obtain ⟨P1, q1⟩ := hlv rfl
    obtain ⟨-, f1, -, r1, -, -⟩ := G.live rfl
    obtain ⟨p1, p2⟩ := G.stop _ rfl
    have h0 : c.cap ≠ 0 := of_decide_eq_false (cap0 G.conds.1).symm
    have hb : c.block 16 = [(c.ptr, 16 * c.cap)] := by rw [Buf.block, ite_eq_right (by omega)]
    rw [hb, List.singleton_append] at P1
    have o1 : OwnSame hold st.data.dmem st1.data.dmem := fun x hx y hy ↦ q1 y (P.kept.own_stk H (P.mem hx) hy) fun h ↦ (h rfl).elim
    refine P1.free_call H (psIn g m0) hfree hSr p1 r1.1 (fun _ h ↦ h) hh hop hs1 fun st2 σ2 hpc2 P2 f2 o2 r2 hs2 ↦ ?_
    have hrs3 : ScalW.dropped.regions (ghosts m0 []) = frameReg m0 :: [] := rfl
    refine P2.walk H (psIn g m0) hp ScalW.dropped_ok (bs := []) (xs := []) (fs := []) (ms := []) ⟨rfl, rfl, rfl, rfl, rfl⟩ hrs3 (fun _ h ↦ by cases h) .nil (hpc2.trans p2) trivial trivial trivial trivial trivial
      (c := (0, 0)) (.inl rfl) (no_block (by decide +kernel)) hs2 ⟨fun st3 G3 hs3 hlv3 ↦ ?_, trivial⟩
    obtain ⟨P3, q3⟩ := hlv3 rfl
    obtain ⟨-, f3, -, r3, -, -⟩ := G3.live rfl
    exact cont st3 σ2 (G3.stop _ rfl) P3 (f1.trans (f2.trans f3)) (o1.trans (OwnSame.trans (fun x hx ↦ o2 x (P2.mem hx)) fun x hx y hy ↦ q3 y (P2.kept.own_stk H (P2.mem hx) hy) fun h ↦ (h rfl).elim))
      (r3.2.2.1.trans ((r2 .r14 rfl).trans r1.2.2.2.1)) hs3

set_option maxHeartbeats 1000000 in
/-- **The odd last row, if there is one** (4094 to 4824): the gathered message is the tree's. -/
theorem odd_tree (H : Home') (hp : Placed productsCode k) (Rt : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 readOnly) (hT : TablesAt m0 S productsRodata) (h13 : reg h0 .r13 = BitVec.ofNat 64 576460752303423488)
    (P : Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) (ht : t < 3) (A : AtTree m0 W (SplitEq.new vars) t b s u i st.data) (hv : vars.length + 1 = i) (hpc : st.pc = Host.addrOf (k + 4094)) (hrows : s.logicalRows ≤ 1023)
    (F : FullAt m0 T (SplitEq.new vars) t s c st.data) (hW : ∀ x ∈ W.blocks, x ∈ hold) (hb : ∀ x ∈ b.blocks, x ∈ hold) (hs : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 4824) → Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data → FrSame m0 (Odd.rowL ++ Odd.sumL) st.data.dmem st'.data.dmem → OwnSame (l1 ++ pv.block 1 ++ l2) st.data.dmem st'.data.dmem →
      reg st'.data .r14 = BitVec.ofNat 64 (SplitEq.new vars).loBits → Gathered m0 st'.data (scalMsg T s (SplitEq.new vars)) → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hr : s.rows = s.values := ProverAsm.Model.Gkr.rows_of_groups s A.groups
  obtain ⟨h4, hsz, -⟩ := A.state.ok.rep
  rw [hr] at h4 hsz
  have hn2 : s.logicalRows = 2 * 2 ^ vars.length := by rw [A.state.ok.rows, ← hv, Nat.pow_succ]; omega
  have St := stored_of A.state A.small A.groups
  have w : ∀ {o v : Nat}, UsizeAt st.data.dmem (off (gf m0 (1808 + 104 * t)) o) v → FW m0 st.data (1808 + 104 * t + o) v := fun h ↦ by
    have := ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h
    rwa [off, ← gf_add] at this
  obtain ⟨⟨⟨c0, -, hvp, -, -⟩, -⟩, -⟩ := A.state.layer
  have lt : ∀ {o v : Nat}, FW m0 st.data o v → v < 2 ^ 64 := fun h ↦ h.2 ▸ wordOf_lt_pow _ _ 8
  have cov : s.values.size / 4 % 2 = 1 → s.values.size / 8 % 2 ^ (SplitEq.new vars).loBits < (SplitEq.new vars).lo.size ∧ s.values.size / 8 / 2 ^ (SplitEq.new vars).loBits < (SplitEq.new vars).hi.size := fun h ↦
    new_covers (n := s.values.size / 8 + 1) (by omega) _ (Nat.lt_succ_self _)
  refine Odd.odd_first H hp P ht hpc (n := s.values.size) (b := (SplitEq.new vars).loBits) (by omega) h4 A.first.bits.2 (lt A.first.lo.2) (fun h ↦ (cov h).1) F.rbx F.r14 F.pairs F.state (w hvp) A.first.lo.1 A.first.lo.2 A.first.mask hs
    (fun st1 h0' pc1 P1 f1 o1 r1 s1 ↦ ?_) fun st1 h1' pc1 P1 f1 o1 R1 s1 ↦ ?_
  · refine cont st1 pc1 P1 (f1.mono rfl) o1 r1 ?_ s1
    rw [scalMsg, ite_eq_left h0']
    exact fun j hj ↦ f1.word ((by decide : ∀ i < 12, clear [] (LoopW.accOff.getD i 0) 8 = true) j hj) ((by decide : ∀ i < 12, LoopW.accOff.getD i 0 + 8 ≤ 3072) j hj) (F.msg j hj)
  · have inh : ∀ x ∈ hold, x ∈ l1 ++ pv.block 1 ++ l2 := fun x hx ↦ P.mem hx
    have A1 := A.keep (m' := st1.data) ht (f1.mono (by decide)) (o1.sub inh) hW hb
    have St1 := stored_of A1.state A1.small A1.groups
    have G1 : Gathered m0 st1.data (fullMsg T s (SplitEq.new vars)) := fun j hj ↦ f1.word ((by decide : ∀ i < 12, clear Odd.rowL (LoopW.accOff.getD i 0) 8 = true) j hj) ((by decide : ∀ i < 12, LoopW.accOff.getD i 0 + 8 ≤ 3072) j hj) (F.msg j hj)
    have mW : ∀ x ∈ W.lo.block 24 ++ W.hi.block 24, x ∈ hold := fun x hx ↦ hW x (List.mem_append_left _ hx)
    refine Odd.odd_row (M := fullMsg T s (SplitEq.new vars)) (c := Buf.mk b.vp b.vcap) H hp P1 Rt hT pc1 h13
      ⟨⟨rfl, by omega, by omega⟩, ⟨St1.values, St1.vcap, fun x hx ↦ hb x (List.mem_append_left _ (values_block hx))⟩, ⟨A1.first.weights.lo.2, A1.first.weights.lo.1.le, fun x hx ↦ mW x (List.mem_append_left _ hx)⟩,
        ⟨A1.first.weights.hi.2, A1.first.weights.hi.1.le, fun x hx ↦ mW x (List.mem_append_right _ hx), lt A.first.hi.2⟩, A1.first.hi, A1.first.bits, cov h1', G1⟩ R1 s1 fun st2 pc2 P2 f2 o2 r2 G2 s2 ↦ ?_
    refine cont st2 pc2 P2 (f1.trans f2) (o1.trans o2) r2 ?_ s2
    rw [scalMsg, ite_eq_right (by omega)]
    exact G2

set_option maxHeartbeats 1000000 in
/-- **A turn by rows**, from 3271. -/
theorem scal_turn (H : Home') (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) (hp : Placed productsCode k) (Rt : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 readOnly) (hT : TablesAt m0 S productsRodata) (hfew : FewThreads T)
    (hsp : RmsSpec Sm) (hSm : Sm + 3184 ≤ S) (hco : CoarsenAbort rt Sc) (hSc : Sc + 3184 ≤ S) (hfree : FreeSpec rt Sr) (hSr : Sr + 3184 ≤ S) (h13 : reg h0 .r13 = BitVec.ofNat 64 576460752303423488)
    (P : Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) (ht : t < 3) (A : AtTree m0 W (SplitEq.new vars) t b s u i st.data) (hv : vars.length + 1 = i) (hpc : st.pc = Host.addrOf (k + 3271)) (hrows : s.logicalRows ≤ 1023)
    (hcx : reg st.data .rcx = gf m0 (1808 + 104 * t)) (h14 : reg st.data .r14 = BitVec.ofNat 64 (SplitEq.new vars).loBits) (w368 : FW m0 st.data 368 t) (w416 : FW m0 st.data 416 (gf m0 (1344 + 8 * t)).toNat)
    (hW : ∀ x ∈ W.blocks, x ∈ hold) (hb : ∀ x ∈ b.blocks, x ∈ hold) (hs : Reaches s0 st) (stop : ∀ st', ProductsRefused k s0 st' → Q st')
    (cont : ∀ st' σ1 lines1, st'.pc = Host.addrOf (k + if t = 2 then 5067 else 3207) → Path' (LoopW.wrT t) hold h0 lines1 (depth m0) l1 l2 σ1 pv sp bytes st'.data → reg st'.data .rcx = gf m0 (1344 + 8 * (t + 1)) →
      reg st'.data .rdx = BitVec.ofNat 64 (t + 1) → reg st'.data .r14 = BitVec.ofNat 64 (SplitEq.new vars).loBits → MsgAt st'.data.dmem (gf m0 (672 + 96 * t)) (msg4 (treeRound u (x :: vars))) → Reaches s0 st' → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  refine scal_tree H hop hp Rt hT hfew hsp hSm hco hSc P ht A hv hpc hrows hcx h14 hW hb hs stop fun st1 σ1 c pc1 P1 A1 kw F s1 ↦ ?_
  refine odd_tree H hp Rt hT h13 P1 ht A1 hv pc1 hrows F hW hb s1 fun st2 pc2 P2 f2 _ r2 G2 s2 ↦ ?_
  refine drop_runs H hop hp hfree hSr P2 P.sub pc2 (F.runs.keep (f2.ag (by decide) (by decide))) s2 fun st3 σ3 pc3 P3 f3 _ r3 s3 ↦ ?_
  have G3 : Gathered m0 st3.data (msg4 (treeRound u (x :: vars))) := by
    rw [← scal_msg T A.state.ok A.groups hv]
    exact fun j hj ↦ f3.word ((by decide : ∀ i < 12, clear [] (LoopW.accOff.getD i 0) 8 = true) j hj) ((by decide : ∀ i < 12, LoopW.accOff.getD i 0 + 8 ≤ 3072) j hj) (G2 j hj)
  have f23 := f2.trans f3
  exact store_tree H hp P3 ht pc3 G3 (f23.word (by decide) (by decide) (kw 368 (.inl rfl) _ w368)) (f23.word (by decide) (by decide) (kw 416 (.inr rfl) _ w416)) s3 fun st4 pc4 P4 c4 d4 r4 M4 s4 ↦
    cont st4 σ3 lines pc4 P4 c4 d4 (r4.trans (r3.trans r2)) M4 s4

end

end

#guard_axioms scal_turn

end ProverAsm.Bus.X64.Products.Two
