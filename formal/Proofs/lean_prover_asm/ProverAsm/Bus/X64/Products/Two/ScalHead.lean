module

public import ProverAsm.Bus.X64.Products.Two.ScalFacts
public import ProverAsm.Bus.X64.Products.Kit.PathCoarsen
public import ProverAsm.Bus.X64.Products.Kit.PathDiv
import ProverAsm.Bus.X64.Products.Two.RunsFacts
import ProverAsm.Bus.X64.Products.Chunks.Arith
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Heavy

/-!
# The first message of a tree, by rows: up to the loop over the windows

`scal_head`: from 3271 over the call of `coarsen` and the two divisions to the loop (3438), or to the odd last row (4094) if there is no full pair of rows.
-/

namespace ProverAsm.Bus.X64.Products.Two

open ProverAsm.Statement.TranscriptTier (VecHdr)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Runtime hiding windowRows
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Statement.Transcript ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open ProverAsm.Bus.X64.Products.ChunksArith (shr_or_eq_zero lt_of_or_lt div64_apply div32_apply low_ne_zero32 low_ne_zero64)
open ProverAsm.Bus.X64.Coarsen (CoarsenAbort)
open ProverAsm.Model.Gkr (SplitEq Msg add4 windowRows coarsen)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The ranges of the frame that the scalar path writes before the loop. -/
def headL : List (Nat × Nat) := [(96, 104), (128, 136), (648, 656), (992, 1016), (1088, 1184), (1416, 1424), (1728, 1768), (2312, 2320), (2336, 2376)]

/-- The ranges that are written after the call of `coarsen`. -/
def afterL : List (Nat × Nat) := [(128, 136), (648, 656), (1088, 1184), (1728, 1768), (2336, 2376)]

end

public section

/-- The three divisions. -/
theorem div_code : productsCode[3417]? = some (divDir .W32 .r12) ∧ productsCode[3343]? = some (divDir .W32 .rcx) ∧ productsCode[3297]? = some (divDir .W64 .rcx) := by decide +kernel

theorem divKeeps_mem : ∀ r ∈ [Reg64.rcx, .rbx, .r12, .r14, .r15], r ∈ divKeeps := by simp [divKeeps]

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {Q : MachineState → Prop} {l1 l2 hold : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {W : EqBufs} {eq : SplitEq} {t : Nat} {b : TreeBufs} {s : Layer} {u : Array E} {i : Nat}

local notation "Path'" => Kit.Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

omit [Host] in
theorem nat64 {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- A walk that writes the frame alone leaves the blocks. -/
theorem own_walk (H : Home') {lines : Nat → BitVec 64 × Nat} {m m' : MachineData} (P1 : Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes m)
    (q1 : ∀ q, ¬ scratchRet m0 S q → (([] : List (Nat × Nat × Nat)) ≠ [] → ¬ InRange (0 : BitVec 64) 0 q) → m'.dmem.get? q = m.dmem.get? q) : OwnSame (l1 ++ pv.block 1 ++ l2) m.dmem m'.dmem :=
  fun _ hx q hq ↦ q1 q (P1.kept.own_stk H hx hq) fun h ↦ (h rfl).elim

set_option maxHeartbeats 2000000 in
/-- **From the number of the windows to the loop.** -/
theorem scal_tail (H : Home') (hp : Placed productsCode k) {fp R n : Nat} (hfp : fp < 2 ^ 11) (hR : 0 < R ∧ R ≤ 2 ^ 10) (hn : n ≤ 16383) {i0 : Nat} (hi0 : i0 = 3373 ∨ i0 = 3418) {st4 : MachineState} (pc4 : st4.pc = Host.addrOf (k + i0)) (P4 : Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st4.data)
    (f4 : FrSame m0 afterL st.data.dmem st4.data.dmem) (o4 : OwnSame (l1 ++ pv.block 1 ++ l2) st.data.dmem st4.data.dmem) (h14 : reg st4.data .r14 = reg st.data .r14) (hb4 : reg st4.data .rbx = BitVec.ofNat 64 n) (w648 : FW m0 st4.data 648 R)
    (henv : ∀ j < 5, FW m0 st4.data (1728 + 8 * j) (gf m0 ([648, 1416, 992, 1216, 2312].getD j 0)).toNat) (ha : reg st4.data .rax = BitVec.ofNat 64 ((fp + R - 1) / R)) (h12 : reg st4.data .r12 = BitVec.ofNat 64 R)
    (hc : reg st4.data .rcx = BitVec.ofNat 64 (fp + R - 1)) (s4 : Reaches s0 st4)
    (cont : ∀ st', (0 < fp ∧ st'.pc = Host.addrOf (k + 3438) ∧ reg st'.data .r15 = 0 ∧ reg st'.data .r12 = BitVec.ofNat 64 ((fp + R - 1) / R) ∨ fp = 0 ∧ st'.pc = Host.addrOf (k + 4094)) →
      Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data → FrSame m0 afterL st.data.dmem st'.data.dmem → OwnSame (l1 ++ pv.block 1 ++ l2) st.data.dmem st'.data.dmem → reg st'.data .r14 = reg st.data .r14 →
      reg st'.data .rbx = BitVec.ofNat 64 n → FW m0 st'.data 648 R → (∀ j < 5, FW m0 st'.data (2336 + 8 * j) (gf m0 ([648, 1416, 992, 1216, 2312].getD j 0)).toNat) →
      (∀ j < 12, FW m0 st'.data (LoopW.accOff.getD j 0) 0) → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st4 := by
  let vs : List (BitVec 64) := [0, 0, BitVec.ofNat 64 n, 0, BitVec.ofNat 64 ((fp + R - 1) / R), 0, BitVec.ofNat 64 R, BitVec.ofNat 64 (fp + R - 1)]
  have hok : walkOk ProverX64V3Clmul.Bus.GkrProveProductsWith.code ProverX64V3Clmul.Bus.GkrProveProductsWith.jumpTargets [3377, 3438, 4094] (ScalW.count i0) ScalW.wCount = true ∧ stays LoopW.wr ScalW.wCount = true := by
    rcases hi0 with rfl | rfl
    exacts [ScalW.count_ok, ScalW.count32_ok]
  have hrs : (ScalW.count i0).regions (ghosts m0 vs) = frameReg m0 :: [] := rfl
  have few : ∀ {x : Bool}, (SBool.or (.cmp .ult .W64 (.var 20) (.lit 16383)) (.cmp .eq .W64 (.var 20) (.lit 16383))).eval ((ScalW.count i0).envAt k (ghosts m0 vs) st4.data) = x → x = true := fun {x} h ↦ by
    rw [leC_eval (env := (ScalW.count i0).envAt k (ghosts m0 vs) st4.data) (a := .var 20) (x := n) rfl (by omega) (by decide) h]
    exact decide_eq_true hn
  have none' : ∀ {x : Bool}, (SBool.and (.not (.cmp .ult .W64 (.var 24) (.var 25))) (.not (.cmp .eq .W64 (.var 24) (.var 25)))).eval ((ScalW.count i0).envAt k (ghosts m0 vs) st4.data) = x → x = decide (fp = 0) := fun {x} h ↦ by
    have h : ((!CmpOp.ult.apply .W64 (BitVec.ofNat 64 R) (BitVec.ofNat 64 (fp + R - 1))) && !CmpOp.eq.apply .W64 (BitVec.ofNat 64 R) (BitVec.ofNat 64 (fp + R - 1))) = x := h
    rw [cmp_ult (by omega) (by omega) rfl, cmp_eq (by omega) (by omega) rfl] at h
    rw [← h, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  have envE : ∀ j < 5, ((ScalW.envS.getD j (.lit 0)).eval ((ScalW.count i0).envAt k (ghosts m0 vs) st4.data)) = gf m0 ([648, 1416, 992, 1216, 2312].getD j 0) := fun j hj ↦ by
    match j, hj with
    | 0, _ => exact frame_ptr (k := k) (st := st4) H hrs 648
    | 1, _ => exact frame_ptr (k := k) (st := st4) H hrs 1416
    | 2, _ => exact frame_ptr (k := k) (st := st4) H hrs 992
    | 3, _ => exact frame_ptr (k := k) (st := st4) H hrs 1216
    | 4, _ => exact frame_ptr (k := k) (st := st4) H hrs 2312
  have envF : ∀ j < 5, WordAt st4.data.dmem (gf m0 (1728 + 8 * j)) 8 ((ScalW.envS.getD j (.lit 0)).eval ((ScalW.count i0).envAt k (ghosts m0 vs) st4.data)).toNat := fun j hj ↦ by rw [envE j hj]; exact henv j hj
  refine P4.walk H (psIn g m0) hp hok (bs := [(1088, 32), (1120, 32), (1152, 32), (2336, 32)]) (xs := [(.rbx, .var 20), (.rax, .var 22), (.r12, .var 24), (.rcx, .var 25)]) ⟨rfl, rfl, rfl, rfl, by decide⟩ hrs (fun _ h ↦ by cases h) .nil pc4
    ⟨hb4, ha, h12, hc, trivial⟩ (fs := [(1728, .ptr 0 656), (1736, .ptr 0 1424), (1744, .ptr 0 1000), (1752, .ptr 0 1224), (1760, .ptr 0 2320)]) (ms := [])
      ⟨envF 0 (by decide), envF 1 (by decide), envF 2 (by decide), envF 3 (by decide), envF 4 (by decide), trivial⟩ trivial trivial trivial (c := (0, 0)) (.inl rfl) (fun w hw p hp' ↦ ?_) s4
    ⟨fun st5 G _ _ ↦ ?_, fun st5 G _ _ ↦ ?_, fun st5 G s5 hlv ↦ ?_, fun st5 G s5 hlv ↦ ?_, trivial⟩
  · simp only [ScalW.wCount, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> cases hp'
  · exact absurd (few G.conds.1) (by decide)
  · exfalso
    have h : ((!CmpOp.ult.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 16383)) && !CmpOp.eq.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 16383)) = true := G.conds.1
    rw [cmp_ult (by omega) (by omega) rfl, cmp_eq (by omega) (by omega) rfl] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    omega
  all_goals
    obtain ⟨P5, q5⟩ := hlv rfl
    obtain ⟨-, f5, -, r5, w5, -⟩ := G.live rfl
    obtain ⟨w5z, w5e⟩ := ScalW.countW_get w5
    have hz : ∀ j < 12, FW m0 st5.data (LoopW.accOff.getD j 0) 0 := w5z
    have he : ∀ j < 5, FW m0 st5.data (2336 + 8 * j) (gf m0 ([648, 1416, 992, 1216, 2312].getD j 0)).toNat := fun j hj ↦ by
      have h := w5e j hj
      rw [← envE j hj]
      exact h
    have hc0 := none' G.conds.1
  · refine cont st5 (.inr ⟨of_decide_eq_true hc0.symm, G.stop _ rfl⟩) P5 ((f4.trans f5).mono (by decide)) (o4.trans (own_walk H P4 q5)) (r5.2.2.1.trans h14) r5.2.2.2.1 (f5.word rfl (by decide) w648) he hz s5
  · refine cont st5 (.inl ⟨Nat.pos_of_ne_zero (of_decide_eq_false hc0.symm), G.stop _ rfl, r5.2.1, r5.1⟩) P5 ((f4.trans f5).mono (by decide)) (o4.trans (own_walk H P4 q5)) (r5.2.2.2.2.1.trans h14) r5.2.2.2.2.2.1 (f5.word rfl (by decide) w648) he hz s5

set_option maxHeartbeats 2000000 in
/-- **From the rows of a window to the loop.** -/
theorem scal_mid (H : Home') (hp : Placed productsCode k) {fp R n : Nat} (hfp : fp < 2 ^ 11) (hR : 0 < R ∧ R ≤ 2 ^ 10) (hn : n ≤ 16383) {st3 : MachineState} (pc3 : st3.pc = Host.addrOf (k + 3365)) (P3 : Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st3.data) (f3 : FrSame m0 afterL st.data.dmem st3.data.dmem)
    (o3 : OwnSame (l1 ++ pv.block 1 ++ l2) st.data.dmem st3.data.dmem) (h14 : reg st3.data .r14 = reg st.data .r14) (hb3 : reg st3.data .rbx = BitVec.ofNat 64 n) (h153 : reg st3.data .r15 = BitVec.ofNat 64 fp) (w648 : FW m0 st3.data 648 R)
    (henv : ∀ j < 5, FW m0 st3.data (1728 + 8 * j) (gf m0 ([648, 1416, 992, 1216, 2312].getD j 0)).toNat) (h12 : reg st3.data .r12 = BitVec.ofNat 64 R) (s3 : Reaches s0 st3)
    (cont : ∀ st', (0 < fp ∧ st'.pc = Host.addrOf (k + 3438) ∧ reg st'.data .r15 = 0 ∧ reg st'.data .r12 = BitVec.ofNat 64 ((fp + R - 1) / R) ∨ fp = 0 ∧ st'.pc = Host.addrOf (k + 4094)) →
      Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data → FrSame m0 afterL st.data.dmem st'.data.dmem → OwnSame (l1 ++ pv.block 1 ++ l2) st.data.dmem st'.data.dmem → reg st'.data .r14 = reg st.data .r14 →
      reg st'.data .rbx = BitVec.ofNat 64 n → FW m0 st'.data 648 R → (∀ j < 5, FW m0 st'.data (2336 + 8 * j) (gf m0 ([648, 1416, 992, 1216, 2312].getD j 0)).toNat) →
      (∀ j < 12, FW m0 st'.data (LoopW.accOff.getD j 0) 0) → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st3 := by
  let vs : List (BitVec 64) := [0, 0, BitVec.ofNat 64 n, BitVec.ofNat 64 fp, 0, 0, BitVec.ofNat 64 R]
  have hrs : ScalW.pairs.regions (ghosts m0 vs) = frameReg m0 :: [] := rfl
  have hsum := sumS_eval (env := ScalW.pairs.envAt k (ghosts m0 vs) st3.data) (n := fp) (R := R) rfl rfl hR.1 (by omega) (by omega)
  have hlow : ∀ {x : Bool}, (SBool.cmp .eq .W64 (.bin .shr .W64 ScalW.sumS (.lit 32)) (.lit 0)).eval (ScalW.pairs.envAt k (ghosts m0 vs) st3.data) = x → x = true := fun {x} h ↦ by
    have h : CmpOp.eq.apply .W64 (BinOp.apply .shr .W64 (ScalW.sumS.eval (ScalW.pairs.envAt k (ghosts m0 vs) st3.data)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = x := h
    rw [hsum, shr_ofNat (by omega) (by decide), Nat.div_eq_of_lt (by omega)] at h
    rw [← h]; decide
  refine P3.walk H (psIn g m0) hp ScalW.pairs_ok (bs := []) (xs := [(.rbx, .var 20), (.r15, .var 21), (.r12, .var 24)]) ⟨rfl, rfl, rfl, rfl, rfl⟩ hrs (fun _ h ↦ by cases h) .nil pc3 ⟨hb3, h153, h12, trivial⟩ (fs := []) (ms := []) trivial trivial trivial trivial
    (c := (0, 0)) (.inl rfl) (fun w hw p hp' ↦ ?_) s3 ⟨fun st4 G s4 hlv ↦ ?_, fun st4 G _ _ ↦ absurd (hlow G.conds.1) (by decide), trivial⟩
  · simp only [ScalW.wPairs, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> cases hp'
  obtain ⟨P4, q4⟩ := hlv rfl
  obtain ⟨-, f4, -, r4, -, -⟩ := G.live rfl
  obtain ⟨ra, rc, rd, r12, -, -, r14, rb, -⟩ := r4
  have ra : reg st4.data .rax = UnOp.apply .trunc .W32 (BitVec.ofNat 64 (fp + R - 1)) := ra.trans (congrArg (UnOp.apply .trunc .W32) hsum)
  obtain ⟨d1, d2⟩ := div32_apply (n := fp + R - 1) (w := R) (by omega) (by omega)
  refine P4.div H (psIn g m0) hp (w := .W32) (r := .r12) (.inl rfl) (i := 3417) div_code.1 (G.stop _ rfl) (by rw [show reg st4.data .rdx = BitVec.ofNat 64 0 from rd]; decide) (by rw [show reg st4.data .r12 = BitVec.ofNat 64 R from r12]; exact low_ne_zero32 hR.1 (by omega)) s4
    fun st5 pc5 P5 f5 o5 r5 a5 _ s5 ↦ ?_
  have f35 := f4.trans f5
  rw [ra, show reg st4.data .r12 = BitVec.ofNat 64 R from r12, d1] at a5
  have mr := divKeeps_mem
  refine scal_tail H hp hfp hR hn (.inr rfl) pc5 P5 ((f3.trans f35).mono (by decide)) (o3.trans ((own_walk H P3 q4).trans o5)) ((r5 _ (mr _ (by simp))).trans (r14.trans h14)) ((r5 _ (mr _ (by simp))).trans rb) (f35.word rfl (by decide) w648)
    (fun j hj ↦ f35.word rfl (by omega) (henv j hj)) a5 ((r5 _ (mr _ (by simp))).trans r12) ((r5 _ (mr _ (by simp))).trans (rc.trans hsum)) s5 cont

set_option maxHeartbeats 2000000 in
/-- **From the coarsened runs to the loop.** -/
theorem scal_count (H : Home') (hp : Placed productsCode k) (hfew : FewThreads T) (P : Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) (hpc : st.pc = Host.addrOf (k + 3283)) {n : Nat} (hn : n ≤ 16383)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 n) (h15 : reg st.data .r15 = BitVec.ofNat 64 (n / 8)) (hs : Reaches s0 st)
    (cont : ∀ st', (0 < n / 8 ∧ st'.pc = Host.addrOf (k + 3438) ∧ reg st'.data .r15 = 0 ∧ reg st'.data .r12 = BitVec.ofNat 64 ((n / 8 + windowRows T (n / 8) - 1) / windowRows T (n / 8)) ∨ n / 8 = 0 ∧ st'.pc = Host.addrOf (k + 4094)) →
      Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data → FrSame m0 afterL st.data.dmem st'.data.dmem → OwnSame (l1 ++ pv.block 1 ++ l2) st.data.dmem st'.data.dmem → reg st'.data .r14 = reg st.data .r14 →
      reg st'.data .rbx = BitVec.ofNat 64 n → FW m0 st'.data 648 (windowRows T (n / 8)) → (∀ j < 5, FW m0 st'.data (2336 + 8 * j) (gf m0 ([648, 1416, 992, 1216, 2312].getD j 0)).toNat) →
      (∀ j < 12, FW m0 st'.data (LoopW.accOff.getD j 0) 0) → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hT56 : T < 2 ^ 56 := hfew
  obtain ⟨p, e, hT, h1, sTopo, tw0, tw1, tw2⟩ := topo_at H P.kept
  let fp := n / 8
  have hfp : fp < 2 ^ 11 := by show n / 8 < _; omega
  let R := windowRows T fp
  have hR := rows_le T fp
  -- The rows of a window.
  let vs : List (BitVec 64) := [addrOf topologyLabel, 0, BitVec.ofNat 64 n, BitVec.ofNat 64 fp] ++ List.replicate 8 0 ++ [BitVec.ofNat 64 p, BitVec.ofNat 64 e]
  have hrs : ScalW.topo.regions (ghosts m0 vs) = frameReg m0 :: [(addrOf topologyLabel, 20)] := rfl
  have hu := unitS_eval (env := ScalW.topo.envAt k (ghosts m0 vs) st.data) (p := p) (e := e) rfl rfl
  rw [← hT] at hu
  have hlow : ∀ {x : Bool}, ScalW.lowS.eval (ScalW.topo.envAt k (ghosts m0 vs) st.data) = x → x = decide (fp ||| 16 * T < 2 ^ 32) := fun {x} h ↦ by
    have h : CmpOp.eq.apply .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (BitVec.ofNat 64 fp) (ScalW.unitS.eval (ScalW.topo.envAt k (ghosts m0 vs) st.data))) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = x := h
    rw [hu, shr_or_eq_zero (by omega) (by omega)] at h
    exact h.symm
  refine P.walk H (psIn g m0) hp ScalW.topo_ok (bs := []) (xs := [(.rbx, .var 20), (.r15, .var 21)]) (fs := []) ⟨rfl, rfl, rfl, rfl, rfl⟩ hrs (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact sTopo) (List.pairwise_singleton _ _) hpc ⟨hbx, h15, trivial⟩ trivial
    ⟨?_, ?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial (c := (0, 0)) (.inl rfl) (fun w hw p hp' ↦ ?_) hs ⟨fun st1 G _ _ ↦ ?_, fun st1 G s1 hlv ↦ ?_, fun st1 G s1 hlv ↦ ?_, trivial⟩
  · show ByteWord st.data.dmem (addrOf topologyLabel + 0#64) 8 (BitVec.ofNat 64 p)
    rw [BitVec.add_zero]
    exact .ofNat tw0
  · exact .ofNat tw1
  · exact ByteWord.of tw2 rfl
  · simp only [ScalW.wTopo, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> cases hp'
  · exfalso
    have h : CmpOp.eq.apply .W64 (ScalW.unitS.eval _) (BitVec.ofNat 64 0) = true := G.conds.1
    rw [hu] at h
    have := of_decide_eq_true (cmp_eq (by omega) (by decide) h).symm
    omega
  all_goals
    obtain ⟨P1, q1⟩ := hlv rfl
    obtain ⟨-, f1, -, r1, -, -⟩ := G.live rfl
    obtain ⟨ra, rc, rd, r15, -, -, r14, rb, -⟩ := r1
    have rc : reg st1.data .rcx = BitVec.ofNat 64 (16 * T) := rc.trans hu
    have mr := divKeeps_mem
    have hc0 := hlow G.conds.1
  · -- In 32 bits.
    obtain ⟨n1, n2⟩ := lt_of_or_lt (of_decide_eq_true hc0.symm)
    have ra : reg st1.data .rax = UnOp.apply .trunc .W32 (BitVec.ofNat 64 fp) := ra
    obtain ⟨d1, d2⟩ := div32_apply n1 n2
    refine P1.div H (psIn g m0) hp (w := .W32) (r := .rcx) (.inl rfl) (i := 3343) div_code.2.1 (G.stop _ rfl) (by rw [show reg st1.data .rdx = BitVec.ofNat 64 0 from rd]; decide) (by rw [rc]; exact low_ne_zero32 (by omega) n2) s1 fun st2 pc2 P2 f2 o2 r2 a2 d2' s2 ↦ ?_
    rw [ra, rc, d1] at a2
    rw [ra, rc, d2] at d2'
    let vs2 : List (BitVec 64) := [0, 0, BitVec.ofNat 64 n, BitVec.ofNat 64 fp, BitVec.ofNat 64 (fp / (16 * T)), BitVec.ofNat 64 (fp % (16 * T))]
    have hrs2 : (ScalW.quot 3344).regions (ghosts m0 vs2) = frameReg m0 :: [] := rfl
    have hv := rowsS_eval (env := (ScalW.quot 3344).envAt k (ghosts m0 vs2) st2.data) (s := .un .trunc .W32 (.var 22)) (n := fp) (w := 16 * T) (trunc32 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) n1)) rfl (by omega) (by omega) (by omega)
    rw [rows_eq] at hv
    refine P2.walk H (psIn g m0) hp ScalW.quot32_ok (bs := []) (xs := [(.rbx, .var 20), (.r15, .var 21), (.rax, .var 22), (.rdx, .var 23)]) ⟨rfl, rfl, rfl, rfl, rfl⟩ hrs2 (fun _ h ↦ by cases h) .nil pc2
      ⟨(r2 _ (mr _ (by simp))).trans rb, (r2 _ (mr _ (by simp))).trans r15, a2, d2', trivial⟩ (fs := []) (ms := []) trivial trivial trivial trivial (c := (0, 0)) (.inl rfl) (fun w hw p hp' ↦ by rw [List.mem_singleton.mp hw] at hp'; cases hp') s2 ⟨fun st3 G3 s3 hlv3 ↦ ?_, trivial⟩
    obtain ⟨P3, q3⟩ := hlv3 rfl
    obtain ⟨-, f3, -, r3, w3, -⟩ := G3.live rfl
    refine scal_mid H hp hfp hR hn (G3.stop _ rfl) P3 ((f1.trans (f2.trans f3)).mono (by decide)) ((own_walk H P q1).trans (o2.trans (own_walk H P2 q3))) (r3.2.2.2.2.1.trans ((r2 _ (mr _ (by simp))).trans r14)) r3.2.2.2.2.2.1 r3.2.1 ?_ (fun j hj ↦ ?_) (r3.1.trans hv) s3 cont
    · have h : FW m0 st3.data 648 _ := w3.1
      rwa [hv, nat64 (by omega)] at h
    · have h := mem_of_allOf w3.2 (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
      match j, hj with
      | 0, _ => exact (frame_ptr (k := k) (st := st2) H hrs2 648) ▸ h
      | 1, _ => exact (frame_ptr (k := k) (st := st2) H hrs2 1416) ▸ h
      | 2, _ => exact (frame_ptr (k := k) (st := st2) H hrs2 992) ▸ h
      | 3, _ => exact (frame_ptr (k := k) (st := st2) H hrs2 1216) ▸ h
      | 4, _ => exact (frame_ptr (k := k) (st := st2) H hrs2 2312) ▸ h
  · -- In 64 bits.
    have ra : reg st1.data .rax = BitVec.ofNat 64 fp := ra
    obtain ⟨d1, d2⟩ := div64_apply (n := fp) (w := 16 * T) (by omega) (by omega)
    refine P1.div H (psIn g m0) hp (w := .W64) (r := .rcx) (.inr rfl) (i := 3297) div_code.2.2 (G.stop _ rfl) (by rw [show reg st1.data .rdx = BitVec.ofNat 64 0 from rd]; decide) (by rw [rc]; exact low_ne_zero64 (by omega) (by omega)) s1 fun st2 pc2 P2 f2 o2 r2 a2 d2' s2 ↦ ?_
    rw [ra, rc, d1] at a2
    rw [ra, rc, d2] at d2'
    let vs2 : List (BitVec 64) := [0, 0, BitVec.ofNat 64 n, BitVec.ofNat 64 fp, BitVec.ofNat 64 (fp / (16 * T)), BitVec.ofNat 64 (fp % (16 * T))]
    have hrs2 : (ScalW.quot 3298).regions (ghosts m0 vs2) = frameReg m0 :: [] := rfl
    have hv := rowsS_eval (env := (ScalW.quot 3298).envAt k (ghosts m0 vs2) st2.data) (s := .var 22) (n := fp) (w := 16 * T) rfl rfl (by omega) (by omega) (by omega)
    rw [rows_eq] at hv
    refine P2.walk H (psIn g m0) hp ScalW.quot_ok (bs := []) (xs := [(.rbx, .var 20), (.r15, .var 21), (.rax, .var 22), (.rdx, .var 23)]) ⟨rfl, rfl, rfl, rfl, rfl⟩ hrs2 (fun _ h ↦ by cases h) .nil pc2
      ⟨(r2 _ (mr _ (by simp))).trans rb, (r2 _ (mr _ (by simp))).trans r15, a2, d2', trivial⟩ (fs := []) (ms := []) trivial trivial trivial trivial (c := (0, 0)) (.inl rfl) (fun w hw p hp' ↦ by rw [List.mem_singleton.mp hw] at hp'; cases hp') s2 ⟨fun st3 G3 s3 hlv3 ↦ ?_, trivial⟩
    obtain ⟨P3, q3⟩ := hlv3 rfl
    obtain ⟨-, f3, -, r3, w3, -⟩ := G3.live rfl
    refine scal_mid H hp hfp hR hn (G3.stop _ rfl) P3 ((f1.trans (f2.trans f3)).mono (by decide)) ((own_walk H P q1).trans (o2.trans (own_walk H P2 q3))) (r3.2.2.2.2.1.trans ((r2 _ (mr _ (by simp))).trans r14)) r3.2.2.2.2.2.1 r3.2.1 ?_ (fun j hj ↦ ?_) (r3.1.trans hv) s3 cont
    · have h : FW m0 st3.data 648 _ := w3.1
      rwa [hv, nat64 (by omega)] at h
    · have h := mem_of_allOf w3.2 (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
      match j, hj with
      | 0, _ => exact (frame_ptr (k := k) (st := st2) H hrs2 648) ▸ h
      | 1, _ => exact (frame_ptr (k := k) (st := st2) H hrs2 1416) ▸ h
      | 2, _ => exact (frame_ptr (k := k) (st := st2) H hrs2 992) ▸ h
      | 3, _ => exact (frame_ptr (k := k) (st := st2) H hrs2 1216) ▸ h
      | 4, _ => exact (frame_ptr (k := k) (st := st2) H hrs2 2312) ▸ h

end

end

#guard_axioms scal_count

end ProverAsm.Bus.X64.Products.Two
