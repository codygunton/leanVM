module

public import ProverAsm.Bus.X64.Products.Two.ScalCuts
public import ProverAsm.Bus.X64.Products.Two.Serial
import ProverAsm.Bus.X64.Products.Two.RunsFacts
import ProverAsm.Bus.X64.Products.Chunks.Arith
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Model.Gkr.Products.Message
import ProverAsm.Heavy

/-!
# The first message of a tree, by rows: numbers, the windows' environment, the call of a window

The expressions of `ScalCuts` as numbers (`unitS_eval` to `sumS_eval`); `rows_eq`: the rows of a window are the model's `windowRows`; `WinAt`: what a window reads besides the weights and the tree's state; `window_call`.
-/

namespace ProverAsm.Bus.X64.Products.Two

open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Statement.Transcript NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Runtime hiding windowRows
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open ProverAsm.Bus.X64.Products.Round (ofNat_of_toNat shr_apply shl_apply)
open ProverAsm.Model.Gkr (SplitEq Msg add4 windowRows coarsen sumTasks)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **What a window reads besides the weights and the tree's state**: the rows `R` of a window, the full pairs `fp`, the coarsened runs `id` in the buffer `c`, the address of the tree's state, and the environment's words. -/
structure WinAt (m0 : MachineData) (t R fp : Nat) (c : Buf) (id : List (Nat × Nat)) (m : MachineData) : Prop where
  runs : c.At m.dmem (gf m0 992) id.length
  ranges : RangesAt m.dmem c.ptr id
  rows : FW m0 m 648 R
  pairs : FW m0 m 1416 fp
  state : FW m0 m 2312 (gf m0 (1808 + 104 * t)).toNat
  env : ∀ j < 5, FW m0 m (2336 + 8 * j) (gf m0 ([648, 1416, 992, 1216, 2312].getD j 0)).toNat

end

public section

section
variable [Kraken.Labels] {env : Env} {p e n r q : Nat}

theorem unitS_eval (h1 : env.vars 30 = BitVec.ofNat 64 p) (h2 : env.vars 31 = BitVec.ofNat 64 e) : ScalW.unitS.eval env = BitVec.ofNat 64 (16 * (p + e)) := by
  show BinOp.apply .shl .W64 (BinOp.apply .add .W64 (env.vars 31) (env.vars 30)) (BitVec.ofNat 64 4) = _
  rw [h1, h2, Lin.add_apply, ← BitVec.ofNat_add, shl_apply _ (by decide)]
  refine ofNat_of_toNat ?_
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

omit [Kraken.Labels] in
theorem ceil_eq {w : Nat} (hw : 0 < w) (n : Nat) : (n + w - 1) / w = n / w + if n % w = 0 then 0 else 1 := by
  have h := Nat.div_add_mod n w
  have hm := Nat.mod_lt n hw
  split
  · rename_i h0
    refine Nat.div_eq_of_lt_le ?_ ?_ <;> rw [h0] at h <;> simp only [Nat.add_zero, Nat.add_mul, Nat.one_mul] at h ⊢ <;> rw [Nat.mul_comm] <;> omega
  · refine Nat.div_eq_of_lt_le ?_ ?_ <;> simp only [Nat.add_mul, Nat.one_mul] <;> rw [Nat.mul_comm] <;> omega

/-- **The rows of a window.** -/
theorem rowsS_eval {s : Sym} {w : Nat} (hs : s.eval env = BitVec.ofNat 64 (n / w)) (h1 : env.vars 23 = BitVec.ofNat 64 (n % w)) (hw : 0 < w) (hw' : w < 2 ^ 62) (hn : n < 2 ^ 62) :
    (ScalW.rowsS s).eval env = BitVec.ofNat 64 (max 64 (min (2 ^ 10) ((n + w - 1) / w))) := by
  have hq : n / w ≤ n := Nat.div_le_self _ _
  have hr := Nat.mod_lt n hw
  have ec : (ScalW.ceilS s).eval env = BitVec.ofNat 64 ((n + w - 1) / w) := by
    show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (s.eval env) (BitVec.ofNat 64 18446744073709551615)) (if CmpOp.ult.apply .W64 (env.vars 23) (BitVec.ofNat 64 1) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
    rw [hs, h1, cmp_ult (by omega) (by decide) rfl, Round.sub_apply, Round.sub_apply, ceil_eq hw]
    refine ofNat_of_toNat ?_
    by_cases h0 : n % w = 0
    · rw [h0, ite_eq_left (by decide), ite_eq_left rfl]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    · rw [ite_eq_right (by simp only [decide_eq_true_eq]; omega), ite_eq_right h0]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hc : (n + w - 1) / w < 2 ^ 63 := by rw [ceil_eq hw]; split <;> omega
  generalize (n + w - 1) / w = C at ec hc ⊢
  have ea : (ScalW.atLeastS s).eval env = BitVec.ofNat 64 (max 64 C) := by
    show (if CmpOp.ult.apply .W64 ((ScalW.ceilS s).eval env) (BitVec.ofNat 64 65) then BitVec.ofNat 64 64 else (ScalW.ceilS s).eval env) = _
    rw [ec, cmp_ult (by omega) (by decide) rfl]
    split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> congr 1 <;> omega
  show (if (!CmpOp.ult.apply .W64 ((ScalW.atLeastS s).eval env) (BitVec.ofNat 64 1024)) then BitVec.ofNat 64 1024 else (ScalW.atLeastS s).eval env) = _
  rw [ea, cmp_ult (by omega) (by decide) rfl]
  split <;> rename_i h <;> simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h <;> congr 1 <;> omega

theorem sumS_eval {R : Nat} (h1 : env.vars 21 = BitVec.ofNat 64 n) (h2 : env.vars 24 = BitVec.ofNat 64 R) (h0 : 0 < R) (hn : n < 2 ^ 62) (hR : R < 2 ^ 62) : ScalW.sumS.eval env = BitVec.ofNat 64 (n + R - 1) := by
  show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (env.vars 21) (env.vars 24)) (BitVec.ofNat 64 1) = _
  rw [h1, h2, Lin.add_apply, ← BitVec.ofNat_add, Round.sub_apply]
  refine ofNat_of_toNat ?_
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

omit [Kraken.Labels] in
theorem trunc32 (h : n < 2 ^ 32) : UnOp.apply .trunc .W32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  show BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n)) = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

end

/-- The windows' rows are the model's. -/
theorem rows_eq (T fp : Nat) : max 64 (min (2 ^ 10) ((fp + 16 * T - 1) / (16 * T))) = windowRows T fp := rfl

theorem rows_le (T fp : Nat) : 0 < windowRows T fp ∧ windowRows T fp ≤ 2 ^ 10 := by unfold windowRows; omega

/-- Runs that are sorted and end at most at `n` are at most `n`. -/
theorem runs_few {l : List (Nat × Nat)} (hs : ProverAsm.Model.Gkr.Sorted l) {n : Nat} (he : ∀ r ∈ l, r.2 ≤ n) : l.length ≤ n := by
  suffices h : ∀ (l : List (Nat × Nat)) (a : Nat), ProverAsm.Model.Gkr.Sorted l → (∀ r ∈ l, a ≤ r.1 ∧ r.2 ≤ n) → a ≤ n → a + l.length ≤ n by
    have := h l 0 hs (fun r hr ↦ ⟨Nat.zero_le _, he r hr⟩) (Nat.zero_le _)
    omega
  intro l
  induction l with
  | nil => intro a _ _ h; exact h
  | cons x l ih =>
    intro a hs he _
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hs.1
    have hx := hs.2 x List.mem_cons_self
    have hx' := he x List.mem_cons_self
    have := ih x.2 ⟨h2, fun r hr ↦ hs.2 r (List.mem_cons_of_mem _ hr)⟩ (fun r hr ↦ ⟨h1 r hr, (he r (List.mem_cons_of_mem _ hr)).2⟩) hx'.2
    rw [List.length_cons]
    omega

/-- **The sum of one task more.** -/
theorem sumTasks_succ (n : Nat) (f : Nat → Msg) : sumTasks (n + 1) f = add4 (sumTasks n f) (f n) := by
  unfold sumTasks
  rw [List.range_succ, List.foldl_append]
  rfl

/-- `SplitEq::new`'s tables have a factor for each pair. -/
theorem new_covers {vars : List E} {n : Nat} (h : n ≤ 2 ^ vars.length) : EqCovers (SplitEq.new vars) n := by
  have hk := SplitEq.loBits_le vars
  have hlo : (SplitEq.new vars).lo.size = 2 ^ (SplitEq.new vars).loBits := by
    show (eqTable (vars.take (SplitEq.new vars).loBits)).size = _
    rw [ProverAsm.Model.Gkr.size_eqTable, List.length_take, Nat.min_eq_left hk]
  have hhi : (SplitEq.new vars).hi.size = 2 ^ (vars.length - (SplitEq.new vars).loBits) := by
    show (eqTable (vars.drop (SplitEq.new vars).loBits)).size = _
    rw [ProverAsm.Model.Gkr.size_eqTable, List.length_drop]
  intro p hp
  refine ⟨by rw [hlo]; exact Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
  rw [hhi, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel hk]
  omega

section
variable {m0 m m' : MachineData} {t R fp : Nat} {c : Buf} {id : List (Nat × Nat)} {own : List (BitVec 64 × Nat)} {L : List (Nat × Nat)}

theorem WinAt.keep (h : WinAt m0 t R fp c id m) (hf : FrSame m0 L m.dmem m'.dmem) (hL : (clear L 992 24 && clear L 648 8 && clear L 1416 8 && clear L 2312 8 && clear L 2336 40) = true) (ho : OwnSame own m.dmem m'.dmem)
    (hc : ∀ x ∈ c.block 16, x ∈ own) : WinAt m0 t R fp c id m' := by
  simp only [Bool.and_eq_true] at hL
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hL
  refine ⟨h.runs.keep (hf.ag c1 (by decide)), Ag.ranges h.ranges fun i hi ↦ ?_, hf.word c2 (by decide) h.rows, hf.word c3 (by decide) h.pairs, hf.word c4 (by decide) h.state, fun j hj ↦ hf.word ?_ (by omega) (h.env j hj)⟩
  · obtain ⟨x, hx, hq⟩ := buf_in hc h.runs.le (inRange_lt' hi)
    exact ho x hx _ hq
  · unfold clear at c5 ⊢
    refine List.all_eq_true.mpr fun r hr ↦ ?_
    have := List.all_eq_true.mp c5 r hr
    simp only [Bool.or_eq_true, Nat.ble_eq] at this ⊢
    omega

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {Q : MachineState → Prop} {l1 l2 hold : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {L : List (Nat × Nat)} {W : EqBufs} {eq : SplitEq} {b : TreeBufs} {s : Layer} {t R fp : Nat} {c : Buf}
  {id : List (Nat × Nat)}

/-- **A window of `round_message_scalar`**, its result at 1472. -/
theorem window_call (H : Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0) (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) (Rt : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 readOnly) (hT : TablesAt m0 S productsRodata)
    (P : Kit.Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 .rdx) g.ps L hold h0 lines (depth m0 + 8) l1 l2 σ' pv sp bytes st.data) (hsp : RmsSpec Sr) (hSr : Sr + 3184 ≤ S) (ht : t < 3)
    (hpc : st.pc = Kraken.label! rmsLabel) (hdi : reg st.data .rdi = gf m0 1472) {w : Nat} (hsi : reg st.data .rsi = gf m0 2336) (hdx : (reg st.data .rdx).toNat = w) (hw : WeightsAt st.data.dmem (gf m0 1216) W eq) (hst : Stored st.data.dmem b s)
    (hW : ∀ x ∈ W.blocks, x ∈ hold) (hb : ∀ x ∈ b.blocks, x ∈ hold) (A : WinAt m0 t R fp c id st.data) (hcb : ∀ x ∈ c.block 16, x ∈ l1 ++ pv.block 1 ++ l2) (hv : VecAt st.data.dmem (gf m0 (1808 + 104 * t)) b.vp s.values.size)
    (hR : 0 < R ∧ R ≤ 2 ^ 10) (hwR : w * R ≤ fp) (hid : ProverAsm.Model.Gkr.Sorted id) (hlo : eq.loBits < 64) (h8 : 8 * fp ≤ s.values.size) (hcov : EqCovers eq fp) (hL : within [(1472, 1568)] L = true) (hs : Reaches s0 st)
    (cont : ∀ st', st'.pc = retOf st.data → Kit.Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 .rdx) g.ps L hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data →
      FrSame m0 [(1472, 1568)] st.data.dmem st'.data.dmem → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → OwnSame (l1 ++ pv.block 1 ++ l2) st.data.dmem st'.data.dmem →
      MsgAt st'.data.dmem (gf m0 1472) (rmsWindow R fp id eq s.values w) → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  let hold' := c.block 16 ++ hold
  have inh : ∀ x ∈ hold, x ∈ hold' := fun _ h ↦ List.mem_append_right _ h
  have env := r_env (hold := hold') H ht hw hst (fun x hx ↦ inh x (hW x hx)) (fun x hx ↦ inh x (hb x hx)) A.runs A.ranges (fun _ h ↦ List.mem_append_left _ h) hv (A.env 0 (by decide)) (A.env 1 (by decide)) (A.env 2 (by decide))
    (A.env 3 (by decide)) (A.env 4 (by decide)) A.rows A.pairs A.state
  have hpre := fun (h1 : RtPre rt Sr σ' st.data) (h2 : CallRule st.data) ↦ task_pre (F := rIn t) (o := 1472) (n := 96) H P.kept hSr (Rt.sub fun _ h ↦ List.mem_append_right _ h) hT (by decide) (by decide)
    (fun x hx ↦ (List.mem_append.mp hx).elim (hcb x) P.mem) ((by decide : ∀ t < 3, ∀ r ∈ rIn t, r.1 + r.2 ≤ 3072 ∧ (r.1 + r.2 ≤ 1472 ∨ 1472 + 96 ≤ r.1)) t ht) env h1 h2
  refine Path.closure (Q0 := fun m d ↦ MsgAt d (reg m .rdi) _) H (psIn g m0) hop P hSr (o := 1472) (n := 96) (hsp R fp id eq s.values w (TaskIn m0 hold' (rIn t))) hpc hdi (by decide) (fun h1 h2 ↦ ?_) hL hs
    fun st' a b' c d e f' g' ↦ cont st' a b' c d e (by rwa [hdi] at f') g'
  rw [← hsi, ← hdi] at hpre
  exact ⟨(hpre h1 h2).1, hdx, hR.1, hR.2, hwR, hst.wrap, hid, hlo, h8, hcov⟩

end

end

#guard_axioms window_call
#guard_axioms rowsS_eval
#guard_axioms new_covers
#guard_axioms runs_few

end ProverAsm.Bus.X64.Products.Two
