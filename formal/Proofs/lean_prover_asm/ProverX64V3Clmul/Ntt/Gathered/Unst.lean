module

public import ProverX64V3Clmul.Ntt.Gathered.Facts
import all ProverX64V3Clmul.Ntt.Gathered.Walks

/-!
# `GatheredPass::run`'s task closure: the unstaged passes' steps

The steps between the inner segments (`Iface.Inner`): the setup (`c102`), a task's head with the jump table (`c166`),
the replicas' arm (`c178` to `c281`), the in-place arm (`c461` to `c610`), the latches (`c189`, `c522`, `c160`).
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open LeanVM.Parameters ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.Deep (RunLayersSpecD)

set_option Elab.async false

/-- A number as a 64-bit word. -/
local notation "w64 " n:max => BitVec.ofNat 64 n

@[expose] public section

/-- The claim at cut `C` with the facts `P`. -/
def AtK [Host] (k : Nat) (x : GCtx) (C : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (s : MachineState) : Prop :=
  ∃ g, At2 k x.m0 fsz x.Out NoH C P g s

end

public section

theorem ofB_eq (a : Int64) : Int64.ofBitVec a.toBitVec = a := rfl

namespace GCtx

/-- A cut's facts replaced. -/
theorem at2_imp [Host] {x : GCtx} {k : Nat} {A : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 fsz x.Out NoH A P g st) (h : P' g st.data) :
    At2 k x.m0 fsz x.Out NoH A P' g st :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, h⟩

variable [Host] {x : GCtx} (hx : x.Ok) {k : Nat} (hp : Placed RunClosure0.code k)
include hx

/-- The drains' checks at the setup. -/
theorem Ok.chk {l : BitVec 64 × Nat} {g : Nat → BitVec 64} (hGv : x.Gv l g) {D : Nat → Nat → Prop} {d : MachineData}
    (hrun : x.RunB D l d) {env : Env} (henv : ∀ i < 35, env.vars i = g i) {g' : Nat → BitVec 64}
    (h35 : g' 35 = (alS 30 33).eval env) (h36 : g' 36 = (shS 30).eval env) (h37 : g' 37 = (alS 31 32).eval env)
    (h38 : g' 38 = (shS 31).eval env) : x.Chk g' := by
  obtain ⟨len, hrun, hlen⟩ := hrun
  obtain ⟨-, e30, e31, e32, e33, -⟩ := hGv
  have hgl := hx.group_le; have hl := hx.len_le; have hg0 := hx.group_pos
  have hsL : x.stageLen < 2 ^ 64 := by rcases stage_cases (x := x) with h | h <;> omega
  have hcL : x.scratchLen < 2 ^ 64 := by rcases scratch_cases (x := x) with h | h <;> omega
  -- some of the two buffers is there
  have hpos : 0 < x.stageLen + x.scratchLen := by
    unfold GArgs.stageLen GArgs.scratchLen
    cases x.usesStage <;> simp <;> omega
  obtain ⟨-, hnw, -, hal, -⟩ := hx.seg hrun.rtIn hpos (o := 0) (by omega)
  refine ⟨fun hs ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · have h8 : 8 ∣ x.scratchLen := by
      rcases scratch_cases (x := x) with h | h <;> rw [h]
      · exact ⟨0, rfl⟩
      · exact hx.group8 hs
    have h8' : 8 ∣ x.stageLen := by
      rcases stage_cases (x := x) with h | h <;> rw [h]
      · exact ⟨0, rfl⟩
      · exact hx.group8 hs
    rw [h35]
    show BinOp.apply .or .W64 (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (env.vars 30)) (w64 7))
      (BinOp.apply .and .W32 (env.vars 33) (w64 56)) = 0
    rw [henv 30 (by decide), henv 33 (by decide), e30, e33]
    refine al_zero h8 ?_
    unfold Commit.off
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · have h8' : 8 ∣ x.stageLen := by
      rcases stage_cases (x := x) with h | h <;> rw [h]
      · exact ⟨0, rfl⟩
      · exact hx.group8 hs
    rw [h37]
    show BinOp.apply .or .W64 (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (env.vars 31)) (w64 7))
      (BinOp.apply .and .W32 (env.vars 32) (w64 56)) = 0
    rw [henv 31 (by decide), henv 32 (by decide), e31, e32]
    exact al_zero h8' hal
  · rw [h36]
    show BinOp.apply .shr .W64 (env.vars 30) (w64 3) = _
    rw [henv 30 (by decide), e30, shr3_n hcL]
  · rw [h38]
    show BinOp.apply .shr .W64 (env.vars 31) (w64 3) = _
    rw [henv 31 (by decide), e31, shr3_n hsL]

/-- The claim's `lo` and `hi`, as the entry's registers' ghosts. -/
theorem Ok.lohi {g : Nat → BitVec 64} (h : Fixed x.m0 fsz g) :
    g 3 = w64 x.c.stop ∧ g 4 = w64 x.c.start ∧ x.c.start < x.c.stop ∧ x.c.stop < 2 ^ 64 := by
  obtain ⟨-, h1, h2, -⟩ := hx.pre.1
  refine ⟨(h.regs .rdx).trans ?_, (h.regs .rsi).trans ?_, hx.claim.1, by rw [← h2]; exact BitVec.isLt _⟩
  · rw [← h2]; exact (ProverX64V3Clmul.Ntt.HandOver.ofNat_toNat' _).symm
  · rw [← h1]; exact (ProverX64V3Clmul.Ntt.HandOver.ofNat_toNat' _).symm

include hp

/-- **The setup** (`c102`): to the first task, or to the first octet. -/
theorem Ok.s102 {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 fsz x.Out NoH c102 x.P102 g st) :
    Eventually (step1 Host.exe) (fun s ↦ (∃ l, AtK k x c166 (x.P166 x.c.start l) s) ∨ ∃ l, AtK k x c941 (x.P941 0 l) s)
    st := by
  obtain ⟨hg, l, hGv, len, hrun, hlen⟩ := hA.p
  obtain ⟨e3, e4, hlt, h64⟩ := hx.lohi hA.fixed
  let env := c102.envAt k g st.data
  have L : x.Ld env := hx.ld rfl hg hrun
  have W := lds L
  have hn := hx.nPos; have hn64 := L.n64
  have hlo : (SBool.not (.cmp .ult .W64 (.var 4) (.var 3))).eval env = false := by
    show (!CmpOp.apply .ult .W64 (g 4) (g 3)) = false
    rw [e3, e4, ult_n (by omega) h64, decide_eq_true hlt]
    rfl
  have hst : (SBool.cmp .eq .W64 (.load 4 32 8) (.lit 0)).eval env = !x.src.staged := by
    show CmpOp.apply .eq .W64 (env.load 4 32 8) (w64 0) = _
    cases hs : x.src with
    | lanes m ln nL =>
      have hm : (32, m.toNat) ∈ gpassWords x.gp x.src x.stream := by rw [hs]; simp [gpassWords]
      have hm0 : m ≠ 0 := by have := hx.geo.lanes; rw [hs] at this; exact this.1
      rw [L.pass _ hm, eq_n (L.words _ hm) (by decide)]
      have : m.toNat ≠ 0 := fun h ↦ hm0 (BitVec.eq_of_toNat_eq h)
      simp [GSrc.staged, this]
    | replicas =>
      have hm : (32, 0) ∈ gpassWords x.gp x.src x.stream := by rw [hs]; simp [gpassWords]
      rw [L.pass _ hm]; rfl
    | inPlace =>
      have hm : (32, 0) ∈ gpassWords x.gp x.src x.stream := by rw [hs]; simp [gpassWords]
      rw [L.pass _ hm]; rfl
  refine At2.walk hp hA w102 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨_, hc, _⟩ ↦ nope hlo hc.1, fun s ⟨hm, hc, hpc⟩ ↦ .done _ (.inl ⟨l, ?_⟩), fun s ⟨_, hc, _⟩ ↦ ?_,
      fun s ⟨_, hc, _⟩ ↦ nope hlo hc.1, fun s ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ⟨l, ?_⟩), trivial⟩
  · have hu : x.src.staged = false := by have := hst.symm.trans hc.2.1; simpa using this
    refine hx.edgeB hA hg hrun hm hpc w102_u fun hgo hr ↦ ⟨⟨hgo, ?_, ?_, hu, le_rfl, hlt, ?_⟩,
      hx.DU_start ⟨len, hr, hlen⟩⟩
    · exact hGv.congr fun i hi ↦ gOf_lt (n := 35) (by decide) hi
    · exact hx.chk hGv ⟨len, hrun, hlen⟩ (env := env) (fun _ _ ↦ rfl) rfl rfl rfl rfl
    · exact e4
  · -- a staged pass has an octet of lanes
    have hs : x.src.staged = true := by have := hst.symm.trans hc.2.1; simpa using this
    obtain ⟨-, h8, -⟩ := hx.two_n hs
    refine nope ?_ hc.1
    show CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (env.load 4 96 8) (w64 3)) (w64 0) = false
    rw [W.l96, shr3_n hn64, eq_n (by omega) (by decide)]
    exact decide_eq_false (by omega)
  · have hs : x.src.staged = true := by have := hst.symm.trans hc.2.2.1; simpa using this
    obtain ⟨-, h8, -⟩ := hx.two_n hs
    refine hx.edgeB hA hg hrun hm hpc w102_s fun hgo hr ↦ ⟨⟨hgo, ?_, ?_, hs, ?_⟩, by omega, rfl, rfl,
      hx.DS_start ⟨len, hr, hlen⟩⟩
    · exact hGv.congr fun i hi ↦ gOf_lt (n := 35) (by decide) hi
    · exact hx.chk hGv ⟨len, hrun, hlen⟩ (env := env) (fun _ _ ↦ rfl) rfl rfl rfl rfl
    · show BinOp.apply .shr .W64 (env.load 4 96 8) (w64 3) = _
      rw [W.l96, shr3_n hn64]

/-- **A task's head** (`c166`): through the jump table to its source's arm. -/
theorem Ok.s166 (helf : GatheredJtElf) {t : Nat} {l : BitVec 64 × Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH c166 (x.P166 t l) g st) :
    Eventually (step1 Host.exe) (fun s ↦ AtK k x c178 (x.P178 t l) s ∨ AtK k x c461 (x.P461 t l) s) st := by
  obtain ⟨hU, len, hrun, hlen⟩ := hA.p
  have hg := hU.1
  let env := c166.envAt k g st.data
  have L : x.Ld env := hx.ld rfl hg hrun
  have W := lds L
  have hj := jt_target helf (env := env) (base_rsG (r := 8) rfl hg st.data rfl) (hx.runG_inv hrun) L
  refine At2.walk hp hA w166 ⟨trivial, trivial⟩ ⟨fun s ⟨hm, _, hpc⟩ ↦ .done _ ?_, trivial⟩
  have hpc' : s.pc = Kraken.label! (gatheredArms.getD x.src.tag "") := by
    have h : s.pc = Int64.ofBitVec _ := hpc
    rw [h]
    exact (congrArg Int64.ofBitVec hj).trans (ofB_eq _)
  cases hs : x.src with
  | lanes m ln nL => have := hU.2.2.2.1; rw [hs] at this; cases this
  | replicas =>
    rw [hs] at hpc'
    refine .inl (hx.edgeB hA hg hrun hm (i := 178) (hpc'.trans (hp.label (j := 178) (by decide +kernel))) w166_r
      fun hgo hr ↦ ⟨hU.congr fun i hi ↦ rfl, hs, len, hr, hlen⟩)
  | inPlace =>
    rw [hs] at hpc'
    refine .inr (hx.edgeB hA hg hrun hm (i := 461) (hpc'.trans (hp.label (j := 461) (by decide +kernel))) w166_i
      fun hgo hr ↦ ⟨hU.congr fun i hi ↦ gOf_lt (n := 45) (by decide) (by omega), hs, ⟨len, hr, hlen⟩, L.winN,
        L.winF, ?_⟩)
    show BinOp.apply .mul .W64 (env.load 4 104 8) (env.load 4 128 8) = _
    rw [W.l104, W.l128, mul_n]

omit hp in
/-- The ghosts of a task's last block (`σblk`). -/
theorem Ok.blk_ghosts {env : Env} (W : x.Lds env) : gOf σblk env 41 = w64 (x.hiB - 1) ∧
    gOf σblk env 42 = w64 x.gp.firstBlock ∧ gOf σblk env 43 = w64 (x.hiB - 1 + 1) ∧ x.gp.firstBlock ≤ x.hiB - 1 ∧
    x.hiB - 1 < x.hiB := by
  have h0 := hx.nB_pos
  have h1 : x.gp.firstBlock + x.nB = x.hiB := rfl
  refine ⟨?_, W.l112, W.l120.trans (by rw [Nat.sub_add_cancel (by omega)]), by omega, by omega⟩
  show BinOp.apply .add .W64 (env.load 4 120 8) (w64 18446744073709551615) = _
  rw [W.l120, pred_n (by omega)]

omit hp in
/-- The test that a task has a block. -/
theorem Ok.blk_test {env : Env} (W : x.Lds env) :
    (SBool.not (.cmp .ult .W64 (.load 4 112 8) (.load 4 120 8))).eval env = false := by
  have h0 := hx.nB_pos
  have h1 : x.gp.firstBlock + x.nB = x.hiB := rfl
  have := hx.blk64 (b := x.hiB) le_rfl
  show (!CmpOp.apply .ult .W64 (env.load 4 112 8) (env.load 4 120 8)) = false
  rw [W.l112, W.l120, ult_n (by omega) this, decide_eq_true (by omega)]
  rfl

/-- **The replicas' arm** (`c178`): to the last block. -/
theorem Ok.s178 {t : Nat} {l : BitVec 64 × Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH c178 (x.P178 t l) g st) :
    Eventually (step1 Host.exe) (AtK k x c196 (x.P196 t (x.hiB - 1) l)) st := by
  obtain ⟨hU, hs, len, hrun, hlen⟩ := hA.p
  have hg := hU.1
  let env := c178.envAt k g st.data
  have W := lds (env := env) (hx.ld rfl hg hrun)
  obtain ⟨g1, g2, g3, h1, h2⟩ := hx.blk_ghosts W
  refine At2.walk hp hA w178 ⟨trivial, trivial, trivial⟩ ⟨fun s ⟨_, hc, _⟩ ↦ nope (hx.blk_test W) hc.1,
    fun s ⟨hm, hc, hpc⟩ ↦ .done _ (hx.edgeB hA hg hrun hm hpc w178_e fun hgo hr ↦ ⟨
      ⟨hU.congr fun i hi ↦ gOf_lt (n := 41) (by decide) hi, h1, h2, g1, g2⟩, hs, g3, len, ?_, hlen⟩), trivial⟩
  rw [Nat.sub_add_cancel (by omega)]
  exact hr

omit [Host] hx hp in
/-- The words of an unstaged group. -/
theorem unst (hu : x.src.staged = false) : x.width = x.n ∧ x.group = 2 ^ x.gp.g * x.n := by
  unfold GArgs.group GArgs.width
  rw [hu]
  exact ⟨rfl, rfl⟩

omit [Host] hx hp in
theorem repl_lens (hs : x.src = .replicas) : x.stageLen = 0 ∧ x.scratchLen = x.group := by
  unfold GArgs.stageLen GArgs.scratchLen GArgs.usesStage
  rw [hs]
  exact ⟨rfl, rfl⟩

omit [Host] hx hp in
theorem inp_lens (hs : x.src = .inPlace) : x.stageLen = x.group ∧ (1 < x.nB → x.scratchLen = x.group) := by
  unfold GArgs.stageLen GArgs.scratchLen GArgs.usesStage
  rw [hs]
  exact ⟨rfl, fun h ↦ by simp [h]⟩

omit hx hp in
/-- **A walk to a gather's loop**, past the division of the buffer's words `tot` by a row's: the ghosts `90` and `91`
set. -/
theorem setDiv {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH A P g st) (hAr : A.rs = rsG) (hg : x.Gh g)
    (hf : [90, 91].all (fun j ↦ stFree (some j) A.S) = true) (q : Nat) :
    ∃ g', At2 k x.m0 fsz x.Out NoH A (fun _ _ ↦ True) g' st ∧ (∀ i < 90, g' i = g i) ∧ g' 90 = w64 q ∧ g' 91 = w64 0 ∧
      x.Gh g' := by
  have hrsn : ∀ j, 25 < j → ∀ p ∈ A.rs, p.1 ≠ j := by
    intro j hj p hp'
    rw [hAr] at hp'
    have : ∀ p ∈ rsG, p.1 ≤ 25 := by decide
    have := this p hp'
    omega
  have fr := List.all_eq_true.mp hf
  have hlt : ∀ i < 90, setG (setG g 90 (w64 q)) 91 (w64 0) i = g i := fun i hi ↦ by
    rw [setG_ne (by omega), setG_ne (by omega)]
  exact ⟨_, At2.update (At2.update (at2_true hA) (by decide) (hrsn _ (by decide)) (fr 90 (by simp)) (fun _ ↦ Iff.rfl)
    trivial)
    (by decide) (hrsn _ (by decide)) (fr 91 (by simp)) (fun _ ↦ Iff.rfl) trivial, hlt, rfl, rfl,
    hg.congr fun i hi ↦ hlt i (by omega)⟩

/-- **A block's head of the replicas** (`c196`): to the gather's loop. -/
theorem Ok.s196 {t b : Nat} {l : BitVec 64 × Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH c196 (x.P196 t b l) g st) :
    Eventually (step1 Host.exe) (AtK k x c245 (x.P245 t b l)) st := by
  obtain ⟨hB, hs, g43, len, hrun, hlen⟩ := hA.p
  have hU := hB.1
  obtain ⟨hwn, hgn⟩ := unst hU.2.2.2.1
  obtain ⟨g', hA', glt, g90, g91, hg'⟩ := setDiv hA rfl hU.1 (by decide +kernel) (2 ^ x.gp.g)
  let env := c196.envAt k g' st.data
  have L : x.Ld env := hx.ld rfl hg' hrun
  have W := lds L
  have hB' : x.AtB t b l g' := hB.congr fun i hi ↦ glt i (by omega)
  have hn0 := hx.nPos; have hn64 := L.n64; have hgl := hx.group_le; have hl := hx.len_le; have hgw := width_le (x := x)
  have v30 : g' 30 = w64 x.group := hB'.1.2.1.2.1.trans (by rw [(repl_lens hs).2])
  have v40 : g' 40 = w64 t := hB'.1.2.2.2.2.2.2
  have v41 : g' 41 = w64 b := hB'.2.2.2.1
  have hz : (cZ 96).eval env = false := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 4 96 8) (env.load 4 96 8)) (w64 0) = false
    rw [W.l96, test0_n hn64]
    exact decide_eq_false (by omega)
  have h32 : (c32 (.var 30) 96).eval env = decide (x.group < 2 ^ 32 ∧ x.n < 2 ^ 32) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (g' 30) (env.load 4 96 8)) (w64 32))
      (w64 0) = _
    rw [W.l96, v30, ProverAsm.Commit.X64.Absorb.shr_or_eq_zero (by omega) hn64]
  have hd : x.group / x.n = 2 ^ x.gp.g ∧ x.group % x.n = 0 := by
    rw [hgn]; exact ⟨Nat.mul_div_cancel _ hn0, Nat.mul_mod_left _ _⟩
  have hja : (cJa (.load 4 96 8) 30).eval env = false := by
    show ((!CmpOp.apply .ult .W64 (env.load 4 96 8) (BinOp.apply .sub .W64 (g' 30) (g' 91))) &&
      !CmpOp.apply .eq .W64 (env.load 4 96 8) (BinOp.apply .sub .W64 (g' 30) (g' 91))) = false
    rw [g91, sub_0, v30, W.l96, ja_n (by omega) hn64]
    exact decide_eq_false (by omega)
  have hjb : (SBool.or (.cmp .ult .W64 (.load 4 96 8) (.bin .sub .W64 (.var 30) (.var 91)))
      (.cmp .eq .W64 (.load 4 96 8) (.bin .sub .W64 (.var 30) (.var 91)))).eval env = true := by
    show (CmpOp.apply .ult .W64 (env.load 4 96 8) (BinOp.apply .sub .W64 (g' 30) (g' 91)) ||
      CmpOp.apply .eq .W64 (env.load 4 96 8) (BinOp.apply .sub .W64 (g' 30) (g' 91))) = true
    rw [g91, sub_0, v30, W.l96, jbe_n (by omega) hn64]
    exact decide_eq_true (by omega)
  have fin : ∀ {S : SState} {s : MachineState}, Match env S s.data → Stop.Ok env k s (.at 245) →
      Gathered.edgeB σ196 c196 c245 245 S = true → AtK k x c245 (x.P245 t b l) s := fun hm hpc hok ↦
    hx.edgeB hA' hg' hrun hm hpc hok fun hgo hr ↦ ⟨hB'.congr fun i hi ↦ gOf_lt (n := 44) (by decide) (by omega),
      hs, (glt 43 (by decide)).trans g43, ⟨len, hr, hlen⟩, by
        show BinOp.apply .sub .W64 (g' 30) (g' 91) = _
        rw [g91, sub_0]; exact hB'.1.2.1.2.1, rfl, by
        show BinOp.apply .add .W64 (env.load 7 0 8) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (BinOp.apply .sub .W64
          (BinOp.apply .add .W64 (g' 40) (BinOp.apply .mul .W64 (env.load 4 128 8) (g' 41))) (env.load 6 24 8))
          (env.load 6 16 8)) (w64 8)) = _
        rw [L.w, W.l128, L.winF, L.winN, v40, v41, mul_n, add_n, sub_n (hx.first_le hB.2.1), mul_n, mul_n, add_w, dst,
          Nat.add_zero], W.l96, by
        show BinOp.apply .shl .W64 (BinOp.apply .mul .W64 (env.load 4 136 8) (env.load 4 96 8)) (w64 3) = _
        rw [W.l136, W.l96, mul_n, shl3_n], W.l128, L.winN, L.winF⟩
  refine At2.walk hp hA' w196 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun s ⟨_, hc, _⟩ ↦ nope hz hc.1,
    fun s ⟨hm, hc, hpc⟩ ↦ ?_, fun s ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · obtain ⟨h1, h2⟩ := of_decide_eq_true (h32.symm.trans hc.1)
    exact div_then hp hA'.wf hm hpc (w := .W32) (r := .r14) (a := x.group) (b := x.n) (.inr ⟨rfl, h1, h2⟩)
      (by decide +kernel) (ra := .un .trunc .W32 (.var 30)) (by decide +kernel) (by decide +kernel)
      (rb := .load 4 96 8) (by decide +kernel) (by omega) hn64 hn0
      (by show UnOp.apply .trunc .W32 (g' 30) = _; rw [v30, ProverAsm.Commit.X64.Absorb.trunc32_apply h1]) W.l96
      (g90.trans (by rw [hd.1])) (g91.trans (by rw [hd.2])) w196a ⟨trivial, trivial, trivial⟩
      ⟨fun s ⟨_, hc, _⟩ ↦ nope hja hc.1, fun s ⟨hm, _, hpc⟩ ↦ .done _ (fin hm hpc w196a_e), trivial⟩
  · exact div_then hp hA'.wf hm hpc (w := .W64) (r := .r14) (a := x.group) (b := x.n) (.inl rfl)
      (by decide +kernel) (ra := .var 30) (by decide +kernel) (by decide +kernel)
      (rb := .load 4 96 8) (by decide +kernel) (by omega) hn64 hn0 v30 W.l96
      (g90.trans (by rw [hd.1])) (g91.trans (by rw [hd.2])) w196b ⟨trivial, trivial, trivial⟩
      ⟨fun s ⟨hm, _, hpc⟩ ↦ .done _ (fin hm hpc w196b_e), fun s ⟨_, hc, _⟩ ↦ nope hc.1 hjb, trivial⟩

omit hp in
/-- A task's residue is below the step. -/
theorem Ok.t_lt (hu : x.src.staged = false) {t : Nat} (ht : t < x.c.stop) : t < x.gp.step := by
  have h := hx.stop_le
  rw [hu] at h
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.div_one] at h
  omega

/-- **The replicas' `run_layers`** (`c262`): the group transformed in the scratch. -/
theorem Ok.s262 (hrl : RunLayersSpecD x.Sr) {t b : Nat} {l : BitVec 64 × Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 fsz x.Out NoH c262 (x.P262 t b l) g st) :
    Eventually (step1 Host.exe) (fun s ↦ AtK k x c281 (x.P281 t b l) s ∨ AtStop s) st := by
  obtain ⟨hB, hs, g43, ⟨len, hrun, hlen⟩, hG, g53, g47, g54, g44, g45, g46⟩ := hA.p
  have hU := hB.1
  obtain ⟨hwn, -⟩ := unst hU.2.2.2.1
  obtain ⟨hs0, hc0⟩ := repl_lens hs
  have e33 : g 33 = Commit.off l.1 (8 * x.stageLen) := hU.2.1.2.2.2.2.1
  have e43 : (prS 43).eval (c262.envAt k g st.data) = w64 b := by
    show BinOp.apply .sub .W64 (g 43) (w64 1) = _
    rw [g43, sub_n (by omega), Nat.add_sub_cancel]
  refine At2.walk hp hA w262 ⟨rfl, trivial⟩ ⟨fun s ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine hx.rlCall hrl hA rfl hU.1 hU.2.1 hrun hm hpc w262_c w262_a hB.2.2.1 (o := x.stageLen) (by omega) e33
    (hU.2.1.2.1.trans (by rw [hc0])) e43 (os := none) (fun _ h ↦ by cases h) (fun _ ↦ rfl) (r := fun _ ↦ t) (s := id)
    (fun _ ↦ hx.t_lt hU.2.2.2.1 hU.2.2.2.2.2.1) ?_ fun hgo d hr hGr _ ↦ ⟨
      hB.congr fun i hi ↦ gOf_lt (n := 43) (by decide) hi, hs, e43, ⟨len, hr, hlen⟩, ?_, g53, g47, g54, g44, g45, g46⟩
  · rw [hwn, Option.getD_none, ← e33]; exact hG
  · rw [hwn] at hGr
    show x.GrpU x.LG b t (g 33) d.dmem
    rw [e33]; exact hGr

omit [Host] hx hp in
/-- The address of an unstaged group, from its first word. -/
theorem dstU_eq {t b : Nat} : winAddr x.w x.n x.gp.firstRow (x.rowU b t 0) 0 = x.w + w64 (x.wordU t b * 8) := by
  rw [dst, Nat.add_zero]; rfl

/-- **From a transformed group to its drain, unstaged**: `Site` at `c281`, `c565`, `c610`. -/
theorem Ok.siteU {inp : Bool} {A Bp Bs : Cut2} {σp σs : List (Nat × Sym)} {tot chk lns : Nat} {rw rp : Reg64}
    (V : Site A Bp Bs σp σs tot chk lns rw rp) (hv : tot < 90 ∧ lns < 90 ∧ chk < 90)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH A P g st) {t b : Nat} {l : BitVec 64 × Nat} {o ga : Nat}
    (hD : x.DoneU inp t b l (g ga) g st.data) (ho : g ga = Commit.off l.1 (8 * o))
    (hol : o + x.group ≤ x.stageLen + x.scratchLen)
    (hst : inp = true → x.gp.firstBlock < b → x.group ≤ o)
    (htot : g tot = w64 x.group) (hchk : x.stream = true → g chk = 0) (hlns : g lns = w64 (x.group / 8))
    {dp sp : Sym} (hσp : σp = σpl tot ga dp sp) (hga : ga < 60)
    (edp : ∀ env : Env, x.Ld env → (∀ i < 90, env.vars i = g i) → dp.eval env = x.w + w64 (x.wordU t b * 8))
    (esp : ∀ env : Env, x.Ld env → (∀ i < 90, env.vars i = g i) → sp.eval env = w64 (8 * (x.gp.step * x.n)))
    {ds ss : Sym} (hσs : σs = σstr lns ga ds ss)
    (eds : ∀ env : Env, x.Ld env → (∀ i < 90, env.vars i = g i) → ds.eval env = x.w + w64 (x.wordU t b * 8))
    (ess : ∀ env : Env, x.Ld env → (∀ i < 90, env.vars i = g i) → ss.eval env = w64 (x.gp.step * x.n)) :
    Eventually (step1 Host.exe) (fun s ↦
      AtK k x Bp (fun g' d ↦ x.DrainU inp t b l (g ga) g' d ∧ x.PlU g' ∧ ∀ i < 60, g' i = g i) s ∨
      AtK k x Bs (fun g' d ↦ x.DrainU inp t b l (g ga) g' d ∧ x.StrU g' ∧ ∀ i < 60, g' i = g i) s) st := by
  obtain ⟨hB, hi, g43, ⟨len, hrun, hlen⟩, hG, -⟩ := hD
  have hu := hB.1.2.2.2.1
  obtain ⟨hwn, hgn⟩ := unst hu
  have hg0 := hx.group_pos
  have hseg := hx.seg hrun.rtIn hg0 (o := o) (by omega)
  have drain : ∀ {g' : Nat → BitVec 64} {d : MachineData}, (∀ i < 60, g' i = g i) →
      x.RunG (x.DU t (b + 1)) l len busy d →
      (∀ p, InRange (lineBlock l).1 (lineBlock l).2 p → d.dmem.get? p = st.data.dmem.get? p) →
      g' 64 = g ga → g' 62 = x.w + w64 (x.wordU t b * 8) → x.DrainU inp t b l (g ga) g' d := by
    intro g' d hlt hr hsame h64 h62
    refine ⟨hB.congr fun i hi ↦ hlt i (by omega), ?_, (hlt 43 (by decide)).trans g43, ⟨len, hr, hlen⟩, ?_, h64,
      h62.trans dstU_eq.symm⟩
    · cases inp with
      | false => exact hi
      | true =>
        refine ⟨hi.1, fun hlt' ↦ ?_⟩
        have h1 := hi.2 hlt'
        have hoo := hst rfl hlt'
        rw [hlt 32 (by decide)]
        have e32 : g 32 = Commit.off l.1 (8 * 0) := hB.1.2.1.2.2.2.1.trans (off_zero _).symm
        rw [e32] at h1 ⊢
        refine (grpU_iff.mp h1).of_agree fun i hi ↦ hsame _ ((hx.seg hrun.rtIn hg0 (o := 0) (by omega)).2.2.2.2 i ?_)
        rw [hgn]; exact hi
    · refine (grpU_iff.mp hG).of_agree fun i hi ↦ hsame _ ?_
      rw [ho]
      exact hseg.2.2.2.2 i (by rw [hgn]; exact hi)
  refine hx.site hp V hv hA hB.1.1 hrun hB.1.2.1.2.2.2.2.2 htot hchk hlns ?_ ?_
  · intro hstr env d L hlt h91 h93 hgo hr hsame
    subst hσp
    obtain ⟨l144, l176, l184⟩ := ldS L
    have hlo : ∀ i < 60, gOf (σpl tot ga dp sp) env i = g i := fun i hi ↦
      (gOf_lt (n := 60) (by simp [σpl]) hi).trans (hlt i (by omega))
    have hpi : x.piece = x.n := by unfold GArgs.piece; rw [hu, hstr]; rfl
    have hps : x.pstride = x.n := by unfold GArgs.pstride; rw [hu, hstr]; rfl
    refine ⟨drain hlo hr hsame (hlt ga (by omega)) (edp env L hlt), ⟨hstr, ?_, l144.trans (by rw [hwn]),
      l176.trans (by rw [hpi]), ?_, ?_, esp env L hlt⟩, hlo⟩
    · show BinOp.apply .sub .W64 (env.vars tot) (env.vars 91) = _
      rw [h91, sub_0, hlt _ hv.1, htot, hgn]
    · show BinOp.apply .shl .W64 (env.load 4 184 8) (w64 3) = _
      rw [l184, hps, shl3_n]
    · show BinOp.apply .sub .W64 (env.load 4 144 8) (env.vars 93) = _
      rw [h93, sub_0, l144, hwn]
  · intro hstr env d L hlt h91 hgo hr hsame
    subst hσs
    obtain ⟨l144, -, -⟩ := ldS L
    have hw64 : x.width < 2 ^ 64 := by rw [hwn]; exact L.n64
    have hlo : ∀ i < 60, gOf (σstr lns ga ds ss) env i = g i := fun i hi ↦
      (gOf_lt (n := 60) (by simp [σstr]) hi).trans (hlt i (by omega))
    refine ⟨drain hlo hr hsame (hlt ga (by omega)) (eds env L hlt), ⟨hstr, ?_, ?_, rfl, ess env L hlt⟩, hlo⟩
    · show BinOp.apply .sub .W64 (env.vars lns) (env.vars 91) = _
      rw [h91, sub_0, hlt _ hv.2.1, hlns, hgn, Nat.mul_div_assoc _ (hx.geo.lines hstr)]
    · show BinOp.apply .shr .W64 (env.load 4 144 8) (w64 3) = _
      rw [l144, shr3_n hw64, hwn]

/-- **The replicas' drain** (`c281`): to its head. -/
theorem Ok.s281 {t b : Nat} {l : BitVec 64 × Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH c281 (x.P281 t b l) g st) :
    Eventually (step1 Host.exe) (fun s ↦ AtK k x c431 (x.P431 t b l) s ∨ AtK k x c364 (x.P364 t b l) s) st := by
  have hD : x.DoneU false t b l (g 33) g st.data := hA.p
  obtain ⟨hB, hs, g43, hrun, hG, g53, g47, g54, g44, g45, g46⟩ := id hD
  obtain ⟨hs0, hc0⟩ := repl_lens hs
  have hU := hB.1
  have hF := hx.first_le (t := t) hB.2.1
  have hg40 : g 40 = w64 t := hU.2.2.2.2.2.2
  have hg41 : g 41 = w64 b := hB.2.2.2.1
  refine (hx.siteU hp site281 (by decide) hA (ga := 33) (o := x.stageLen) hD hU.2.1.2.2.2.2.1 (by omega)
    (fun h ↦ by cases h) (hU.2.1.2.1.trans (by rw [hc0])) (fun h ↦ (hU.2.2.1.1 h).1)
    (hU.2.2.1.2.1.trans (by rw [hc0])) (dp := dstU) (sp := stS (.var 47) (.var 54)) rfl (by decide)
    (fun env _ hv ↦ ?_) (fun env _ hv ↦ ?_)
    (ds := wS (.var 53) (.bin .mul .W64 (rowV (.var 40) (.var 44) (.var 43) (.var 46)) (.var 45)))
    (ss := .bin .mul .W64 (.var 47) (.var 54)) rfl (fun env _ hv ↦ ?_) (fun env _ hv ↦ ?_)).mono fun s h ↦ ?_
  · show BinOp.apply .add .W64 (env.vars 53) (BinOp.apply .mul .W64
      (BinOp.apply .mul .W64 (env.vars 45) (BinOp.apply .sub .W64
      (BinOp.apply .add .W64 (env.vars 40) (BinOp.apply .mul .W64 (env.vars 44) (env.vars 41))) (env.vars 46)))
        (w64 8)) = _
    rw [hv 53 (by decide), hv 45 (by decide), hv 40 (by decide), hv 44 (by decide), hv 41 (by decide),
      hv 46 (by decide),
      g53, g45, hg40, g44, hg41, g46, mul_n, add_n, sub_n hF, mul_n, mul_n, add_w, Nat.mul_comm x.n]
    rfl
  · show BinOp.apply .shl .W64 (BinOp.apply .mul .W64 (env.vars 47) (env.vars 54)) (w64 3) = _
    rw [hv 47 (by decide), hv 54 (by decide), g47, g54, mul_n, shl3_n, Nat.mul_comm x.n]
  · show BinOp.apply .add .W64 (env.vars 53) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (BinOp.apply .sub .W64
      (BinOp.apply .add .W64 (env.vars 40) (BinOp.apply .mul .W64 (env.vars 44) (env.vars 43))) (env.vars 46))
      (env.vars 45)) (w64 8)) = _
    rw [hv 53 (by decide), hv 45 (by decide), hv 40 (by decide), hv 44 (by decide), hv 43 (by decide),
      hv 46 (by decide),
      g53, g45, hg40, g44, g43, g46, mul_n, add_n, sub_n hF, mul_n, mul_n, add_w]
    rfl
  · show BinOp.apply .mul .W64 (env.vars 47) (env.vars 54) = _
    rw [hv 47 (by decide), hv 54 (by decide), g47, g54, mul_n, Nat.mul_comm x.n]
  · rcases h with ⟨g', h⟩ | ⟨g', h⟩
    · obtain ⟨h1, h2, h3⟩ := h.p
      exact .inl ⟨g', at2_imp h ⟨by rw [h3 33 (by decide)]; exact h1, h2⟩⟩
    · obtain ⟨h1, h2, h3⟩ := h.p
      exact .inr ⟨g', at2_imp h ⟨by rw [h3 33 (by decide)]; exact h1, h2⟩⟩

omit hx hp in
/-- **A block's latch**: the block after `b` is the block before it, or none is left. -/
theorem latch_test {g : Nat → BitVec 64} {env : Env} (hv : ∀ i, env.vars i = g i) {b : Nat} (hb : b < 2 ^ 64)
    (h42 : g 42 = w64 x.gp.firstBlock) (h43 : g 43 = w64 b) (hle : x.gp.firstBlock ≤ b) :
    (SBool.not (.cmp .ult .W64 (.var 42) (.var 43))).eval env = decide (b = x.gp.firstBlock) := by
  show (!CmpOp.apply .ult .W64 (env.vars 42) (env.vars 43)) = _
  rw [hv, hv, h42, h43, ult_n (by omega) hb]
  by_cases h : x.gp.firstBlock < b
  · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl

/-- **A block of the replicas done** (`c189`): to the block before, or to the task's end. -/
theorem Ok.s189 {t b : Nat} {l : BitVec 64 × Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH c189 (x.EndU false t b l) g st) :
    Eventually (step1 Host.exe) (fun s ↦ (b = x.gp.firstBlock ∧ AtK k x c160 (x.P160 t l) s) ∨
      (x.gp.firstBlock < b ∧ AtK k x c196 (x.P196 t (b - 1) l) s)) st := by
  obtain ⟨hB, hs, g43, len, hrun, hlen⟩ := hA.p
  have hU := hB.1
  have hle := hB.2.1
  have ht := latch_test (x := x) (g := g) (env := c189.envAt k g st.data) (fun _ ↦ rfl)
    (hx.blk64 (Nat.le_of_lt hB.2.2.1)) hB.2.2.2.2 g43 hle
  refine At2.walk hp hA w189 ⟨trivial, trivial, trivial⟩ ⟨fun s ⟨hm, hc, hpc⟩ ↦ .done _ (.inl ?_),
    fun s ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ?_), trivial⟩
  · have hb := of_decide_eq_true (ht.symm.trans hc.1)
    subst hb
    exact ⟨rfl, hx.edgeB hA hU.1 hrun hm hpc w189_x fun hgo hr ↦ ⟨hU.congr fun _ _ ↦ rfl, len, hr, hlen⟩⟩
  · have hb := of_decide_eq_false (ht.symm.trans hc.1)
    have hsub : b - 1 + 1 = b := by omega
    refine ⟨by omega, hx.edgeB hA hU.1 hrun hm hpc w189_e fun hgo hr ↦ ⟨⟨hU.congr fun i hi ↦
      gOf_lt (n := 41) (by decide) hi, by omega, by have := hB.2.2.1; omega, ?_, hB.2.2.2.2⟩, hs, ?_, len, ?_, hlen⟩⟩
    · show BinOp.apply .sub .W64 (g 41) (w64 1) = _
      rw [hB.2.2.2.1, sub_n (by omega)]
    · rw [hsub]; exact g43
    · rw [hsub]; exact hr

/-- **A task's end** (`c160`): to the next task, or to the closure's end. -/
theorem Ok.s160 {t : Nat} {l : BitVec 64 × Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH c160 (x.P160 t l) g st) :
    Eventually (step1 Host.exe) (fun s ↦ AtK k x c1516 x.P1516 s ∨
      (t + 1 < x.c.stop ∧ AtK k x c166 (x.P166 (t + 1) l) s)) st := by
  obtain ⟨hU, len, hrun, hlen⟩ := hA.p
  obtain ⟨e3, -, -, h64⟩ := hx.lohi hA.fixed
  obtain ⟨-, -, -, hu, hlo, hhi, g40⟩ := id hU
  have hc1 : BinOp.apply .add .W64 (g 40) (w64 1) = w64 (t + 1) := by rw [g40, add_n]
  have ht : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 40) (.lit 1)) (.var 3)).eval (c160.envAt k g st.data) =
      decide (t + 1 = x.c.stop) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 40) (w64 1)) (g 3) = _
    rw [hc1, e3, eq_n (by omega) h64]
  refine At2.walk hp hA w160 ⟨trivial, trivial, trivial⟩ ⟨fun s ⟨hm, hc, hpc⟩ ↦ .done _ (.inl ?_),
    fun s ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ?_), trivial⟩
  · have hb := of_decide_eq_true (ht.symm.trans hc.1)
    exact hx.edgeB hA hU.1 hrun hm hpc w160_x fun hgo hr ↦ ⟨hU.1, hU.2.1.2.2.2.2.2, l,
      hx.DU_end hu hb ⟨len, hr, hlen⟩⟩
  · have hb := of_decide_eq_false (ht.symm.trans hc.1)
    refine ⟨by omega, hx.edgeB hA hU.1 hrun hm hpc w160_e fun hgo hr ↦ ⟨⟨hU.1.congr fun i hi ↦
      gOf_lt (n := 40) (by decide) (by omega), hU.2.1.congr fun i hi ↦ gOf_lt (n := 40) (by decide) (by omega),
      hU.2.2.1.congr fun i hi ↦ gOf_lt (n := 40) (by decide) (by omega), hu, by omega, by omega, hc1⟩,
      hx.DU_next ⟨len, hr, hlen⟩⟩⟩

omit hp in
/-- **A group of the lines after a walk** that an edge checks. -/
theorem Ok.grp_walk {D : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len f : Nat} {A B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH A P g st) (hAr : A.rs = rsG) (hg : x.Gh g) (hrun : x.RunG D l len f st.data)
    {S : SState}
    (hm : Match (A.envAt k g st.data) S s.data) {σ : List (Nat × Sym)} {i : Nat} (hok : Gathered.edgeB σ A B i S = true)
    {o w b : Nat} {r u : Nat → Nat} {F : ProverAsm.Model.Ntt.Buf} (hw : w = x.width) (hle : o + x.group ≤ 8 * len)
    (h : x.Grp w r u F b (Commit.off l.1 (8 * o)) st.data.dmem) :
    x.Grp w r u F b (Commit.off l.1 (8 * o)) s.data.dmem := by
  subst hw
  unfold Gathered.edgeB at hok
  rw [Bool.and_eq_true] at hok
  refine h.of_agree fun i hi ↦ hm.sameOutside_within hA.wf (wi_edge hok.1) _ fun hw ↦ ?_
  exact hx.stack_rtMem (hx.scratch_ret (hx.lim_stack hAr hg (by decide) hw))
    (hx.line_rt hrun.rtIn ((hx.seg hrun.rtIn hx.group_pos hle).2.2.2.2 i hi)).1

omit hp in
/-- **The stage's group is every block's**, in place: the source's replicas of the first block. -/
theorem Ok.stage_blk (hs : x.src = .inPlace) {b b' t : Nat} (ht : t < x.gp.step) {a : BitVec 64} {d : DataMem}
    (h : x.GrpU x.G0 b t a d) : x.GrpU x.G0 b' t a d := by
  intro i hi l' hl'
  have e : ∀ b, x.G0 (x.rowU b t i) l' = x.f0 (x.gp.firstRow + (t + i * x.gp.step)) l' := fun b ↦ by
    show (x.src.model x.msg).buf x.gp.B x.gp.firstRow x.n x.f0 (x.rowU b t i) l' = _
    rw [hs]
    show x.f0 (x.gp.firstRow + x.rowU b t i % x.gp.B) l' = _
    rw [show x.rowU b t i % x.gp.B = _ from (x.gp.group_row hx.gpOk.layer_g b t i ht hi).2.2.1]
  have := h i hi l' hl'
  rw [e b] at this
  rw [e b']
  exact this

omit [Host] hx hp in
/-- A word read as four bytes. -/
theorem bytes4_low (n : Nat) : low .W32 (UnOp.apply (.bytes 0 4) .W64 (w64 n)) = low .W32 (w64 n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, NativeRustcX64.Sym.bytesOf, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits,
    Nat.mul_zero, Nat.pow_zero,
    Nat.div_one]
  omega

/-- **The in-place arm** (`c461`): to the gather's loop. -/
theorem Ok.s461 {t : Nat} {l : BitVec 64 × Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH c461 (x.P461 t l) g st) :
    Eventually (step1 Host.exe) (AtK k x c497 (x.P497 t l)) st := by
  obtain ⟨hU, hs, ⟨len, hrun, hlen⟩, g45, g46, g49⟩ := hA.p
  obtain ⟨hwn, hgn⟩ := unst hU.2.2.2.1
  obtain ⟨g', hA', glt, g90, g91, hg'⟩ := setDiv hA rfl hU.1 (by decide +kernel) (2 ^ x.gp.g)
  let env := c461.envAt k g' st.data
  have L : x.Ld env := hx.ld rfl hg' hrun
  have W := lds L
  have hU' : x.AtU t l g' := hU.congr fun i hi ↦ glt i (by omega)
  have hn0 := hx.nPos; have hn64 := L.n64; have hgl := hx.group_le; have hl := hx.len_le; have hgw := width_le (x := x)
  have v31 : g' 31 = w64 x.group := hU'.2.1.2.2.1.trans (by rw [(inp_lens hs).1])
  have v40 : g' 40 = w64 t := hU'.2.2.2.2.2.2
  have hz : (cZ 96).eval env = false := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 4 96 8) (env.load 4 96 8)) (w64 0) = false
    rw [W.l96, test0_n hn64]
    exact decide_eq_false (by omega)
  have h32 : (c32 (.var 31) 96).eval env = decide (x.group < 2 ^ 32 ∧ x.n < 2 ^ 32) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (g' 31) (env.load 4 96 8)) (w64 32))
      (w64 0) = _
    rw [W.l96, v31, ProverAsm.Commit.X64.Absorb.shr_or_eq_zero (by omega) hn64]
  have hd : x.group / x.n = 2 ^ x.gp.g ∧ x.group % x.n = 0 := by
    rw [hgn]; exact ⟨Nat.mul_div_cancel _ hn0, Nat.mul_mod_left _ _⟩
  have hja : (cJa (.load 4 96 8) 31).eval env = false := by
    show ((!CmpOp.apply .ult .W64 (env.load 4 96 8) (BinOp.apply .sub .W64 (g' 31) (g' 91))) &&
      !CmpOp.apply .eq .W64 (env.load 4 96 8) (BinOp.apply .sub .W64 (g' 31) (g' 91))) = false
    rw [g91, sub_0, v31, W.l96, ja_n (by omega) hn64]
    exact decide_eq_false (by omega)
  have hF := hx.first_le (t := t) (b := x.gp.firstBlock) le_rfl
  have fin : ∀ {S : SState} {s : MachineState}, Match env S s.data → Stop.Ok env k s (.at 497) →
      Gathered.edgeB σ461g c461 c497 497 S = true → AtK k x c497 (x.P497 t l) s := fun hm hpc hok ↦
    hx.edgeB hA' hg' hrun hm hpc hok fun hgo hr ↦ ⟨hU'.congr fun i hi ↦ gOf_lt (n := 47) (by decide) (by omega),
      hs, ⟨len, hr, hlen⟩, by
        show BinOp.apply .sub .W64 (g' 31) (g' 91) = _
        rw [g91, sub_0]; exact hU'.2.1.2.2.1, rfl, by
        show BinOp.apply .add .W64 (env.load 7 0 8) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (g' 45)
          (BinOp.apply .sub .W64 (BinOp.apply .add .W64 (g' 40) (g' 49)) (g' 46))) (w64 8)) = _
        rw [L.w, v40, glt 45 (by decide), glt 46 (by decide), glt 49 (by decide), g45, g46, g49, add_n,
          Nat.mul_comm x.gp.firstBlock, sub_n hF, mul_n, mul_n, add_w, dst, Nat.add_zero, Nat.mul_comm x.n], W.l96, by
        show BinOp.apply .shl .W64 (BinOp.apply .mul .W64 (env.load 4 136 8) (env.load 4 96 8)) (w64 3) = _
        rw [W.l136, W.l96, mul_n, shl3_n]⟩
  refine At2.walk hp hA' w461 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun s ⟨_, hc, _⟩ ↦ nope hz hc.1,
    fun s ⟨hm, hc, hpc⟩ ↦ ?_, fun s ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · obtain ⟨h1, h2⟩ := of_decide_eq_true (h32.symm.trans hc.1)
    exact div_thenM hp hA'.wf hm hpc (w := .W32)
      (o := .mem { base := some (.reg .rsp), idx := none, disp := .int64 16 }) (a := x.group) (b := x.n)
      (.inr ⟨rfl, h1, h2⟩) (by decide +kernel) (ra := .un .trunc .W32 (.var 31)) (by decide +kernel) (by decide +kernel)
      (rb := .un (.bytes 0 4) .W64 (.load 4 96 8)) (by decide +kernel) (by omega) hn64 hn0
      (by show UnOp.apply .trunc .W32 (g' 31) = _; rw [v31, ProverAsm.Commit.X64.Absorb.trunc32_apply h1])
      (by show low .W32 (UnOp.apply (.bytes 0 4) .W64 (env.load 4 96 8)) = _; rw [W.l96, bytes4_low])
      (g90.trans (by rw [hd.1])) (g91.trans (by rw [hd.2])) w461a ⟨trivial, trivial, trivial⟩
      ⟨fun s ⟨_, hc, _⟩ ↦ nope hja hc.1, fun s ⟨hm, _, hpc⟩ ↦ .done _ (fin hm hpc w461a_e), trivial⟩
  · exact div_thenM hp hA'.wf hm hpc (w := .W64)
      (o := .mem { base := some (.reg .rsp), idx := none, disp := .int64 16 }) (a := x.group) (b := x.n) (.inl rfl)
      (by decide +kernel) (ra := .var 31) (by decide +kernel) (by decide +kernel)
      (rb := .load 4 96 8) (by decide +kernel) (by omega) hn64 hn0 v31 (congrArg _ W.l96)
      (g90.trans (by rw [hd.1])) (g91.trans (by rw [hd.2])) w461b ⟨trivial, trivial, trivial⟩
      ⟨fun s ⟨_, hc, _⟩ ↦ nope hja hc.1, fun s ⟨hm, _, hpc⟩ ↦ .done _ (fin hm hpc w461b_e), trivial⟩

/-- **The stage gathered** (`c511`): to the last block. -/
theorem Ok.s511 {t : Nat} {l : BitVec 64 × Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH c511 (x.P511 t l) g st) :
    Eventually (step1 Host.exe) (AtK k x c528 (x.P528 t (x.hiB - 1) l)) st := by
  obtain ⟨hU, hs, ⟨len, hrun, hlen⟩, hG⟩ := hA.p
  have hg := hU.1
  let env := c511.envAt k g st.data
  have W := lds (env := env) (hx.ld rfl hg hrun)
  obtain ⟨g1, g2, g3, h1, h2⟩ := hx.blk_ghosts W
  obtain ⟨hwn, hgn⟩ := unst hU.2.2.2.1
  have hs0 := (inp_lens hs).1
  have e32 : g 32 = Commit.off l.1 (8 * 0) := hU.2.1.2.2.2.1.trans (off_zero _).symm
  refine At2.walk hp hA w511 ⟨trivial, trivial, trivial⟩ ⟨fun s ⟨_, hc, _⟩ ↦ nope (hx.blk_test W) hc.1,
    fun s ⟨hm, hc, hpc⟩ ↦ .done _ (hx.edgeB hA hg hrun hm hpc w511_e fun hgo hr ↦ ⟨
      ⟨hU.congr fun i hi ↦ gOf_lt (n := 41) (by decide) hi, h1, h2, g1, g2⟩, hs, g3, ⟨len, ?_, hlen⟩, ?_⟩), trivial⟩
  · rw [Nat.sub_add_cancel (by omega)]
    exact hr
  · show x.GrpU _ _ _ (g 32) _
    rw [e32] at hG ⊢
    exact hx.grp_walk hA rfl hg hrun hm w511_e hwn.symm (by omega) (grpU_iff.mp hG)

omit hx hp in
/-- **A cut for another return address**: its state does not read it. -/
theorem at2_ret {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH A P g st) (r : Nat) (hf : stFree none A.S = true) :
    At2 k x.m0 fsz x.Out NoH { A with ret := r } P g st :=
  ⟨hA.pc, hA.fixed, ⟨hA.wf.noWrap, hA.wf.mapped, hA.wf.disjointOf⟩, Match.ret hA.m hf, hA.kept, hA.frame, hA.outer,
    hA.born, hA.p⟩

/-- **A block's `run_layers`, in place** (`c528`): the first block in the stage, another from the stage into the
scratch. -/
theorem Ok.s528 (hrl : RunLayersSpecD x.Sr) {t b : Nat} {l : BitVec 64 × Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 fsz x.Out NoH c528 (x.P528 t b l) g st) :
    Eventually (step1 Host.exe) (fun s ↦ (x.gp.firstBlock < b ∧ AtK k x c610 (x.P610 t b l) s) ∨
      (b = x.gp.firstBlock ∧ AtK k x c565 (x.P565 t l) s) ∨ AtStop s) st := by
  obtain ⟨hB, hs, g43, ⟨len, hrun, hlen⟩, hG⟩ := hA.p
  have hU := hB.1
  have hg := hU.1
  let env := c528.envAt k g st.data
  have L : x.Ld env := hx.ld rfl hg hrun
  have W := lds L
  obtain ⟨hwn, hgn⟩ := unst hU.2.2.2.1
  obtain ⟨hs0, hc0⟩ := inp_lens hs
  have htl := hx.t_lt hU.2.2.2.1 hU.2.2.2.2.2.1
  have hle := hB.2.1; have hlt := hB.2.2.1
  have hb64 := hx.blk64 (Nat.le_of_lt hlt)
  have hg40 : g 40 = w64 t := hU.2.2.2.2.2.2
  have hF := hx.first_le (t := t) hle
  have e32 : g 32 = Commit.off l.1 (8 * 0) := hU.2.1.2.2.2.1.trans (off_zero _).symm
  have e33 : g 33 = Commit.off l.1 (8 * x.stageLen) := hU.2.1.2.2.2.2.1
  have e43 : ∀ A : Cut2, (prS 43).eval (A.envAt k g st.data) = w64 b := fun A ↦ by
    show BinOp.apply .sub .W64 (g 43) (w64 1) = _
    rw [g43, sub_n (by omega), Nat.add_sub_cancel]
  have ht : (SBool.not (.cmp .eq .W64 (prS 43) (.load 4 112 8))).eval env = decide (b ≠ x.gp.firstBlock) := by
    show (!CmpOp.apply .eq .W64 ((prS 43).eval env) (env.load 4 112 8)) = _
    rw [e43, W.l112, eq_n hb64 (by omega)]
    exact (decide_not).symm
  have hG0 : x.Grp x.width (fun _ ↦ t) id x.G0 b (Commit.off l.1 (8 * 0)) st.data.dmem := by
    rw [hwn, ← e32]; exact grpU_iff.mp (hx.stage_blk hs htl hG)
  -- the facts after a call, from the walk's cut `A`
  have done : ∀ (A : Cut2), A.rs = rsG → ∀ {a : BitVec 64} {d : MachineData},
      x.RunG (x.DU t (b + 1)) l len busy d → x.Grp x.width (fun _ ↦ t) id x.LG b a d.dmem →
      (x.gp.firstBlock < b → x.Grp x.width (fun _ ↦ t) id x.G0 x.gp.firstBlock (Commit.off l.1 (8 * 0)) d.dmem) →
      x.DoneU true t b l a (gOf σ528 (A.envAt k g st.data)) d ∧
        gOf σ528 (A.envAt k g st.data) 55 = w64 (x.wordU t b) := by
    intro A hAr a d hr hGr hS
    have L : x.Ld (A.envAt k g st.data) := hx.ld hAr hg hrun
    have W := lds L
    refine ⟨⟨hB.congr fun i hi ↦ gOf_lt (n := 43) (by decide) hi, ⟨hs, fun h ↦ ?_⟩, e43 A, ⟨len, hr, hlen⟩, ?_, L.w,
      W.l96,
      W.l136, W.l128, L.winN, L.winF⟩, ?_⟩
    · have := hS h
      rw [hwn, ← e32] at this
      exact this
    · rw [hwn] at hGr
      exact hGr
    · show BinOp.apply .mul .W64 (BinOp.apply .sub .W64 (BinOp.apply .add .W64 (g 40) (BinOp.apply .mul .W64
        ((A.envAt k g st.data).load 4 128 8) ((prS 43).eval (A.envAt k g st.data))))
        ((A.envAt k g st.data).load 6 24 8))
        ((A.envAt k g st.data).load 6 16 8) = _
      rw [e43, hg40, W.l128, L.winF, L.winN, mul_n, add_n, sub_n hF, mul_n]
      rfl
  refine At2.walk hp hA w528 ⟨trivial, rfl, trivial⟩ ⟨fun s ⟨hm, hc, hpc⟩ ↦ ?_, fun s ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hAo : At2 k x.m0 fsz x.Out NoH c528o (x.P528 t b l) g st := at2_ret hA 610 w528_r.1
    refine walk_then hp w528b hAo.wf ⟨rfl, trivial⟩ hpc (Match.ret hm w528_r.2) ⟨fun s ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    have hne := of_decide_eq_true (ht.symm.trans hc.1)
    have hc1 : x.scratchLen = x.group := hc0 (by have h : x.hiB = x.gp.firstBlock + x.nB := rfl; omega)
    refine (hx.rlCall hrl hAo rfl hg hU.2.1 hrun hm hpc w528_o w528_oa hlt (o := x.stageLen) (by omega) e33
      (hU.2.1.2.1.trans (by rw [hc1])) (e43 _) (os := some 0) (fun o' ho' ↦ ?_) (fun h ↦ by cases h) (r := fun _ ↦ t)
      (s := id) (fun _ ↦ htl) hG0 (P' := x.P610 t b l) fun hgo d hr hGr hkeep ↦ ⟨by omega, ?_⟩).mono fun s h ↦
        h.elim (fun h ↦ .inl ⟨by omega, h⟩) fun h ↦ .inr (.inr h)
    · cases ho'
      exact ⟨by omega, _, _, rfl, e32, hU.2.1.2.2.1.trans (by rw [hs0])⟩
    · refine done c528o rfl hr ?_ fun _ ↦ hkeep 0 _ _ _ _ (by omega) (by rw [hwn, ← e32]; exact grpU_iff.mp hG)
      show x.Grp _ _ _ _ _ (g 33) _
      rw [e33]; exact hGr
  · have hbe : b = x.gp.firstBlock := by
      have := of_decide_eq_false (ht.symm.trans hc.1)
      omega
    subst hbe
    refine (hx.rlCall hrl hA rfl hg hU.2.1 hrun hm hpc w528_f w528_fa hlt (o := 0) (by omega) e32
      (hU.2.1.2.2.1.trans (by rw [hs0])) (e43 _) (os := none) (fun _ h ↦ by cases h) (fun _ ↦ rfl) (r := fun _ ↦ t)
      (s := id) (fun _ ↦ htl) hG0 (P' := x.P565 t l) fun hgo d hr hGr _ ↦ ?_).mono fun s h ↦
        h.elim (fun h ↦ .inr (.inl ⟨rfl, h⟩)) fun h ↦ .inr (.inr h)
    refine done c528 rfl hr ?_ fun h ↦ absurd h (Nat.lt_irrefl _)
    show x.Grp _ _ _ _ _ (g 32) _
    rw [e32]; exact hGr

omit hp in
/-- The in-place drains' addresses, from the site's ghosts. -/
theorem Ok.addrI {t b : Nat} {l : BitVec 64 × Nat} {a : BitVec 64} {g : Nat → BitVec 64} {d : MachineData}
    (hD : x.DoneU true t b l a g d) (g55 : g 55 = w64 (x.wordU t b)) {env : Env} (hv : ∀ i < 90, env.vars i = g i) :
    dstU.eval env = x.w + w64 (x.wordU t b * 8) ∧
      (stS (.var 54) (.var 47)).eval env = w64 (8 * (x.gp.step * x.n)) ∧
      dstW.eval env = x.w + w64 (x.wordU t b * 8) ∧
      (Sym.bin .mul .W64 (.var 54) (.var 47)).eval env = w64 (x.gp.step * x.n) := by
  obtain ⟨hB, -, -, -, -, g53, g47, g54, g44, g45, g46⟩ := hD
  have hF := hx.first_le (t := t) hB.2.1
  have hg40 : g 40 = w64 t := hB.1.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · show BinOp.apply .add .W64 (env.vars 53) (BinOp.apply .mul .W64
      (BinOp.apply .mul .W64 (env.vars 45) (BinOp.apply .sub .W64
      (BinOp.apply .add .W64 (env.vars 40) (BinOp.apply .mul .W64 (env.vars 44) (env.vars 41))) (env.vars 46)))
        (w64 8)) = _
    rw [hv 53 (by decide), hv 45 (by decide), hv 40 (by decide), hv 44 (by decide), hv 41 (by decide),
      hv 46 (by decide),
      g53, g45, hg40, g44, hB.2.2.2.1, g46, mul_n, add_n, sub_n hF, mul_n, mul_n, add_w, Nat.mul_comm x.n]
    rfl
  · show BinOp.apply .shl .W64 (BinOp.apply .mul .W64 (env.vars 54) (env.vars 47)) (w64 3) = _
    rw [hv 47 (by decide), hv 54 (by decide), g47, g54, mul_n, shl3_n]
  · show BinOp.apply .add .W64 (env.vars 53) (BinOp.apply .mul .W64 (env.vars 55) (w64 8)) = _
    rw [hv 53 (by decide), hv 55 (by decide), g53, g55, mul_n, add_w]
  · show BinOp.apply .mul .W64 (env.vars 54) (env.vars 47) = _
    rw [hv 47 (by decide), hv 54 (by decide), g47, g54, mul_n]

/-- **The first block's drain** (`c565`), from the stage: to its head. -/
theorem Ok.s565 {t : Nat} {l : BitVec 64 × Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH c565 (x.P565 t l) g st) :
    Eventually (step1 Host.exe) (fun s ↦ AtK k x c841 (x.P841 t l) s ∨ AtK k x c730 (x.P730 t l) s) st := by
  obtain ⟨hD, g55⟩ := hA.p
  obtain ⟨hB, ⟨hs, -⟩, -⟩ := id hD
  obtain ⟨hs0, -⟩ := inp_lens hs
  have hU := hB.1
  refine (hx.siteU hp site565 (by decide) hA (ga := 32) (o := 0) hD (hU.2.1.2.2.2.1.trans (off_zero _).symm) (by omega)
    (fun _ h ↦ absurd h (Nat.lt_irrefl _)) (hU.2.1.2.2.1.trans (by rw [hs0])) (fun h ↦ (hU.2.2.1.1 h).2)
    (hU.2.2.1.2.2.trans (by rw [hs0])) rfl (by decide) (fun env _ hv ↦ (hx.addrI hD g55 hv).1)
    (fun env _ hv ↦ (hx.addrI hD g55 hv).2.1) rfl (fun env _ hv ↦ (hx.addrI hD g55 hv).2.2.1)
    (fun env _ hv ↦ (hx.addrI hD g55 hv).2.2.2)).mono fun s h ↦ ?_
  rcases h with ⟨g', h⟩ | ⟨g', h⟩
  · obtain ⟨h1, h2, h3⟩ := h.p
    exact .inl ⟨g', at2_imp h ⟨by rw [h3 32 (by decide)]; exact h1, h2⟩⟩
  · obtain ⟨h1, h2, h3⟩ := h.p
    exact .inr ⟨g', at2_imp h ⟨by rw [h3 32 (by decide)]; exact h1, h2⟩⟩

/-- **Another block's drain** (`c610`), from the scratch: to its head. -/
theorem Ok.s610 {t b : Nat} {l : BitVec 64 × Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH c610 (x.P610 t b l) g st) :
    Eventually (step1 Host.exe) (fun s ↦ AtK k x c905 (x.P905 t b l) s ∨ AtK k x c776 (x.P776 t b l) s) st := by
  obtain ⟨hlt, hD, g55⟩ := hA.p
  obtain ⟨hB, ⟨hs, -⟩, -⟩ := id hD
  obtain ⟨hs0, hc0⟩ := inp_lens hs
  have hc1 : x.scratchLen = x.group :=
    hc0 (by have h : x.hiB = x.gp.firstBlock + x.nB := rfl; have := hB.2.2.1; omega)
  have hU := hB.1
  refine (hx.siteU hp site610 (by decide) hA (ga := 33) (o := x.stageLen) hD hU.2.1.2.2.2.2.1 (by omega)
    (fun _ _ ↦ by omega) (hU.2.1.2.1.trans (by rw [hc1])) (fun h ↦ (hU.2.2.1.1 h).1)
    (hU.2.2.1.2.1.trans (by rw [hc1])) rfl (by decide) (fun env _ hv ↦ (hx.addrI hD g55 hv).1)
    (fun env _ hv ↦ (hx.addrI hD g55 hv).2.1) rfl (fun env _ hv ↦ (hx.addrI hD g55 hv).2.2.1)
    (fun env _ hv ↦ (hx.addrI hD g55 hv).2.2.2)).mono fun s h ↦ ?_
  rcases h with ⟨g', h⟩ | ⟨g', h⟩
  · obtain ⟨h1, h2, h3⟩ := h.p
    exact .inl ⟨g', at2_imp h ⟨hlt, by rw [h3 33 (by decide)]; exact h1, h2⟩⟩
  · obtain ⟨h1, h2, h3⟩ := h.p
    exact .inr ⟨g', at2_imp h ⟨hlt, by rw [h3 33 (by decide)]; exact h1, h2⟩⟩

/-- **A block done, in place** (`c522`): to the block before, or to the task's end. -/
theorem Ok.s522 {t b : Nat} {l : BitVec 64 × Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH c522 (x.EndU true t b l) g st) :
    Eventually (step1 Host.exe) (fun s ↦ (b = x.gp.firstBlock ∧ AtK k x c160 (x.P160 t l) s) ∨
      (x.gp.firstBlock < b ∧ AtK k x c528 (x.P528 t (b - 1) l) s)) st := by
  obtain ⟨hB, ⟨hs, hS⟩, g43, len, hrun, hlen⟩ := hA.p
  have hU := hB.1
  have hle := hB.2.1
  obtain ⟨hwn, -⟩ := unst hU.2.2.2.1
  have hs0 := (inp_lens hs).1
  have ht := latch_test (x := x) (g := g) (env := c522.envAt k g st.data) (fun _ ↦ rfl)
    (hx.blk64 (Nat.le_of_lt hB.2.2.1)) hB.2.2.2.2 g43 hle
  refine At2.walk hp hA w522 ⟨trivial, trivial, trivial⟩ ⟨fun s ⟨hm, hc, hpc⟩ ↦ .done _ (.inl ?_),
    fun s ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ?_), trivial⟩
  · have hb := of_decide_eq_true (ht.symm.trans hc.1)
    subst hb
    exact ⟨rfl, hx.edgeB hA hU.1 hrun hm hpc w522_x fun hgo hr ↦ ⟨hU.congr fun _ _ ↦ rfl, len, hr, hlen⟩⟩
  · have hb := of_decide_eq_false (ht.symm.trans hc.1)
    have hsub : b - 1 + 1 = b := by omega
    have hG := hS (by omega)
    have e32 : g 32 = Commit.off l.1 (8 * 0) := hU.2.1.2.2.2.1.trans (off_zero _).symm
    refine ⟨by omega, hx.edgeB hA hU.1 hrun hm hpc w522_e fun hgo hr ↦ ⟨⟨hU.congr fun i hi ↦
      gOf_lt (n := 41) (by decide) hi, by omega, by have := hB.2.2.1; omega, ?_, hB.2.2.2.2⟩, hs, ?_, ⟨len, ?_, hlen⟩,
      ?_⟩⟩
    · show BinOp.apply .sub .W64 (g 41) (w64 1) = _
      rw [hB.2.2.2.1, sub_n (by omega)]
    · rw [hsub]; exact g43
    · rw [hsub]; exact hr
    · show x.GrpU _ _ _ (g 32) _
      rw [e32] at hG ⊢
      exact hx.grp_walk hA rfl hU.1 hrun hm w522_e hwn.symm (by omega) (grpU_iff.mp hG)

/-! ## The loops -/

/-- **The blocks of a task of the replicas**, from block `fb + n` to the first. -/
theorem Ok.blksR (hrl : RunLayersSpecD x.Sr) (hI : Inner k x) {t : Nat} {l : BitVec 64 × Nat} : ∀ n (st : MachineState),
    AtK k x c196 (x.P196 t (x.gp.firstBlock + n) l) st →
    Eventually (step1 Host.exe) (fun s ↦ AtK k x c160 (x.P160 t l) s ∨ AtStop s) st := by
  -- a block, to its end
  have blk : ∀ {b : Nat} {st : MachineState}, AtK k x c196 (x.P196 t b l) st →
      Eventually (step1 Host.exe) (fun s ↦ AtK k x c189 (x.EndU false t b l) s ∨ AtStop s) st := by
    rintro b st ⟨g, h⟩
    refine Eventually.bind (hx.s196 hp h) fun s ⟨g, h⟩ ↦ Eventually.bind (hI.s245 _ _ _ g s h) fun s ⟨g, h⟩ ↦
      Eventually.bind (hx.s262 hp hrl h) fun s h ↦ ?_
    rcases h with ⟨g, h⟩ | h
    · refine Eventually.bind (hx.s281 hp h) fun s h ↦ ?_
      rcases h with ⟨g, h⟩ | ⟨g, h⟩
      · exact (hI.s431 _ _ _ g s h).mono fun _ h ↦ .inl h
      · exact (hI.s364 _ _ _ g s h).mono fun _ h ↦ .inl h
    · exact .done _ (.inr h)
  intro n
  induction n with
  | zero =>
    intro st h
    refine Eventually.bind (blk h) fun s h ↦ ?_
    rcases h with ⟨g, h⟩ | h
    · refine (hx.s189 hp h).mono fun s h ↦ ?_
      rcases h with ⟨-, h⟩ | ⟨h, -⟩
      · exact .inl h
      · omega
    · exact .done _ (.inr h)
  | succ n ih =>
    intro st h
    refine Eventually.bind (blk h) fun s h ↦ ?_
    rcases h with ⟨g, h⟩ | h
    · refine Eventually.bind (hx.s189 hp h) fun s h ↦ ?_
      rcases h with ⟨h, -⟩ | ⟨-, h⟩
      · omega
      · exact ih s h
    · exact .done _ (.inr h)

/-- **The blocks of a task in place**, from block `fb + n` to the first. -/
theorem Ok.blksI (hrl : RunLayersSpecD x.Sr) (hI : Inner k x) {t : Nat} {l : BitVec 64 × Nat} : ∀ n (st : MachineState),
    AtK k x c528 (x.P528 t (x.gp.firstBlock + n) l) st →
    Eventually (step1 Host.exe) (fun s ↦ AtK k x c160 (x.P160 t l) s ∨ AtStop s) st := by
  -- a block, to its end
  have blk : ∀ {b : Nat} {st : MachineState}, AtK k x c528 (x.P528 t b l) st →
      Eventually (step1 Host.exe) (fun s ↦ AtK k x c522 (x.EndU true t b l) s ∨ AtStop s) st := by
    rintro b st ⟨g, h⟩
    refine Eventually.bind (hx.s528 hp hrl h) fun s h ↦ ?_
    rcases h with ⟨-, g, h⟩ | ⟨rfl, g, h⟩ | h
    · refine Eventually.bind (hx.s610 hp h) fun s h ↦ ?_
      rcases h with ⟨g, h⟩ | ⟨g, h⟩
      · exact (hI.s905 _ _ _ g s h).mono fun _ h ↦ .inl h
      · exact (hI.s776 _ _ _ g s h).mono fun _ h ↦ .inl h
    · refine Eventually.bind (hx.s565 hp h) fun s h ↦ ?_
      rcases h with ⟨g, h⟩ | ⟨g, h⟩
      · exact (hI.s841 _ _ g s h).mono fun _ h ↦ .inl h
      · exact (hI.s730 _ _ g s h).mono fun _ h ↦ .inl h
    · exact .done _ (.inr h)
  intro n
  induction n with
  | zero =>
    intro st h
    refine Eventually.bind (blk h) fun s h ↦ ?_
    rcases h with ⟨g, h⟩ | h
    · refine (hx.s522 hp h).mono fun s h ↦ ?_
      rcases h with ⟨-, h⟩ | ⟨h, -⟩
      · exact .inl h
      · omega
    · exact .done _ (.inr h)
  | succ n ih =>
    intro st h
    refine Eventually.bind (blk h) fun s h ↦ ?_
    rcases h with ⟨g, h⟩ | h
    · refine Eventually.bind (hx.s522 hp h) fun s h ↦ ?_
      rcases h with ⟨h, -⟩ | ⟨-, h⟩
      · omega
      · exact ih s h
    · exact .done _ (.inr h)

/-- **The unstaged passes**, from task `t` to the claim's end; or a stop. -/
theorem Ok.unstaged (helf : GatheredJtElf) (hrl : RunLayersSpecD x.Sr) (hI : Inner k x) {l : BitVec 64 × Nat} :
    ∀ n t (st : MachineState), t + n = x.c.stop → AtK k x c166 (x.P166 t l) st →
      Eventually (step1 Host.exe) (fun s ↦ AtK k x c1516 x.P1516 s ∨ AtStop s) st := by
  have hhi : ∃ m, x.hiB - 1 = x.gp.firstBlock + m := ⟨x.nB - 1, by
    have := hx.nB_pos; have h : x.hiB = x.gp.firstBlock + x.nB := rfl; omega⟩
  obtain ⟨m, hm⟩ := hhi
  intro n
  induction n with
  | zero =>
    rintro t st hn ⟨g, h⟩
    have := h.p.1.2.2.2.2.2.1
    omega
  | succ n ih =>
    rintro t st hn ⟨g, h⟩
    refine Eventually.bind (p := fun s ↦ AtK k x c160 (x.P160 t l) s ∨ AtStop s)
      (Eventually.bind (hx.s166 hp helf h) fun s h ↦ ?_) fun s h ↦ ?_
    · rcases h with ⟨g, h⟩ | ⟨g, h⟩
      · exact Eventually.bind (hx.s178 hp h) fun s h ↦ hx.blksR hp hrl hI m s (hm ▸ h)
      · exact Eventually.bind (hx.s461 hp h) fun s ⟨g, h⟩ ↦ Eventually.bind (hI.s497 _ _ g s h) fun s ⟨g, h⟩ ↦
          Eventually.bind (hx.s511 hp h) fun s h ↦ hx.blksI hp hrl hI m s (hm ▸ h)
    · rcases h with ⟨g, h⟩ | h
      · refine Eventually.bind (hx.s160 hp h) fun s h ↦ ?_
        rcases h with h | ⟨-, h⟩
        · exact .done _ (.inl h)
        · exact ih (t + 1) s (by omega) h
      · exact .done _ (.inr h)

end GCtx

end

end ProverX64V3Clmul.Ntt.Gathered
