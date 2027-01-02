module

public import ProverAsm.Whir.Rec.Weights.FoldState
public import ProverAsm.Whir.Rec.Commit.Small
import all ProverAsm.Whir.Rec.Weights.FoldWalks
import ProverAsm.Whir.Open.Active.Math
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Bus.X64.TableInputs.Powers
import ProverAsm.Heavy

/-!
# The opened rows are folded (x86-64)

`rows_folded`: in a level that is not the last, from block `_712` (directive 4367, `AtOpened`) each run comes to directive 4641 (`AtFolded`), or the process ends at a refused allocation of the values' buffer or
of a row's copy. The panics on the way (an index out of bounds, a logarithm of 0) have no run.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit
open ProverAsm.Model.Whir.Recursive (LevelState openedAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The rows of level `i` are folded**: the machine is at directive 4641, in the model's state after the level's openings. -/
def Folded [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 : MachineData) (i : Nat)
    (level next : Whir.Level) (before s : LevelState) (z : List E) (qs : List Nat) (lam : E) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 4641) ∧ ∃ σ' own, AtFolded rt S σ T pool wp tb cell sc a m0 σ' own i level next before s z qs lam st.data

/-- The number of the folds, as the code has it. -/
def foldE : Sym := .bin .and .W32 (.un .trunc .W32 (.var 19)) (.lit 63)

/-- The number of the rows, as the code has it from the scalars' number. -/
def countE : Sym := .bin .shr .W64 (.bin .and .W64 (.var 18) (.un .neg .W64 (.bin .shl .W64 (.lit 1) foldE))) foldE

end

public section

theorem site_vals : (4403, some rustAllocLabel) ∈ callsIn recCode 0 recCode.length := by decide +kernel

theorem trunc_and63 : ∀ n : Fin 64, BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 n.val)) (BitVec.ofNat 64 63) = BitVec.ofNat 64 n.val := by decide +kernel

theorem and_comm64 (x y : BitVec 64) : BinOp.apply .and .W64 x y = BinOp.apply .and .W64 y x := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_comm]

/-- The code's count of the rows. -/
theorem count_eval {f q : Nat} (hf : f < 64) (hq : q * 2 ^ f < 2 ^ 64) :
    BinOp.apply .shr .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 (q * 2 ^ f)) (UnOp.apply .neg .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 f)))) (BitVec.ofNat 64 f) = BitVec.ofNat 64 q := by
  rw [shl_nat 1 hf, Nat.one_mul, and_comm64, ProverAsm.Whir.Open.neg_and q hf]
  have h : shiftCount .W64 (BitVec.ofNat 64 f) = f := (ProverAsm.Whir.Open.and63 ⟨f, hf⟩).2
  simp only [BinOp.apply, low_W64, ext_W64, h]
  apply BitVec.eq_of_toNat_eq
  have h0 := Nat.two_pow_pos f
  have h1 : q ≤ q * 2 ^ f := Nat.le_mul_of_pos_right q h0
  show (BitVec.ofNat 64 (q * 2 ^ f) >>> f).toNat = _
  rw [BitVec.toNat_ushiftRight, nat64 hq, nat64 (by omega), Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ h0]

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {k kd i : Nat} {level next : Whir.Level} {before s : LevelState} {z : List E} {qs : List Nat} {lam : E} {rows : List E} {st s0 : MachineState}

/-- **The opened rows of level `i` are folded.** Conditions not shown together: no state is given here that meets all the premises. -/
theorem rows_folded (hp : Placed recCode k) (hpd : Placed spanCode kd) (halloc : RustAllocSpec rt Sr) (hmc : MemcpySpec rt Sr) (hfree : FreeSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (hSr40 : 40 ≤ Sr)
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hv : a.levels[i]? = some level) (hnx : a.levels[i + 1]? = some next)
    (hop : openedAt keccakF1600 a.levels (recStart a W) i = some (s, z, qs, lam))
    (h : AtOpened rt S σ T pool wp tb cell sc a m0 σ' own i level next before s z qs lam rows st.data) (hpc : st.pc = Host.addrOf (k + 4367)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (Folded k rt S σ T pool wp tb cell sc a m0 i level next before s z qs lam st' ∧ Reaches s0 st') ∨ StageStop (recStage k) s0 st') st := by
  have hfr : recFrame = 7816 := rfl
  have hS : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hl : Whir.ladder a.μ a.ρ = some a.levels := hE.pre.2.2.2.2.2.2.2.1
  have Z := opened_sizes (start := recStart a W) hl hv hnx hop
  obtain ⟨lines', hk⟩ := h.base.kept
  set f := level.fold with hfd
  set q := qs.length with hqd
  have hf64 : f < 64 := by have := Z.fold; omega
  have hq0 : 0 < q := Z.queries.1
  have hqs : q ≤ 1000 := Z.queries.2
  have hN0 : 0 < 2 ^ f := Nat.two_pow_pos f
  have hN31 : 2 ^ f ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by have := Z.fold; omega)
  have hlen : rows.length = q * 2 ^ f := by rw [h.len, Nat.mul_comm]
  have hq1 : 1 * 2 ^ f ≤ q * 2 ^ f := Nat.mul_le_mul_right _ hq0
  have hq2 : q * 2 ^ f ≤ 1000 * 2 ^ 30 := Nat.mul_le_mul hqs hN31
  -- The blocks.
  obtain ⟨rp, w224, -, hrh⟩ := h.rowsAt
  obtain ⟨rb, hrb, rfl, hrbn⟩ := hrh.resolve_left (by omega)
  obtain ⟨cp, ⟨hcv, -⟩, hch⟩ := h.base.tables.2.1
  rw [Z.rs] at hcv hch
  obtain ⟨cb, hcb, rfl, hcbn⟩ := hch.resolve_left (by have := Z.fold; omega)
  obtain ⟨-, -, -, -, -, -, -, cv8, cv16⟩ := ProverAsm.Whir.Rec.Rounds.vec_words hcv
  obtain ⟨qp, ⟨hqv, -⟩, -⟩ := h.queried.1
  obtain ⟨-, -, -, -, -, -, -, qv8, qv16⟩ := ProverAsm.Whir.Rec.Rounds.vec_words hqv
  obtain ⟨pp, ⟨hpv, -⟩, hph⟩ := h.queried.2.2.1
  have hpl : (powers lam qs.length).length = q := ProverAsm.Bus.X64.TableInputs.powers_length _ _
  rw [hpl] at hpv hph
  obtain ⟨pb, hpb, rfl, hpbn⟩ := hph.resolve_left (by omega)
  obtain ⟨-, -, -, -, -, -, -, pv8, pv16⟩ := ProverAsm.Whir.Rec.Rounds.vec_words hpv
  have w704 : FrWord m0 704 f st.data := by rw [nat64 (by omega)] at cv16; exact cv16
  have w696 : FrWord m0 696 cb.1.toNat st.data := cv8
  have w1872 : FrWord m0 1872 q st.data := by rw [nat64 (by omega)] at qv16; exact qv16
  have w1864 : FrWord m0 1864 qp.toNat st.data := qv8
  have w2160 : FrWord m0 2160 pb.1.toNat st.data := pv8
  have w2168 : FrWord m0 2168 q st.data := by rw [nat64 (by omega)] at pv16; exact pv16
  have w536 : FrWord m0 536 384307168202282325 st.data := by
    have hw := h.base.fixed.words (536, (2 ^ 63 - 1) / 24) (by simp [recFixed])
    rw [h.base.fixed.rsp] at hw
    exact hw
  have w536' : FrWord m0 536 (BitVec.ofNat 64 384307168202282325).toNat st.data := word_nat w536
  have hE0 : ∀ m : MachineData, Extra S m0 m [] := fun m ↦ ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩
  have fin : ∀ {lim : List (Nat × Nat × Nat)}, (lim.all fun p ↦ p.1 == 0 && Nat.ble (p.2.2 + 40) recFrame) = true → ∀ {es : List (BitVec 64 × Nat)} {o o' : List (BitVec 64 × Nat)} (p : Nat × Nat × Nat), p ∈ lim → (p.1 = 0 ∧ p.2.2 + 40 ≤ recFrame) ∨
      ∃ i r, p.1 = i + 1 ∧ es[i]? = some r ∧ p.2.2 ≤ r.2 ∧ ∃ c ∈ o, c ∉ o' ∧ ∀ q, InRange r.1 r.2 q → InRange c.1 c.2 q := by
    intro lim h es o o' p hp
    have := List.all_eq_true.mp h _ hp
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at this
    exact .inl this
  -- The span's drop.
  let g0 := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) []
  have hA0 : WideAt m0 recFrame [] at0 g0 := rfl
  refine seg_walk H hS hp hk w0 hA0 (hE0 _) hpc (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨rfl, trivial⟩ hr ⟨fun s1 hl1 hr1 ↦ ?_, trivial⟩
  · simp only [at0, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr h.one)
    · exact .inr (.inl ⟨3136, rfl, h.r15⟩)
  · simp only [at0, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · exact ⟨rfl, .inl ⟨rfl, by decide, h.span.1⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, h.span.2⟩⟩
  obtain ⟨hM1, fw1, rg1, rp1⟩ := seg_leaf (own1 := own) H hAr hS hk hA0 (hE0 _) (fun _ h ↦ h) hl1 (f' := recFrame + 8) (o := 0) rfl (by omega) w_lims.1 (fin (by decide))
  have w3136 := fw1 (o := 3136) (v := .lit 2) (by decide +kernel)
  have g1 : reg s1.data .rdi = fr m0 3136 := rp1 .rdi rfl
  have hst : StackOk s1.data 40 := (hM1.kept.rtPre H (by omega) (Sr := 40) (by omega)).1
  obtain ⟨n1, n2⟩ := frame_nat H hM1.kept hS (o := 3136) (by decide)
  have hrs := H.rsp
  have hsubr : (rspOf s1.data - BitVec.ofNat 64 40).toNat = (rspOf m0).toNat - (recFrame + 8) - 40 := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), n2]
  have hsp := span_spec hpd hst (by rw [g1]; exact w3136) (by rw [g1]; unfold NoWrap; omega) (by rw [g1]; unfold Apart; omega)
  rw [show (⟨s1.data, Kraken.label! spanL⟩ : MachineState) = s1 from by rw [← hl1.2.2.1]] at hsp
  refine (eventually_reaches hsp).bind fun s2 ⟨hQ, hr12⟩ ↦ ?_
  have hr2 := hr1.trans hr12
  have hM2 : Way rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own recFrame σ' lines' own (frOf lim0) s2.data :=
    ⟨hM1.toMid.quiet H hAr (by omega) hQ, hM1.state.trans fun b hb q hx ↦ hQ.same q fun hs ↦ H.stk_blocks (H.stkR.mpr (by have := (hM1.kept.callee_stk H (by omega)).mp hs; omega)) ⟨_, List.mem_cons_self, List.mem_singleton.mp hb ▸ hx⟩⟩
  have hpc2 : s2.pc = Host.addrOf (k + 4375) := hQ.pc.trans hl1.2.2.2
  -- The rows are counted.
  have mv : ∀ {m : MachineData} {σ1 : RtState} {o1 : List (BitVec 64 × Nat)} {L : List (Nat × Nat)} {fq o x : Nat}, Way rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own fq σ1 lines' o1 L m →
      clear L o = true → o + 8 ≤ frN → FrWord m0 o x st.data → FrWord m0 o x m := fun hM hc ho hw ↦ hM.word hw hc ho
  let g1' := gv s2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 (q * 2 ^ f), BitVec.ofNat 64 f, BitVec.ofNat 64 q]
  have hA1 : WideAt m0 recFrame [] at1 g1' := rfl
  have e63 : foldE.eval (at1.envAt k g1' s2.data) = BitVec.ofNat 64 f := trunc_and63 ⟨f, hf64⟩
  refine seg_walk H hS hp hM2.kept w1 hA1 (hE0 _) hpc2 (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial⟩ hr2 ⟨fun s3 hl3 hr3 ↦ ?_, trivial⟩
  · simp only [at1, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr ((hQ.saved.1 _ rfl).trans (rg1 .r12 rfl)))
    · refine .inr (.inr ((hQ.saved.1 _ rfl).trans ((rg1 .r14 rfl).trans ?_)))
      exact reg_nat (h.rowsLen.trans hlen)
  · simp only [at1, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (mv hM2 (o := 704) (by decide) (by decide) w704)⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (mv hM2 (o := 1872) (by decide) (by decide) w1872)⟩⟩
  have ec : countE.eval (at1.envAt k g1' s2.data) = BitVec.ofNat 64 q := by
    show BinOp.apply .shr .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 (q * 2 ^ f)) (UnOp.apply .neg .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (foldE.eval _)))) (foldE.eval _) = _
    rw [e63]
    exact count_eval hf64 (by omega)
  obtain ⟨hM3, fw3, rg3, -⟩ := seg_leaf H hAr hS hM2.kept hA1 (hE0 _) hM2.sub hl3 (f' := recFrame) (o := 8) rfl (by omega) w_lims.2.1 (fin (by decide))
  have hM3 := hM2.trans_keep hM3
  have r11 : reg s3.data .r11 = BitVec.ofNat 64 q := by
    refine (rg3 .r11 (v := .ite (.cmp .ult .W64 (.var 20) countE) (.var 20) countE) rfl).trans ?_
    show (if _ = true then BitVec.ofNat 64 q else countE.eval _) = _
    rw [ec]
    exact ite_self _
  have v16 : FrWord m0 16 f s3.data := by have := fw3 (o := 16) (v := .var 19) (by decide +kernel); rwa [show ((Sym.var 19).eval (at1.envAt k g1' s2.data)).toNat = f from nat64 (by omega)] at this
  have v48 : FrWord m0 48 f s3.data := by have := fw3 (o := 48) (v := foldE) (by decide +kernel); rwa [e63, nat64 (by omega)] at this
  have v96 : FrWord m0 96 (2 ^ f) s3.data := by
    have := fw3 (o := 96) (v := .bin .shl .W64 (.lit 1) foldE) (by decide +kernel)
    rwa [show (Sym.bin .shl .W64 (.lit 1) foldE).eval (at1.envAt k g1' s2.data) = BitVec.ofNat 64 (2 ^ f) by
      show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (foldE.eval _) = _
      rw [e63, shl_nat 1 hf64, Nat.one_mul], nat64 (by omega)] at this
  have v168 : FrWord m0 168 q s3.data := by have := fw3 (o := 168) (v := .var 20) (by decide +kernel); rwa [show ((Sym.var 20).eval (at1.envAt k g1' s2.data)).toNat = q from nat64 (by omega)] at this
  have v1504 : FrWord m0 1504 2 s3.data := fw3 (o := 1504) (v := .lit 2) (by decide +kernel)
  have x13 : reg s3.data .r13 = reg st.data .r13 := (rg3 .r13 rfl).trans ((hQ.saved.1 _ rfl).trans (rg1 .r13 rfl))
  -- The values' buffer.
  let gN := gv s3.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 q, qp]
  have hAN : WideAt m0 recFrame [] atN gN := rfl
  have e24 : BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 q) (BitVec.ofNat 64 8)) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 q) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = BitVec.ofNat 64 (24 * q) := by
    rw [mulN, mulN, ProverAsm.Commit.X64.Keep.add_nat, show q * 8 + q * 8 * 2 = 24 * q by omega]
  refine seg_walk H hS hp hM3.kept wN hAN (hE0 _) hl3.2.2 (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial, rfl, trivial⟩ hr3 ⟨fun s4 hl4 _ ↦ ?_, fun s4 hl4 _ ↦ ?_, fun s4 hl4 _ ↦ ?_, fun s4 hl4 hr4 ↦ ?_, trivial⟩
  · simp only [atN, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr r11)
  · simp only [atN, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · exact ⟨rfl, .inl ⟨rfl, by decide, mv hM3 (o := 1864) (by decide) (by decide) w1864⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, mv hM3 (o := 536) (by decide) (by decide) w536'⟩⟩
  · exfalso
    have h1 : ((!CmpOp.apply .ult .W64 (BitVec.ofNat 64 q) (BitVec.ofNat 64 384307168202282325)) && (!CmpOp.apply .eq .W64 (BitVec.ofNat 64 q) (BitVec.ofNat 64 384307168202282325))) = true := hl4.2.1.1
    rw [ProverAsm.Commit.X64.Keep.ult_nat (by omega) (by decide), ProverAsm.Commit.X64.Keep.eq_nat (by omega) (by decide), decide_eq_true (by omega : q < 384307168202282325)] at h1
    exact absurd h1 (by simp)
  · exfalso
    have h1 := ofNat_inj64 (by omega) (by decide) ((and_same _).symm.trans ((is_eq hl4.2.1.1).mpr rfl) : BitVec.ofNat 64 q = BitVec.ofNat 64 0)
    omega
  · exfalso
    have h1 : BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 q) (BitVec.ofNat 64 8)) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 q) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = BitVec.ofNat 64 0 :=
      (and_same _).symm.trans ((is_eq hl4.2.1.2.1).mpr rfl)
    rw [e24] at h1
    have := ofNat_inj64 (by omega) (by decide) h1
    omega
  obtain ⟨hM4, fw4, rg4, -⟩ := seg_leaf H hAr hS hM3.kept hAN (hE0 _) hM3.sub hl4 (f' := recFrame + 8) (o := 0) rfl (by omega) w_lims.2.2.1 (fin (by decide))
  have u16 := hM4.word v16 (by decide) (by decide)
  have u48 := hM4.word v48 (by decide) (by decide)
  have u96 := hM4.word v96 (by decide) (by decide)
  have u168 := hM4.word v168 (by decide) (by decide)
  have u1504 := hM4.word v1504 (by decide) (by decide)
  have u40 : FrWord m0 40 q s4.data := by have := fw4 (o := 40) (v := .var 18) (by decide +kernel); rwa [show ((Sym.var 18).eval (atN.envAt k gN s3.data)).toNat = q from nat64 (by omega)] at this
  have u200 : FrWord m0 200 qp.toNat s4.data := fw4 (o := 200) (v := .var 19) (by decide +kernel)
  have u1536 : FrWord m0 1536 0 s4.data := fw4 (o := 1536) (v := .lit 0) (by decide +kernel)
  have hM4 := hM3.trans_keep hM4
  have x13 := (rg4 .r13 rfl).trans x13
  have x14 : reg s4.data .r14 = BitVec.ofNat 64 8 := rg4 .r14 rfl
  refine alloc_mid halloc H hAr hSr site_vals (Way.start hM4.kept) hl4.2.2.1 hl4.2.2.2 hr4 (n := 24 * q) (by omega) ?_ (rg4 .rsi rfl) (fun s5 σ5 hM5 hpc5 h0 hsv5 hr5 hstop ↦ ?_) fun s5 σ5 hM5 hpc5 h0 hal8 hno hsv5 hr5 ↦ ?_
  · rw [(rg4 .rdi rfl).trans e24]
    exact nat64 (by omega)
  all_goals
    have y16 := hM5.word u16 rfl (by decide)
    have y48 := hM5.word u48 rfl (by decide)
    have y40 := hM5.word u40 rfl (by decide)
    have y696 := (hM4.trans_keep hM5).word w696 (by decide) (by decide)
    let g2 := gv s5.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [reg s5.data .rax, BitVec.ofNat 64 q, BitVec.ofNat 64 f, 0, cb.1]
    have hA2 : WideAt m0 recFrame [] at2 g2 := rfl
    have hz : ∀ b, CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 q) (BitVec.ofNat 64 q)) (BitVec.ofNat 64 0) = b → b = false := fun b h ↦ by
      rw [and_same, ProverAsm.Commit.X64.Keep.eq_nat (by omega) (by decide)] at h
      rw [← h]
      exact decide_eq_false (by omega)
    refine seg_walk H hS hp hM5.kept w2 hA2 (hE0 _) hpc5 (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
      (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial, trivial⟩ (.refl s5) ⟨fun s6 hl6 _ ↦ absurd (hz _ hl6.2.1.1) (by decide), fun s6 hl6 hr6 ↦ ?_, fun s6 hl6 hr6 ↦ ?_, trivial⟩
    · simp only [at2, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr rfl)
      · exact .inr (.inr ((hsv5 .r14 rfl).trans x14))
    · simp only [at2, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl | rfl
      · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat y40⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat y48⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat y16⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, y696⟩⟩
  · exfalso
    have h1 : reg s5.data .rax = BitVec.ofNat 64 0 → true = false := fun h ↦ (not_eq hl6.2.1.2.1).mp ((and_same _).trans h)
    exact absurd (h1 h0) (by decide)
  · -- Refused.
    obtain ⟨hM6, -, rg6, -⟩ := seg_leaf H hAr hS hM5.kept hA2 (hE0 _) hM5.sub hl6 (f' := recFrame) (o := 8) rfl (by omega) (lim := lim2) (by decide +kernel) (fin (by decide))
    exact refused_at H hS hp hM6.kept wV ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun p hp' ↦ by
      simp only [atV, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · exact .inl rfl
      · exact .inr ⟨8, rfl, rg6 .r14 rfl⟩) rfl hl6.2.2 hr6 fun st' h1 h2 ↦ .inr (hstop st' h1 h2)
  swap
  · exfalso
    have h1 : (_ : BitVec 64) = BitVec.ofNat 64 0 := (not_eq hl6.2.1.1).mpr rfl
    exact h0 ((and_same _).symm.trans h1)
  -- The rows.
  set v := reg s5.data .rax with hvd
  have hsub5 : ∀ b ∈ own, b ∈ (v, 24 * q) :: own := fun b hb ↦ List.mem_cons_of_mem _ hb
  obtain ⟨hM6, fw6, rg6, -⟩ := seg_leaf H hAr hS hM5.kept hA2 (hE0 _) hM5.sub hl6 (f' := recFrame) (o := 8) rfl (by omega) w_lims.2.2.2.1 (fin (by decide))
  have t : ∀ {o x : Nat}, clear (frOf lim2) o = true → o + 8 ≤ frN → FrWord m0 o x s4.data → FrWord m0 o x s6.data := fun hc ho hw ↦ hM6.word (hM5.word hw rfl ho) hc ho
  have e120 : BinOp.apply .shl .W64 (BitVec.ofNat 64 24) (BitVec.ofNat 64 f) = BitVec.ofNat 64 (24 * 2 ^ f) := shl_nat 24 hf64
  have t120 : FrWord m0 120 (24 * 2 ^ f) s6.data := by
    have := fw6 (o := 120) (v := .bin .shl .W64 (.lit 24) (.var 20)) (by decide +kernel)
    rwa [show (Sym.bin .shl .W64 (.lit 24) (.var 20)).eval (at2.envAt k g2 s5.data) = _ from e120, nat64 (by omega)] at this
  have t80 : FrWord m0 80 q s6.data := by have := fw6 (o := 80) (v := .var 19) (by decide +kernel); rwa [show ((Sym.var 19).eval (at2.envAt k g2 s5.data)).toNat = q from nat64 (by omega)] at this
  have t128 : FrWord m0 128 cb.1.toNat s6.data := fw6 (o := 128) (v := .var 22) (by decide +kernel)
  have t176 : FrWord m0 176 v.toNat s6.data := fw6 (o := 176) (v := .var 18) (by decide +kernel)
  have t192 : FrWord m0 192 (reg st.data .r13).toNat s6.data := by
    have := fw6 (o := 192) (v := .reg .r13) (by decide +kernel)
    rwa [show (Sym.reg .r13).eval (at2.envAt k g2 s5.data) = reg st.data .r13 from (hsv5 .r13 rfl).trans x13] at this
  have hM46 := hM4.trans_keep (hM5.trans_keep hM6)
  have back : ∀ {o x : Nat}, clear (frOf lim0 ++ [] ++ frOf lim1 ++ frOf limN ++ ([] ++ frOf lim2)) o = true → o + 8 ≤ frN → FrWord m0 o x st.data → FrWord m0 o x s6.data := fun hc ho hw ↦ hM46.word hw hc ho
  have C : RowsCx m0 ((v, 24 * q) :: own) own f q v rb cb s6.data.dmem :=
    { fold := hf64
      rows := hq0
      small := by
        have e : 24 * 2 ^ f * q = 24 * (q * 2 ^ f) := by rw [Nat.mul_assoc, Nat.mul_comm (2 ^ f) q]
        rw [e]
        omega
      vals := ⟨List.mem_cons_self, hno⟩
      rowsB := ⟨hsub5 _ hrb, hrb⟩
      chals := ⟨hsub5 _ hcb, hcbn⟩
      w16 := t (by decide) (by decide) u16
      w40 := t (by decide) (by decide) u40
      w48 := t (by decide) (by decide) u48
      w96 := t (by decide) (by decide) u96
      w120 := t120
      w128 := t128
      w176 := t176
      w224 := back (by decide) (by decide) w224 }
  have hMs : Way rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 s6.data.dmem own recFrame σ5 lines' ((v, 24 * q) :: own) limR s6.data := ((Way.start hM6.kept).less hsub5).norm (by decide)
  refine rows_all hE hI htb hp halloc hmc hfree hSr C (by omega) hsub5 (fun _ h ↦ .inr h) (fun s7 σ7 hM7 hpc7 hr7 r11 ↦ ?_) q 0 (by omega) hq0 hMs hl6.2.2 (hr5.trans hr6) ((rg6 .rbx rfl).trans e120) (rg6 .r13 rfl) ((rg6 .r14 rfl).trans ?_)
  swap
  · show BinOp.apply .add .W64 cb.1 (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 f) (BinOp.apply .mul .W64 (BitVec.ofNat 64 f) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
    rw [mulN, ProverAsm.Commit.X64.Keep.add_nat, mulN, addP, show (f + f * 2) * 8 = 24 * f by omega]
  -- The sum.
  have w6 : ∀ {o x : Nat}, clear limR o = true → o + 8 ≤ frN → FrWord m0 o x s6.data → FrWord m0 o x s7.data := fun hc ho hw ↦ hM7.frame.frWord hw hc ho
  have hne : (v, 24 * q) ≠ pb := fun h ↦ hno (h ▸ hpb)
  refine sum_all (vb := (v, 24 * q)) (pb := pb) (q := q) (dom := 2 ^ (s.mu + level.logInvRate)) hE hI htb hS hp List.mem_cons_self (hsub5 _ hpb) hne (Nat.le_refl _) hpbn (by omega) hq0 (Nat.two_pow_pos _)
    (Nat.pow_lt_pow_right (by decide) (by have := Z.mu; have := Z.rate; omega)) hM7 hpc7 hr7 r11 (w6 (by decide) (by decide) (back (by decide) (by decide) w2160)) (w6 (by decide) (by decide) (back (by decide) (by decide) w2168))
    (w6 (by decide) (by decide) (back (by decide) (by decide) h.sizes.domain)) (w6 (by decide) (by decide) t176) fun s8 hM8 hpc8 hr8 G w40 ↦ ?_
  have hM := (hM46.trans_keep hM8).norm (L' := wroteF) (by decide)
  have w8 : ∀ {o x : Nat}, clear (limR ++ limS) o = true → o + 8 ≤ frN → FrWord m0 o x s6.data → FrWord m0 o x s8.data := fun hc ho hw ↦ hM8.frame.frWord hw hc ho
  refine .done _ (.inl ⟨⟨hpc8, σ7, _, folded_of h Z (fun h0 ↦ ?_) hno hM G ?_ (by rw [w2160.2]; exact w40) (w8 (by decide) (by decide) t80) (w8 (by decide) (by decide) t176) (w8 (by decide) (by decide) t192)
    (w8 (by decide) (by decide) (t (by decide) (by decide) u168)) (by rw [w1864.2]; exact w8 (by decide) (by decide) (t (by decide) (by decide) u200)) (w8 (by decide) (by decide) (t (by decide) (by decide) u1504))
    (w8 (by decide) (by decide) (t (by decide) (by decide) u1536))⟩, hr8⟩)
  · have := Z.rate
    omega
  · exact hM.state

end

#guard_axioms rows_folded

end

end ProverAsm.Whir.Rec.Weights
