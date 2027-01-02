module

public import ProverAsm.Whir.Rec.Weights.FoldPair
public import ProverAsm.Whir.Rec.Weights.FoldCalls
import all ProverAsm.Whir.Rec.Weights.FoldWalks
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Whir.Open.Active.Math
import ProverAsm.Heavy

/-!
# The folded rows: one row, and all of them

- `chal_loop` (4474 to 4429): a fold of the row's copy for each challenge.
- `row_turn` (4449 to 4449 or 4557): a row is copied, folded in place, its value written and the copy freed.
- `rows_all` (4449 to 4557): all rows.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Statement.Whir.X64
open LeanVM.Parameters LeanVM.Semantics

set_option linter.unusedSectionVars false

@[expose] public section

/-- **What the loop over the rows reads**: `n` the number of the challenges, `q` of the rows, `v` the values' buffer, `rb` the rows' block, `cb` the challenges'. -/
structure RowsCx (m0 : MachineData) (own own1 : List (BitVec 64 × Nat)) (n q : Nat) (v : BitVec 64) (rb cb : BitVec 64 × Nat) (d : DataMem) : Prop where
  fold : n < 64
  rows : 0 < q
  small : 24 * 2 ^ n * q ≤ rb.2 ∧ 24 * 2 ^ n * q < 2 ^ 64
  vals : (v, 24 * q) ∈ own ∧ (v, 24 * q) ∉ own1
  rowsB : rb ∈ own ∧ rb ∈ own1
  chals : cb ∈ own ∧ 24 * n ≤ cb.2
  w16 : WordAt d (fr m0 16) 8 n
  w40 : WordAt d (fr m0 40) 8 q
  w48 : WordAt d (fr m0 48) 8 n
  w96 : WordAt d (fr m0 96) 8 (2 ^ n)
  w120 : WordAt d (fr m0 120) 8 (24 * 2 ^ n)
  w128 : WordAt d (fr m0 128) 8 cb.1.toNat
  w176 : WordAt d (fr m0 176) 8 v.toNat
  w224 : WordAt d (fr m0 224) 8 rb.1.toNat

/-- The ranges of the frame that the loop writes. -/
def limR : List (Nat × Nat) := [(3136, 3160)]

end

public section

theorem and_same (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by simp [BinOp.apply, ext_W64, low_W64]

theorem site_row : (4452, some rustAllocLabel) ∈ callsIn recCode 0 recCode.length := by decide +kernel

/-- Half of the scalars left, as the walk has it. -/
theorem half_eval {w : Nat} (hw : 48 * w < 2 ^ 64) : BinOp.apply .shr .W64 (BitVec.ofNat 64 (2 * w)) (BitVec.ofNat 64 1) = BitVec.ofNat 64 w := by
  have h1 : shiftCount .W64 (BitVec.ofNat 64 1) = 1 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, h1]
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 64 (2 * w) >>> 1).toNat = _
  rw [BitVec.toNat_ushiftRight, nat64 (by omega), nat64 (by omega), Nat.shiftRight_eq_div_pow]
  omega

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {d1 : DataMem} {own own1 : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {s0 : MachineState} {L : List (Nat × Nat)}

/-- **A refused allocation**: a block that calls `handle_error` with the alignment `d`. -/
theorem refused_at {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hS : recFrame + 8 ≤ S)
    (hp : Placed recCode k) {st : MachineState} (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own st.data) {jt' : List (Nat × Nat)} {cuts' : List Nat} {A : Cut2} {S0 : SState} {i1 d : Nat}
    (hw : run recCode jt' cuts' A.i A.S = some [⟨[], S0, .call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" i1⟩])
    (hrs : (A.rs = [(17, recFrame + 16)] ∧ A.words = [] ∧ A.labels = [] ∧ A.aliases = [] ∧ A.vregs = [] ∧ A.bounds = [])) (hret : A.ret = i1)
    (hregs : ∀ p ∈ A.regs, p = (.rsp, .ptr 0 8) ∨ ∃ n, p.2 = .lit n ∧ reg st.data p.1 = BitVec.ofNat 64 n) (hdi : S0.reg .rdi = some (.lit d)) (hpc : st.pc = Host.addrOf (k + A.i)) (hr : Reaches s0 st)
    (href : Host.refuses) {R : MachineState → Prop} (stop : ∀ st', Reaches s0 st' → RefusedExit st' → R st') (hd : BitVec.ofNat 64 d ≠ 0 := by decide) : Eventually (step1 Host.exe) R st := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hrs
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) []
  have hA : WideAt m0 recFrame [] A g := by
    show A.rs.map _ = _
    rw [h1]
    rfl
  have hE : Extra S m0 st.data [] := ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩
  refine seg_walk H hS hp hk hw hA hE hpc (fun p hp' ↦ (hregs p hp').imp_right fun ⟨n, a, b⟩ ↦ .inr (by rw [a]; exact b)) (fun w hw ↦ absurd (h2 ▸ hw) List.not_mem_nil) (fun p hp' ↦ absurd (h3 ▸ hp') List.not_mem_nil)
    (fun p hp' ↦ absurd (h4 ▸ hp') List.not_mem_nil) (fun p hp' ↦ absurd (h5 ▸ hp') List.not_mem_nil) (fun p hp' ↦ absurd (h6 ▸ hp') List.not_mem_nil)
    ⟨by show (Host.addrOf (k + A.ret)).toBitVec = _; rw [hret], trivial⟩ hr ⟨fun st3 hl3 hr3 ↦ .done _ (stop st3 hr3 (.inl ⟨hl3.2.2.1, ?_, href⟩)), trivial⟩
  rw [show reg st3.data .rdi = _ from hl3.1.regs .rdi _ hdi]
  exact hd

/-- **The folds of a row's copy `c`**, from the challenge `j` on. -/
theorem chal_loop (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k)
    {c cb : BitVec 64 × Nat} (hc : c ∈ own) (hn : c ∉ own1) {n : Nat} (hn64 : n < 64) (hcn : c.2 = 24 * 2 ^ n) (hc64 : c.2 < 2 ^ 64) (hcb : cb ∈ own) (hcbn : 24 * n ≤ cb.2) {x13 : BitVec 64} {R : MachineState → Prop}
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 d1 own1 recFrame σ' lines' own L st'.data → st'.pc = Host.addrOf (k + 4429) → reg st'.data .r12 = c.1 →
      reg st'.data .r13 = x13 → reg st'.data .r14 = off cb.1 (24 * n) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ (u j : Nat), j + u = n → 0 < u → ∀ {st : MachineState}, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 d1 own1 recFrame σ' lines' own L st.data → st.pc = Host.addrOf (k + 4474) → Reaches s0 st →
      reg st.data .rdx = off cb.1 (24 * j) → reg st.data .rsi = BitVec.ofNat 64 (2 ^ u) → reg st.data .r12 = c.1 → reg st.data .r13 = x13 → reg st.data .r14 = off cb.1 (24 * n) → Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  intro u
  induction u with
  | zero => intro j _ h; exact absurd h (Nat.lt_irrefl 0)
  | succ u ih =>
    intro j hju _ st hM hpc hr rdx rsi r12 r13 r14
    have hk := hM.kept
    set w := 2 ^ u with hwd
    have hw0 : 0 < w := Nat.two_pow_pos u
    have hwn : 2 * w ≤ 2 ^ n := by
      rw [hwd, Nat.mul_comm, ← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hw64 : 48 * w < 2 ^ 64 := by omega
    have hsw : 2 ^ (u + 1) = 2 * w := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hsw] at rsi
    let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [off cb.1 (24 * j), BitVec.ofNat 64 (2 * w)]
    have hA : WideAt m0 recFrame [(off cb.1 (24 * j), 24)] at6 g := rfl
    have hEx := extra_one H hk hcb (o := 24 * j) (n := 24) (by decide) (by omega)
    have hz : ∀ b, CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 (2 * w)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = b → b = false := fun b h ↦ by
      rw [half_eval hw64, ProverAsm.Commit.X64.Keep.eq_nat (by omega) (by decide)] at h
      rw [← h]
      exact decide_eq_false (by omega)
    refine seg_walk H hS hp hk w6 hA hEx hpc (fun p hp' ↦ ?_) (fun w' hw' ↦ absurd hw' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
      (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial, trivial⟩ hr ⟨fun st' hl _ ↦ ?_, fun st' hl _ ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
    · simp only [at6, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl
      · exact .inl rfl
      · refine .inr (.inr (rdx.trans ?_))
        show _ = (at6.envAt k g st.data).base 1 + BitVec.ofInt 64 0
        rw [wide_base' (i := 0) hA rfl, ofInt0]
      · exact .inr (.inr rsi)
    · exact absurd (hz _ hl.2.1.2.1) (by decide)
    · exact absurd (hz _ hl.2.1.2.1) (by decide)
    · obtain ⟨hM', -, rg, -⟩ := seg_leaf H hAr hS hk hA hEx hM.sub hl (f' := recFrame) (o := 8) rfl (by omega) (lim := []) w_lims.2.2.2.2.2.2.2 fun p hp' ↦ absurd hp' List.not_mem_nil
      have hM2 := hM.trans_keep hM'
      rw [show frOf [] = [] from rfl, List.append_nil] at hM2
      have b1 : (at6.envAt k g st.data).base 1 = off cb.1 (24 * j) := wide_base' (i := 0) hA rfl
      refine pair_loop (x25 := off cb.1 (24 * (j + 1))) (x26 := off cb.1 (24 * n)) (x13 := x13) hE hI htb hS hp hc hn (w := w) (by omega) hw64 (fun st2 k1 k2 k3 k4 k5 k6 k7 k8 ↦ ?_) w 0 (by omega) hw0 hM2 hl.2.2 hr'
        ((rg .r12 rfl).trans r12) (rg .r9 rfl) ((rg .r8 rfl).trans ?_) ((rg .rdx rfl).trans ?_) ((rg .rax rfl).trans ?_) ((rg .r14 rfl).trans r14) ((rg .rcx rfl).trans (half_eval hw64)) ((rg .r13 rfl).trans r13)
      · have hx : off cb.1 (24 * (j + 1)) = off cb.1 (24 * n) ↔ u = 0 := by
          constructor
          · intro h
            have h : cb.1 + BitVec.ofNat 64 (24 * (j + 1)) = cb.1 + BitVec.ofNat 64 (24 * n) := h
            have := ofNat_inj64 (a := 24 * (j + 1)) (b := 24 * n) (by omega) (by omega) ((BitVec.add_right_inj _).mp h)
            omega
          · intro h
            rw [show j + 1 = n by omega]
        by_cases h0 : u = 0
        · rw [ite_eq_left (hx.mpr h0)] at k2
          exact cont st2 k1 k2 k5 k6 k7 k8
        · rw [ite_eq_right fun h ↦ h0 (hx.mp h)] at k2
          exact ih (j + 1) (by omega) (by omega) k1 k2 k8 k3 k4 k5 k6 k7
      · show BinOp.apply .add .W64 (BinOp.apply .and .W64 (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 (2 * w)) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 18446744073709551608))
          (BinOp.apply .mul .W64 (BinOp.apply .and .W64 (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 (2 * w)) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 18446744073709551608))
            (BitVec.ofNat 64 2)) = _
        rw [mulN, ProverAsm.Commit.X64.Keep.add_nat, ProverAsm.Whir.Open.and8 (by omega), mulN, ProverAsm.Commit.X64.Keep.add_nat]
        congr 1
        omega
      · show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 (2 * w)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 8))
          (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 (2 * w)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = _
        rw [half_eval hw64, mulN, mulN, ProverAsm.Commit.X64.Keep.add_nat]
        congr 1
        omega
      · show (at6.envAt k g st.data).base 1 + BitVec.ofInt 64 ((24 : Nat) : Int) = _
        rw [b1, BitVec.ofInt_natCast]
        unfold off
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * j + 24 = 24 * (j + 1) by omega]

/-- **One row** `r`: from 4449 to 4449 for the next row, or to 4557 after the last. -/
theorem row_turn (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hp : Placed recCode k) (halloc : RustAllocSpec rt Sr) (hmc : MemcpySpec rt Sr)
    (hfree : FreeSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) {n q : Nat} {v : BitVec 64} {rb cb : BitVec 64 × Nat} (C : RowsCx m0 own own1 n q v rb cb d1) (hv64 : 24 * q < 2 ^ 64) {r : Nat} (hrq : r < q) {st : MachineState}
    (hM : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 d1 own1 recFrame σ' lines' own limR st.data) (hsub : ∀ b ∈ own1, b ∈ own) (hpc : st.pc = Host.addrOf (k + 4449)) (hr : Reaches s0 st)
    (rbx : reg st.data .rbx = BitVec.ofNat 64 (24 * 2 ^ n)) (r13 : reg st.data .r13 = BitVec.ofNat 64 r) (r14 : reg st.data .r14 = off cb.1 (24 * n)) {R : MachineState → Prop} (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'', Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 d1 own1 recFrame σ'' lines' own limR st'.data → st'.pc = Host.addrOf (k + if r + 1 = q then 4557 else 4449) → Reaches s0 st' →
      (r + 1 = q → reg st'.data .r11 = BitVec.ofNat 64 q) → reg st'.data .rbx = BitVec.ofNat 64 (24 * 2 ^ n) → reg st'.data .r13 = BitVec.ofNat 64 (r + 1) → reg st'.data .r14 = off cb.1 (24 * n) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hS : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hk := hM.kept
  set N := 2 ^ n with hN
  have hN0 : 0 < N := Nat.two_pow_pos n
  have hrow : 24 * N * r + 24 * N ≤ 24 * N * q := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hrq
  have hsm : 24 * N * q ≤ rb.2 ∧ 24 * N * q < 2 ^ 64 := C.small
  have hN64 : 24 * N < 2 ^ 64 := by omega
  have fw : ∀ {m : MachineData} {o x : Nat}, FrSame m0 recFrame frN limR d1 m.dmem → clear limR o = true → o + 8 ≤ frN → WordAt d1 (fr m0 o) 8 x → FrWord m0 o x m := fun hf hc ho hw ↦ hf.word hc ho hw
  -- The copy's block.
  let g3 := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 (24 * N)]
  have hA3 : WideAt m0 recFrame [] at3 g3 := rfl
  have hE3 : Extra S m0 st.data [] := ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩
  refine seg_walk H hS hp hk w3 hA3 hE3 hpc (fun p hp' ↦ ?_) (fun w' hw' ↦ absurd hw' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨rfl, trivial⟩ hr ⟨fun st1 hl1 hr1 ↦ ?_, trivial⟩
  · simp only [at3, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr rbx)
  have limC_in : ∀ {es : List (BitVec 64 × Nat)} {o : List (BitVec 64 × Nat)}, ∀ p ∈ limC, (p.1 = 0 ∧ p.2.2 + 40 ≤ recFrame) ∨ ∃ i r, p.1 = i + 1 ∧ es[i]? = some r ∧ p.2.2 ≤ r.2 ∧ ∃ c ∈ o, c ∉ own1 ∧ ∀ q, InRange r.1 r.2 q → InRange c.1 c.2 q := fun p hp' ↦ by
    obtain rfl := List.mem_singleton.mp hp'
    exact .inl ⟨rfl, by decide⟩
  obtain ⟨hM1, -, rg1, -⟩ := seg_leaf H hAr hS hk hA3 hE3 hM.sub hl1 (f' := recFrame + 8) (o := 0) rfl (by omega) w_lims.2.2.2.2.1 limC_in
  have hM1 := (hM.trans_keep hM1).norm (L' := limR) (by decide)
  refine alloc_mid halloc H hAr hSr site_row hM1 hl1.2.2.1 hl1.2.2.2 hr1 (n := 24 * N) (by omega) ?_ (rg1 .rsi rfl) (fun st2 σ2 hM2 hpc2 h0 hR hsv2 hr2 hstop ↦ ?_) fun st2 σ2 hM2 hpc2 h0 hal8 hno hsv2 hr2 ↦ ?_
  · rw [rg1 .rdi rfl]
    exact nat64 hN64
  · -- Refused.
    have hk2 := hM2.kept
    obtain ⟨hE4, hgw⟩ := got_region H hk2 (l := "memcpy") (by decide)
    have hself : ∀ {o : Nat}, o + 8 ≤ recFrame → FrWord m0 o (BitVec.ofNat 64 (wordOf st2.data.dmem (fr m0 o) 8)).toNat st2.data := fun {o} ho ↦ word_self fun j hj ↦ by
      have hsl := slot_cases H hAr (F := recFrame) (by omega) (o := o + j) (by omega)
      have := hk2.stk_map H (hsl.2.2 (by omega))
      rwa [slot, BitVec.ofNat_add, ← BitVec.add_assoc] at this
    let g4 := gv st2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [gotAddr "memcpy", reg st2.data .rax, reg st2.data .rbx, reg st2.data .r13, BitVec.ofNat 64 (wordOf st2.data.dmem (fr m0 48) 8),
      BitVec.ofNat 64 (wordOf st2.data.dmem (fr m0 224) 8)]
    have hA4 : WideAt m0 recFrame [(gotAddr "memcpy", 8)] at4 g4 := rfl
    refine seg_walk (s0 := st2) H hS hp hk2 w4 hA4 hE4 hpc2 (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil)
      (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, rfl, trivial⟩ (.refl _) ⟨fun st3 hl3 hr3 ↦ ?_, fun st3 hl3 _ ↦ ?_, trivial⟩
    · simp only [at4, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl
      · exact .inl rfl
      all_goals exact .inr (.inr rfl)
    · simp only [at4, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl
      · exact ⟨rfl, .inl ⟨rfl, by decide, hself (o := 48) (by decide)⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, hself (o := 224) (by decide)⟩⟩
      · exact ⟨rfl, .inr ⟨0, _, rfl, rfl, hgw⟩⟩
    · obtain rfl := List.mem_singleton.mp hp'
      exact ⟨0, _, rfl, rfl, rfl⟩
    · obtain ⟨hM3, -, -, -⟩ := seg_leaf (own1 := own) H hAr hS hk2 hA4 hE4 (fun _ h ↦ h) hl3 (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide) fun p hp' ↦ absurd hp' List.not_mem_nil
      exact refused_at H hS hp hM3.kept wC ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun p hp' ↦ .inl (List.mem_singleton.mp hp')) rfl hl3.2.2 hr3 (by assumption) fun st' h1 h2 ↦ stop _ (hstop st' h1 h2)
    · exact absurd h0 fun h ↦ absurd ((is_eq hl3.2.1.1).mp ((and_same _).trans h)) (by decide)
  -- The copy.
  have hk2 := hM2.kept
  set p := reg st2.data .rax with hpd
  have hpo : (p, 24 * N) ∉ own1 := fun h ↦ hno (hsub _ h)
  obtain ⟨hE4, hgw⟩ := got_region H hk2 (l := "memcpy") (by decide)
  let g4 := gv st2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [gotAddr "memcpy", p, BitVec.ofNat 64 (24 * N), BitVec.ofNat 64 r, BitVec.ofNat 64 n, rb.1]
  have hA4 : WideAt m0 recFrame [(gotAddr "memcpy", 8)] at4 g4 := rfl
  have cs2 : ∀ {r : Reg64} {v : Sym}, calleeSaved r = true → w3.S0.reg r = some v → reg st2.data r = v.eval (at3.envAt k g3 st.data) := fun h h' ↦ (hsv2 _ h).trans (rg1 _ h')
  refine seg_walk H hS hp hk2 w4 hA4 hE4 hpc2 (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, rfl, trivial⟩ hr2 ⟨fun st3 hl3 _ ↦ ?_, fun st3 hl3 hr3 ↦ ?_, trivial⟩
  · simp only [at4, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr rfl)
    · exact .inr (.inr (cs2 (r := .rbx) rfl rfl))
    · exact .inr (.inr ((cs2 (r := .r13) rfl rfl).trans r13))
  · simp only [at4, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl
    · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (fw (o := 48) hM2.frame (by decide) (by decide) C.w48)⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, fw (o := 224) hM2.frame (by decide) (by decide) C.w224⟩⟩
    · exact ⟨rfl, .inr ⟨0, _, rfl, rfl, hgw⟩⟩
  · obtain rfl := List.mem_singleton.mp hp'
    exact ⟨0, _, rfl, rfl, rfl⟩
  · exact absurd ((and_same _).symm.trans ((is_eq hl3.2.1.1).mpr rfl)) h0
  obtain ⟨hM3, -, rg3, -⟩ := seg_leaf H hAr hS hk2 hA4 hE4 hM2.sub hl3 (f' := recFrame + 8) (o := 0) rfl (by omega) w_lims.2.2.2.2.2.1 limC_in
  have hM3 := (hM2.trans_keep hM3).norm (L' := limR) (by decide)
  refine copy_mid (b := rb) (c := (p, 24 * N)) (o := 24 * N * r) hmc H hAr hSr hM3 List.mem_cons_self hpo (List.mem_cons_of_mem _ C.rowsB.1) (fun h ↦ hno (h ▸ C.rowsB.1)) (by show 24 * N * r + 24 * N ≤ rb.2; omega) hl3.2.2.1 hr3
    (rg3 .rdi rfl) ((rg3 .rsi rfl).trans ?_) (by rw [rg3 .rdx rfl]; exact nat64 hN64) fun st4 hM4 hpc4 hsv4 hr4 ↦ ?_
  · have e : BinOp.apply .shl .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 n) = BitVec.ofNat 64 (r * N) := shl_nat r C.fold
    show BinOp.apply .add .W64 rb.1 (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 n))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 n)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
    rw [e, mulN, ProverAsm.Commit.X64.Keep.add_nat, mulN, addP]
    congr 1
    rw [Nat.mul_assoc 24 N r, Nat.mul_comm N r]
    omega
  rw [hl3.2.2.2] at hpc4
  have cs4 : ∀ {r : Reg64} {v : Sym}, calleeSaved r = true → w4.S1.reg r = some v → reg st4.data r = v.eval (at4.envAt k g4 st2.data) := fun h h' ↦ (hsv4 _ h).trans (rg3 _ h')
  have r12' : reg st4.data .r12 = p := cs4 (r := .r12) rfl rfl
  have r13' : reg st4.data .r13 = BitVec.ofNat 64 r := cs4 (r := .r13) rfl rfl
  have r14' : reg st4.data .r14 = off cb.1 (24 * n) := (cs4 (r := .r14) rfl rfl).trans ((cs2 (r := .r14) rfl rfl).trans r14)
  have hn64 := C.fold
  -- The copy is folded: its first scalar goes to the frame, the copy is freed, the value is written.
  have tail : ∀ st', Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 d1 own1 recFrame σ2 lines' ((p, 24 * N) :: own) limR st'.data → st'.pc = Host.addrOf (k + 4429) → reg st'.data .r12 = p →
      reg st'.data .r13 = BitVec.ofNat 64 r → reg st'.data .r14 = off cb.1 (24 * n) → Reaches s0 st' → Eventually (step1 Host.exe) R st' := by
    intro s5 hM5 hpc5 r12 r13 r14 hr5
    have hk5 := hM5.kept
    obtain ⟨hE8, hgf⟩ := got_region H hk5 (l := "free") (by decide)
    have hpm : (p, 24 * N) ∈ (p, 24 * N) :: own := List.mem_cons_self
    have hE2 := extra_one H hk5 hpm (o := 0) (n := 24) (by decide) (by show 0 + 24 ≤ 24 * N; omega)
    have hgp : Apart (gotAddr "free") 8 (off p 0) 24 := Fragment.apart_of_disjoint (by decide) (by decide) (hE8.map _ List.mem_cons_self).2.1 (hE2.map _ List.mem_cons_self).2.1 fun q h1 h2 ↦ by
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists h1
      exact (hk5.mine H (Nat.le_trans (by decide) hS) (.inr (.inr ⟨_, hpm, (part H hk5 hpm (o := 0) (n := 24) (by show 0 + 24 ≤ 24 * N; omega)).2.2.1 _ h2⟩))).2.2.1 "free" (by decide) i hi rfl
    have hE8 := hE8.cons hE2 fun r' hr' ↦ by
      obtain rfl := List.mem_singleton.mp hr'
      exact hgp
    let g8 := gv s5.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [gotAddr "free", off p 0, BitVec.ofNat 64 r]
    have hA8 : WideAt m0 recFrame [(gotAddr "free", 8), (off p 0, 24)] at8 g8 := rfl
    refine seg_walk H hS hp hk5 w8 hA8 hE8 hpc5 (fun p' hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil)
      (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ ?_) ⟨rfl, trivial⟩ hr5 ⟨fun s6 hl6 hr6 ↦ ?_, trivial⟩
    · simp only [at8, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl
      · exact .inl rfl
      · refine .inr (.inr (r12.trans ?_))
        show _ = (at8.envAt k g8 s5.data).base 2 + BitVec.ofInt 64 0
        rw [wide_base' (i := 1) hA8 rfl, ofInt0]
        exact (off0 _).symm
      · exact .inr (.inr r13)
    · obtain rfl := List.mem_singleton.mp hw'
      exact ⟨rfl, .inr ⟨0, _, rfl, rfl, hgf⟩⟩
    · obtain rfl := List.mem_singleton.mp hp'
      exact ⟨0, _, rfl, rfl, rfl⟩
    · obtain rfl := List.mem_singleton.mp hp'
      exact wide_aligned H hA8 (by decide) (by omega) (o := 3136) (by decide) (by decide)
    obtain ⟨hM6, -, rg6, -⟩ := seg_leaf H hAr hS hk5 hA8 hE8 hM5.sub hl6 (f' := recFrame + 8) (o := 0) rfl (by omega) w8_lims.1 fun p hp' ↦ .inl (by
      simp only [lim8, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl <;> exact ⟨rfl, by decide⟩)
    have hM6 := (hM5.trans_keep hM6).norm (L' := limR) (by decide)
    refine free_mid (b := (p, 24 * N)) hfree H hAr hSr hM6 hsub ?_ hl6.2.2.1 hr6 fun s7 σ7 hM7 hpc7 hsv7 hr7 ↦ ?_
    · rw [rg6 .rdi rfl]
      show (at8.envAt k g8 s5.data).base 2 + BitVec.ofInt 64 0 = _
      rw [wide_base' (i := 1) hA8 rfl, ofInt0]
      exact off0 _
    rw [hl6.2.2.2] at hpc7
    have hk7 := hM7.kept
    have hE9 := extra_one H hk7 C.vals.1 (o := 24 * r) (n := 24) (by decide) (by show 24 * r + 24 ≤ 24 * q; omega)
    let g9 := gv s7.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [off v (24 * r), BitVec.ofNat 64 r, BitVec.ofNat 64 (r + 1), v, BitVec.ofNat 64 q, BitVec.ofNat 64 (24 * N)]
    have hA9 : WideAt m0 recFrame [(off v (24 * r), 24)] at9 g9 := rfl
    refine seg_walk H hS hp hk7 w9 hA9 hE9 hpc7 (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ ?_)
      (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ ?_) ⟨trivial, trivial, trivial⟩ hr7 ⟨fun s8 hl8 hr8 ↦ ?_, fun s8 hl8 hr8 ↦ ?_, trivial⟩
    · simp only [at9, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr ((hsv7 .r13 rfl).trans (rg6 .r13 rfl)))
      · refine .inr (.inr ((hsv7 .rbx rfl).trans ((rg6 .rbx rfl).trans ?_)))
        exact ProverAsm.Commit.X64.Keep.add_nat r 1
    · simp only [at9, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl
      · exact ⟨rfl, .inl ⟨rfl, by decide, fw (o := 176) hM7.frame (by decide) (by decide) C.w176⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (fw (o := 40) hM7.frame (by decide) (by decide) C.w40)⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (fw (o := 120) hM7.frame (by decide) (by decide) C.w120)⟩⟩
    · obtain rfl := List.mem_singleton.mp hp'
      refine ⟨0, _, rfl, rfl, ?_⟩
      show BinOp.apply .add .W64 v (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 r) (BinOp.apply .mul .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
      rw [mulN, ProverAsm.Commit.X64.Keep.add_nat, mulN, addP, ofInt0]
      congr 1
      omega
    · obtain rfl := List.mem_singleton.mp hp'
      exact wide_aligned H hA9 (by decide) (by omega) (o := 3136) (by decide) (by decide)
    all_goals
      obtain ⟨hM8, -, rg8, -⟩ := seg_leaf H hAr hS hk7 hA9 hE9 hsub hl8 (f' := recFrame) (o := 8) rfl (by omega) w8_lims.2.1 fun p hp' ↦ by
        obtain rfl := List.mem_singleton.mp hp'
        exact .inr ⟨0, _, rfl, rfl, Nat.le_refl _, _, C.vals.1, C.vals.2, (part H hk7 C.vals.1 (by show 24 * r + 24 ≤ 24 * q; omega)).2.2.1⟩
      have hM8 := (hM7.trans_keep hM8).norm (L' := limR) (by decide)
      have h14 : reg s8.data .r14 = off cb.1 (24 * n) := (rg8 .r14 rfl).trans ((hsv7 .r14 rfl).trans ((rg6 .r14 rfl).trans r14))
    · have h1 : r + 1 = q := ofNat_inj64 (by omega) (by omega) ((is_eq hl8.2.1.1).mpr rfl)
      exact cont s8 σ7 hM8 (by rw [ite_eq_left h1]; exact hl8.2.2) hr8 (fun _ ↦ rg8 .r11 rfl) (rg8 .rbx rfl) (rg8 .r13 rfl) h14
    · have h1 : ¬ r + 1 = q := fun h ↦ by
        have h2 : BitVec.ofNat 64 (r + 1) = BitVec.ofNat 64 q → false = true := (is_eq hl8.2.1.1).mp
        exact absurd (h2 (by rw [h])) (by decide)
      exact cont s8 σ7 hM8 (by rw [ite_eq_right h1]; exact hl8.2.2) hr8 (fun h ↦ absurd h h1) (rg8 .rbx rfl) (rg8 .r13 rfl) h14
  -- The challenges.
  let g5 := gv st4.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [cb.1, BitVec.ofNat 64 N, BitVec.ofNat 64 n]
  have hA5 : WideAt m0 recFrame [] at5 g5 := rfl
  have hE5 : Extra S m0 st4.data [] := ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩
  refine seg_walk H hS hp hM4.kept w5 hA5 hE5 hpc4 (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial⟩ hr4 ⟨fun st5 hl5 hr5 ↦ ?_, fun st5 hl5 hr5 ↦ ?_, trivial⟩
  · simp only [at5, List.mem_cons, List.not_mem_nil, or_false] at hp'
    subst hp'
    exact .inl rfl
  · simp only [at5, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl
    · exact ⟨rfl, .inl ⟨rfl, by decide, fw (o := 128) hM4.frame (by decide) (by decide) C.w128⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (fw (o := 96) hM4.frame (by decide) (by decide) C.w96)⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (fw (o := 16) hM4.frame (by decide) (by decide) C.w16)⟩⟩
  all_goals
    obtain ⟨hM5, -, rg5, -⟩ := seg_leaf H hAr hS hM4.kept hA5 hE5 hM4.sub hl5 (f' := recFrame) (o := 8) rfl (by omega) (lim := []) w_lims.2.2.2.2.2.2.1 fun p hp' ↦ absurd hp' List.not_mem_nil
    have hM5 := hM4.trans_keep hM5
    rw [show frOf [] = [] from rfl, List.append_nil] at hM5
  · refine chal_loop (c := (p, 24 * N)) (cb := cb) hE hI htb hS hp List.mem_cons_self hpo hn64 rfl hN64 (List.mem_cons_of_mem _ C.chals.1) C.chals.2 tail n 0 (by omega) (Nat.pos_of_ne_zero fun h0 ↦ ?_) hM5 hl5.2.2 hr5 ((rg5 .rdx rfl).trans (off0 _).symm)
      (rg5 .rsi rfl) ((rg5 .r12 rfl).trans r12') ((rg5 .r13 rfl).trans r13') ((rg5 .r14 rfl).trans r14')
    have h1 : BitVec.ofNat 64 n = BitVec.ofNat 64 0 → (true : Bool) = false := (not_eq hl5.2.1.1).mp
    exact absurd (h1 (by rw [h0])) (by decide)
  · exact tail st5 hM5 hl5.2.2 ((rg5 .r12 rfl).trans r12') ((rg5 .r13 rfl).trans r13') ((rg5 .r14 rfl).trans r14') hr5

/-- **All rows**, from the row `r` on: from 4449 to 4557. -/
theorem rows_all (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hp : Placed recCode k) (halloc : RustAllocSpec rt Sr) (hmc : MemcpySpec rt Sr)
    (hfree : FreeSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) {n q : Nat} {v : BitVec 64} {rb cb : BitVec 64 × Nat} (C : RowsCx m0 own own1 n q v rb cb d1) (hv64 : 24 * q < 2 ^ 64) (hsub : ∀ b ∈ own1, b ∈ own)
    {R : MachineState → Prop} (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'', Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 d1 own1 recFrame σ'' lines' own limR st'.data → st'.pc = Host.addrOf (k + 4557) → Reaches s0 st' →
      reg st'.data .r11 = BitVec.ofNat 64 q → Eventually (step1 Host.exe) R st') :
    ∀ (u r : Nat), r + u = q → 0 < u → ∀ {σ' : RtState} {st : MachineState}, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 d1 own1 recFrame σ' lines' own limR st.data →
      st.pc = Host.addrOf (k + 4449) → Reaches s0 st → reg st.data .rbx = BitVec.ofNat 64 (24 * 2 ^ n) → reg st.data .r13 = BitVec.ofNat 64 r → reg st.data .r14 = off cb.1 (24 * n) → Eventually (step1 Host.exe) R st := by
  intro u
  induction u with
  | zero => intro r _ h; exact absurd h (Nat.lt_irrefl 0)
  | succ u ih =>
    intro r hru _ σ' st hM hpc hr rbx r13 r14
    refine row_turn hE hI htb hp halloc hmc hfree hSr C hv64 (by omega) hM hsub hpc hr rbx r13 r14 stop fun st' σ'' h1 h2 h3 h4 h5 h6 h7 ↦ ?_
    by_cases h : r + 1 = q
    · rw [ite_eq_left h] at h2
      exact cont st' σ'' h1 h2 h3 (h4 h)
    · rw [ite_eq_right h] at h2
      exact ih (r + 1) (by omega) (by omega) h1 h2 h3 h5 h6 h7

end

#guard_axioms rows_all

end

end ProverAsm.Whir.Rec.Weights
