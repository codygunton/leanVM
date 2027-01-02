module

public import ProverAsm.Whir.Open.RingTerms.Last
public import ProverAsm.Whir.Open.Table.Walks
import all ProverAsm.Whir.Open.Table.Walks
import ProverAsm.Whir.Open.Claims.NewPattern
import ProverAsm.Whir.Open.Blocks.Spec
import ProverAsm.Heavy

/-!
# The block of the basis's table (x86-64)

`table_room`: from directive 3438 (`AtRingTerms`) to 3507, the table has a block whose elements but the last are 0 (`AtZeros`), or the run ends at a refused allocation. `go_fill`: a call of `memset` with zeros.
-/

namespace ProverAsm.Whir.Open.Table

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen ProverAsm.Whir.Open.RingTerms
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open ProverAsm.Whir.Open.Claims (go_reg go_word go_malloc zero64 eqN ultN)
open ProverAsm.Bus.X64 (wordAt_of_usizeAt usizeAt_of_wordAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] openClaims openPowers equalBlocks openBasis

@[expose] public section

/-- The terms of a row: one for each claim and 192 for the ring. The elements of the table: 64 rows. -/
def rowLen (a : OpenArgs) : Nat := a.rest.length + 192
def cellCount (a : OpenArgs) : Nat := 64 * rowLen a

/-- The words while the table is made. -/
def zeroWords (a : OpenArgs) (tp : BitVec 64) : List (Nat × Nat) := [(56, 1), (48, cellCount a), (160, cellCount a), (80, tp.toNat), (96, rowLen a), (192, 6)]

/-- **Directive 3507**: the table's block is at `tp`, all but its last 24 bytes are 0. -/
structure AtZeros [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (tp : BitVec 64) (m : MachineData) : Prop where
  built : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [(tp, 24 * cellCount a)] (openBasis a).terms (openLanes a).toList (zeroWords a tp) m
  zeros : ∀ i < 24 * cellCount a - 24, m.dmem.get? (tp + BitVec.ofNat 64 i) = some 0
  align : tp.toNat % 8 = 0
  rbx : reg m .rbx = tp
  r12 : reg m .r12 = BitVec.ofNat 64 (24 * cellCount a)
  r14 : reg m .r14 = BitVec.ofNat 64 a.rest.length
  r15 : reg m .r15 = a.stackVec
  rbp : reg m .rbp = BitVec.ofNat 64 a.μ

end

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m : MachineData} {k : Nat}
  {lines : Nat → BitVec 64 × Nat} {own x : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st c : MachineState} {calls : List LibSite} {tp : BitVec 64}
  {Te : Model.Whir.StackOpen.Terms} {F : List E} {more more' L : List (Nat × Nat)} {R : MachineState → Prop}

local notation "Built'" => Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw

/-- **`memset`** of `n` bytes of the body's block `b` with zeros. -/
theorem go_fill (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hset : MemsetSpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (B : Built' σ' own x Te F more m)
    (hc : CallKept rt S σ T pool wp tb cell sc (openFrame + 8) (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own c.data ∧ Same m0 a.ps L own m.dmem c.data.dmem) (hL : keepsAll L = true) (hk : keepsWords L more' = true)
    (hs : ∀ w ∈ more', w ∈ more) {b : BitVec 64 × Nat} {n : Nat} (hb : b ∈ x) (h0 : 0 < n) (hn : n ≤ b.2) (hpc : c.pc = Kraken.label! "memset") (hdi : reg c.data .rdi = b.1) (hsi : reg c.data .rsi = 0)
    (hdx : (reg c.data .rdx).toNat = n) (hr : Reaches s0 c)
    (cont : ∀ r, r.pc = retOf c.data → (∀ g, calleeSaved g = true → reg r.data g = reg c.data g) → (∀ i < n, r.data.dmem.get? (b.1 + BitVec.ofNat 64 i) = some 0) →
      Same m0 a.ps [] (own.filter (· ≠ b)) c.data.dmem r.data.dmem → Reaches s0 r → Built' σ' own x Te F more' r.data → Eventually (step1 Host.exe) R r) : Eventually (step1 Host.exe) R c := by
  obtain ⟨hk1, hs1⟩ := hc
  have hbo : b ∈ own := B.mid.held b (List.mem_append_left _ hb)
  have hl := block_lent E.home hk1 (by decide) hSr hbo (o := 0) (k := n) (by omega)
  have hsp := spot_block (Sr := Sr) (F := openFrame) (old := []) E.home E.args hk1 (by decide) hSr (fun _ h ↦ (nomatch h)) hbo (fun h ↦ (nomatch h)) (o := 0) (k := n) (by omega)
  simp only [off_zero] at hl hsp
  obtain ⟨hw, hD⟩ := hl _ List.mem_cons_self
  refine fill_step E.home hk1 (by decide) (by decide) hSr hdi hdx h0 hw hD hr hset hpc hsi fun r hpc2 hk2 hsv hcp hso hr2 ↦ ?_
  have hf : ∀ c ∈ own.filter (· ≠ b), c ∈ own ∧ c ≠ b := fun c hc ↦ by simpa [List.mem_filter] using hc
  have hsub : ∀ {q}, InRange b.1 n q → InRange b.1 b.2 q := fun hq ↦ Nat.lt_of_lt_of_le hq hn
  have h2 : Same m0 a.ps [] (own.filter (· ≠ b)) c.data.dmem r.data.dmem :=
    ⟨fr_out E.home hk1 hSr hso E.args hsp.fr, own_out E.home hk1 hSr hso (fun c hc ↦ (hf c hc).1) fun c hc q hq hq' ↦ (hf c hc).2 (own_eq hk1 (hf c hc).1 hbo hq (hsub hq')), ps_out E.home hk1 hSr hso hsp.ps⟩
  have h3 : Same m0 a.ps L (own.filter (· ≠ b)) m.dmem r.data.dmem := List.append_nil L ▸ (show Same m0 a.ps L (own.filter (· ≠ b)) m.dmem c.data.dmem from ⟨hs1.frame, hs1.held.sub fun c hc ↦ (hf c hc).1, hs1.state⟩).trans h2 fun _ h ↦ h
  refine cont r hpc2 hsv hcp h2 hr2 ?_
  refine B.quiet hk2 ⟨h3.frame, h3.held.sub fun c hc ↦ ?_, h3.state⟩ hL (fun _ hb _ ↦ hb) (fun b hb ↦ B.mid.held b (List.mem_append_left _ hb)) (List.nodup_append.mp B.busy_nodup).1 (fun _ hb ↦ .inl hb) (h3.words hk fun w hw ↦ B.mid.more w (hs w hw))
  obtain ⟨y1, y2⟩ := List.mem_filter.mp hc
  exact List.mem_filter.mpr ⟨y1, by simpa using fun e : c = b ↦ of_decide_eq_true y2 (e ▸ hb)⟩

/-- The code's count of the elements, and their bytes. -/
theorem cells_eval (n : Nat) : BinOp.shl.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 192)) (BitVec.ofNat 64 6) = BitVec.ofNat 64 (64 * (n + 192)) := by
  rw [addW, ← BitVec.ofNat_add, shl_lit _ (by decide), Nat.mul_comm]
  rfl

/-- The cut at 3438 as the terms half built. -/
theorem _root_.ProverAsm.Contract.Whir.AtRingTerms.built (b1 : 16 ≤ a.μ) (h : AtRingTerms rt S σ T pool wp tb cell sc a m0 σ' own m lines e pt pw ct cw) :
    Built' σ' own [] (openBasis a).terms (openLanes a).toList [(192, 6)] m := by
  have hl : (openBasis a).terms.rings.length = 1 := by rw [← ringed_all b1]; rfl
  have hm := h.mid
  rw [← hl, ← List.nil_append (builtBlocks _ _ _ _)] at hm
  exact ⟨hm, h.terms, h.lanes⟩

/-- There is one range for each claim. -/
theorem basis_ranges (a : OpenArgs) : (openBasis a).terms.ranges.length = a.rest.length := by
  have hp : (openPoints a).length = a.rest.length := by rw [openPoints, List.length_map]
  unfold openBasis initialBasis
  simp only [List.length_map, List.length_range, hp]

/-- **A block for the table**, from directive 3438 to 3507. -/
theorem table_room (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hmal : MallocSpec rt Sr) (hset : MemsetSpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (hn : a.rest.length + 1 ≤ maxStackedClaims)
    (h : AtRingTerms rt S σ T pool wp tb cell sc a m0 σ' own st.data lines e pt pw ct cw) (hpc : st.pc = Host.addrOf (k + 3438)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ z.pc = Host.addrOf (k + 3507) ∧ ∃ σ2 own2 tp, AtZeros rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ2 own2 tp z.data)) st := by
  have hF : openFrame = 18056 := rfl
  have hm : maxStackedClaims = 512 := rfl
  have hS := E.stack
  obtain ⟨b1, b2, -⟩ := Blocks.stack_facts E.pre
  have B := h.built b1
  have hcc : cellCount a = 64 * (a.rest.length + 192) := rfl
  have hrl : rowLen a = a.rest.length + 192 := rfl
  obtain ⟨_, hv⟩ := B.terms.2.1
  have c4 := hv.2.2.1
  rw [basis_ranges a, ofr_off, ofr_off] at c4
  have hms : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  have hmt : "memset" ∈ runtimeSyms := by simp [runtimeSyms]
  have hgot := clr_got E (kept_clr E.home (by omega) B.mid.kept) hms
  let g := ghosts m0 openFrame [gotAddr "malloc", BitVec.ofNat 64 a.μ, a.stackVec, BitVec.ofNat 64 a.rest.length]
  have hrs : xA.regions g = frameReg m0 openFrame 16 :: [(gotAddr "malloc", 8)] := rfl
  let cS : Sym := .bin .shl .W64 (.bin .add .W64 (.var 21) (.lit 192)) (.lit 6)
  let bS : Sym := .bin .add .W64 (.bin .mul .W64 cS (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 cS (.lit 8)) (.lit 2))
  have e1 : cS.eval (xA.envAt k g st.data) = BitVec.ofNat 64 (cellCount a) := cells_eval _
  have e2 : bS.eval (xA.envAt k g st.data) = BitVec.ofNat 64 (24 * cellCount a) := by
    show BinOp.add.apply .W64 (BinOp.mul.apply .W64 (cS.eval (xA.envAt k g st.data)) (BitVec.ofNat 64 8)) (BinOp.mul.apply .W64 (BinOp.mul.apply .W64 (cS.eval (xA.envAt k g st.data)) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = _
    rw [e1, times_24]
  have t1 : (CmpOp.ult.apply .W64 (cS.eval (xA.envAt k g st.data)) (BitVec.ofNat 64 384307168202282325) || CmpOp.eq.apply .W64 (cS.eval (xA.envAt k g st.data)) (BitVec.ofNat 64 384307168202282325)) = true := by
    rw [e1, ultN (by omega) (by decide), decide_eq_true (by omega), Bool.true_or]
  have t2 : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (bS.eval (xA.envAt k g st.data)) (bS.eval (xA.envAt k g st.data))) (BitVec.ofNat 64 0) = false := by
    rw [e2, andW, eqN (by omega) (by decide)]; exact decide_eq_false (by omega)
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) qA hrs ⟨hgot.1, trivial⟩ (List.pairwise_singleton _ _) hpc rfl ⟨h.rdx, (ofW _).symm.trans (congrArg _ h.rbp), h.r15, trivial⟩
    ⟨word_in (n := 16) (B.word (o := 192) (v := 6) List.mem_cons_self) rfl, word_in (n := 16) (o := 5288) (wordAt_of_usizeAt c4) (natW (by omega)), (by show WordAt _ (gotAddr "malloc" + 0#64) 8 _; rw [BitVec.add_zero]; exact hgot.2), trivial⟩
    ⟨rfl, trivial⟩ trivial trivial trivial ⟨trivial, rfl, trivial, trivial⟩ hr ⟨fun z hl _ _ ↦ absurd (t2.symm.trans hl.2.1.1) (by decide), fun c hl hz hK ↦ ?_, fun z hl _ _ ↦ absurd (t1.symm.trans hl.2.1.1) (by decide), trivial⟩
  have hc := leaf_call hK [(0, 0, 8), (0, 104, 112), (0, 32, 40), (0, 200, 208)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have w96 := go_word hrs hl 96 (.bin .add .W64 (.var 21) (.lit 192)) (n := rowLen a) (by decide +kernel) (by
    show (BinOp.add.apply .W64 (BitVec.ofNat 64 a.rest.length) (BitVec.ofNat 64 192)).toNat = _
    rw [addW, ← BitVec.ofNat_add, natW (by omega)]
    rfl)
  have w24 := go_word hrs hl 24 bS (n := 24 * cellCount a) (by decide +kernel) ((congrArg BitVec.toNat e2).trans (natW (by omega)))
  have w192 := go_word hrs hl 192 (.lit 6) (n := 6) (by decide +kernel) rfl
  refine go_malloc (calls := calls) (N := 24 * cellCount a) (more' := []) E hmal hSr B hc (by decide +kernel) rfl (fun _ h ↦ (nomatch h)) hl.2.2.1 (i := 3482) hl.2.2.2 (malloc_site (by decide +kernel))
    ((congrArg BitVec.toNat (go_reg hl .rdi bS (by decide +kernel) e2)).trans (natW (by omega))) (by omega) hz fun r σ2 hpc2 hsv _ hs3 hr2 hx ↦ ?_
  have rbx := (hsv .rbx rfl).trans (go_reg hl .rbx cS (by decide +kernel) e1)
  have r12 := (hsv .r12 rfl).trans (go_reg hl .r12 (.lit 1) (by decide +kernel) rfl)
  have r14 := (hsv .r14 rfl).trans (go_reg hl .r14 (.var 21) (by decide +kernel) rfl)
  have r15 := (hsv .r15 rfl).trans (go_reg hl .r15 (.var 20) (by decide +kernel) rfl)
  have rbp := (hsv .rbp rfl).trans (go_reg hl .rbp (.var 19) (by decide +kernel) rfl)
  have w24 := hs3.word (o := 24) (by decide) (by decide) w24
  have w96 := hs3.word (o := 96) (by decide) (by decide) w96
  have w192 := hs3.word (o := 192) (by decide) (by decide) w192
  have u2 : CmpOp.ult.apply .W64 (BitVec.ofNat 64 (cellCount a)) (BitVec.ofNat 64 2) = false := by rw [ultN (by omega) (by decide)]; exact decide_eq_false (by omega)
  have hgate : ∀ {own2 x2}, Built' σ2 own2 x2 (openBasis a).terms (openLanes a).toList [] r.data → Seen S m0 16 r.data.dmem (gotAddr "memset", 8) ∧ WordAt r.data.dmem (gotAddr "memset") 8 (Kraken.label! "memset").toBitVec.toNat := fun B2 ↦ clr_got E (kept_clr E.home (by omega) B2.mid.kept) hmt
  rcases hx with ⟨hx0, hstop, B2⟩ | ⟨hx0, hal, -, B2⟩
  · have z0 : (!CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (reg r.data .rax) (reg r.data .rax)) (BitVec.ofNat 64 0)) = false := by rw [zero64, decide_eq_true hx0]; rfl
    let g2 := ghosts m0 openFrame [gotAddr "memset", reg r.data .rax, BitVec.ofNat 64 (cellCount a), BitVec.ofNat 64 (24 * cellCount a)]
    have hrs2 : xB.regions g2 = frameReg m0 openFrame 16 :: [(gotAddr "memset", 8)] := rfl
    refine built_go (s0 := r) E (B2.add w24) [] (fun _ hb ↦ (nomatch hb)) qB hrs2 ⟨(hgate B2).1, trivial⟩ (List.pairwise_singleton _ _) hpc2 rfl ⟨rfl, rbx, r12, trivial⟩
      ⟨word_in (n := 16) w24 (natW (by omega)), (by show WordAt _ (gotAddr "memset" + 0#64) 8 _; rw [BitVec.add_zero]; exact (hgate B2).2), trivial⟩ ⟨rfl, trivial⟩ trivial trivial trivial ⟨trivial, rfl, trivial, trivial⟩ (.refl _)
      ⟨fun z2 hl2 _ _ ↦ absurd (z0.symm.trans hl2.2.1.2.1) (by decide), fun z2 hl2 _ _ ↦ absurd (z0.symm.trans hl2.2.1.2.1) (by decide), fun z2 hl2 hz2 hK2 ↦ ?_, trivial⟩
    have B3 := (B2.add w24).leaf (more' := [(24, 24 * cellCount a)]) hK2 (fun _ hb ↦ (nomatch hb)) [(0, 88, 96)] (by decide +kernel) (by decide +kernel) (frame_writes (by decide +kernel)) (by decide +kernel) rfl (fun _ h ↦ h)
    let g3 := ghosts m0 openFrame [BitVec.ofNat 64 (24 * cellCount a)]
    have hrs3 : xR.regions g3 = frameReg m0 openFrame 16 :: [] := rfl
    refine built_go (s0 := r) E B3 [] (fun _ hb ↦ (nomatch hb)) qR hrs3 trivial .nil hl2.2.2 rfl trivial ⟨word_in (n := 16) (B3.word (o := 24) (v := 24 * cellCount a) List.mem_cons_self) (natW (by omega)), trivial⟩ trivial trivial trivial trivial ⟨rfl, trivial⟩ hz2
      ⟨fun z3 hl3 hz3 _ ↦ .done _ (.inl (hstop z3 hz3 (.inl ⟨hl3.2.2.1, ?_⟩))), trivial⟩
    rw [go_reg hl3 .rdi (.lit 8) (by decide +kernel) rfl]; show BitVec.ofNat 64 8 ≠ 0; decide
  obtain ⟨tp, htp⟩ : ∃ p, reg r.data .rax = p := ⟨_, rfl⟩
  rw [htp] at hx0 hal B2
  have z1 : (!CmpOp.eq.apply .W64 (BinOp.and.apply .W64 tp tp) (BitVec.ofNat 64 0)) = true := by rw [zero64, decide_eq_false hx0]; rfl
  let g2 := ghosts m0 openFrame [gotAddr "memset", tp, BitVec.ofNat 64 (cellCount a), BitVec.ofNat 64 (24 * cellCount a)]
  have hrs2 : xB.regions g2 = frameReg m0 openFrame 16 :: [(gotAddr "memset", 8)] := rfl
  have e3 : BinOp.add.apply .W64 (BitVec.ofNat 64 (24 * cellCount a)) (BitVec.ofNat 64 18446744073709551592) = BitVec.ofNat 64 (24 * cellCount a - 24) := by
    rw [addW, show (18446744073709551592#64) = -(24#64) by decide, ← BitVec.sub_eq_add_neg]
    have := sub_lit (x := 24 * cellCount a) (y := 24) (by omega)
    rwa [subW] at this
  refine built_go E (B2.sub fun _ h ↦ h) [] (fun _ hb ↦ (nomatch hb)) qB hrs2 ⟨(hgate B2).1, trivial⟩ (List.pairwise_singleton _ _) hpc2 rfl ⟨htp, rbx, r12, trivial⟩
    ⟨word_in (n := 16) w24 (natW (by omega)), (by show WordAt _ (gotAddr "memset" + 0#64) 8 _; rw [BitVec.add_zero]; exact (hgate B2).2), trivial⟩ ⟨rfl, trivial⟩ trivial trivial trivial ⟨trivial, rfl, trivial, trivial⟩ hr2
    ⟨fun z2 hl2 _ _ ↦ absurd (u2.symm.trans hl2.2.1.1) (by decide), fun c2 hl2 hz2 hK2 ↦ ?_, fun z2 hl2 _ _ ↦ absurd (z1.symm.trans hl2.2.1.1) (by decide), trivial⟩
  have hc2 := leaf_call hK2 [(0, 0, 8), (0, 64, 72), (0, 56, 64), (0, 168, 176), (0, 88, 96)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ws : ∀ w ∈ zeroWords a tp, OfrWord m0 w.1 w.2 c2.data := fun w hw ↦ by
    simp only [zeroWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact go_word hrs2 hl2 56 (.lit 1) (by decide +kernel) rfl
    · exact go_word hrs2 hl2 48 (.var 20) (by decide +kernel) (natW (by omega))
    · exact go_word hrs2 hl2 160 (.var 20) (by decide +kernel) (natW (by omega))
    · exact go_word hrs2 hl2 80 (.var 19) (by decide +kernel) rfl
    · exact hc2.2.word (o := 96) (by decide) (by decide) w96
    · exact hc2.2.word (o := 192) (by decide) (by decide) w192
  refine go_fill (b := (tp, 24 * cellCount a)) (n := 24 * cellCount a - 24) (more' := []) E hset hSr B2 hc2 (by decide +kernel) rfl (fun _ h ↦ (nomatch h)) List.mem_cons_self (by omega) (Nat.sub_le _ _) hl2.2.2.1 (go_reg hl2 .rdi (.var 19) (by decide +kernel) rfl)
    (go_reg hl2 .rsi (.lit 0) (by decide +kernel) rfl) ((congrArg BitVec.toNat (go_reg hl2 .rdx (.bin .add .W64 (.var 21) (.lit 18446744073709551592)) (by decide +kernel) e3)).trans (natW (by omega))) hz2 fun y hpc3 hsv3 hcp hs5 hr3 B3 ↦ ?_
  exact .done _ (.inr ⟨hr3, hpc3.trans hl2.2.2.2, σ2, _, tp, ⟨{ B3.mid with more := hs5.words rfl ws }, B3.terms, B3.lanes⟩, hcp, hal 3 (by decide) (by omega), (hsv3 .rbx rfl).trans (go_reg hl2 .rbx (.var 19) (by decide +kernel) rfl),
    (hsv3 .r12 rfl).trans (go_reg hl2 .r12 (.var 21) (by decide +kernel) rfl), (hsv3 .r14 rfl).trans (go_reg hl2 .r14 (.reg .r14) (by decide +kernel) r14), (hsv3 .r15 rfl).trans (go_reg hl2 .r15 (.reg .r15) (by decide +kernel) r15),
    (hsv3 .rbp rfl).trans (go_reg hl2 .rbp (.reg .rbp) (by decide +kernel) rbp)⟩)

end

#guard_axioms go_fill
#guard_axioms table_room

end ProverAsm.Whir.Open.Table
