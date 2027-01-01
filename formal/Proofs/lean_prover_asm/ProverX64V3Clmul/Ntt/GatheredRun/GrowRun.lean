module

public import ProverX64V3Clmul.Ntt.GatheredRun.GrowWalks
public import ProverX64V3Clmul.Ntt.GatheredRun.GrowRound
public import ProverX64V3Clmul.Ntt.GatheredRun.Bounds
public import ProverX64V3Clmul.Ntt.Transpose.Lane
public import ProverX64V3Clmul.Ntt.Transpose.Register
public import ProverAsm.Bus.X64.Kit
import all ProverX64V3Clmul.Ntt.GatheredRun.GrowWalks
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure: from the borrow of `SCRATCH` to the growth of its lines

`borrow_run`: from the return of `register`, or from the borrow, the closure's code takes the borrow (the flag `-1`)
and compares the lines with what the claim needs (`GJob.need` words). It ends at a state of two kinds:

- `Ready`: at 87, the lines hold the words; or at 52, the capacity is enough. The return of
  `do_reserve_and_handle` (1608) is `Ready` too. So the later code has one start.
- `AtReserve`: at the call of `do_reserve_and_handle`, for a capacity that is too small.

**The one numeric premise** is `y.need ≤ 2 ^ 58`: the words have a size in 64 bits. `GJob.need_fits` gives it for a pass
that stages a lane-major message, of at most 18 layers. `GJob.need_window` gives it for a source in the window, whose
need is at most the window.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverAsm.Contract.Commit.TransformJobs (gpassWords)

set_option Elab.async false

@[expose] public section

/-- **The words that a claim's stage and scratch need**. A pass that stages a lane-major message needs a group of
`2 ^ g` rows of 64 words, twice if the window has more than one block. `srcNeed` is the need for a source in the
window. -/
def GJob.need {κ : SrcKind} (y : GJob κ) : Nat :=
  match κ with
  | .lanes => 2 ^ y.gp.g * 64 + if decide (1 < y.gp.held / y.gp.B) then 2 ^ y.gp.g * 64 else 0
  | .copy _ => srcNeed y.gp true
  | .replicas => srcNeed y.gp false

/-- **The frame's words after the borrow**, by offset: the prologue's, the pass, the cell's address, the table. -/
def bodyWords {κ : SrcKind} (y : GJob κ) (m0 : MachineData) (cell : BitVec 64) : List (Nat × BitVec 64) :=
  (32, y.pass) :: (152, cell) :: (168, y.ntt) :: proWords y m0

/-- **The frame after the borrow**: its words, and the closure's return address. -/
structure Frame {κ : SrcKind} (y : GJob κ) (m0 : MachineData) (cell : BitVec 64) (d : DataMem) : Prop where
  words : ∀ w ∈ bodyWords y m0 cell, WordAt d (fr m0 w.1) 8 w.2.toNat
  ret : ∀ j < 8, d.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)

/-- **The lines are ready to use or to resize**: the scratch is borrowed (flag `-1`), its lines `line`, its length
`len`. At 87 the length is enough. At 52, and at the return of `do_reserve_and_handle` (1608), the capacity is. -/
structure Ready [Host] (k : Nat) {κ : SrcKind} (y : GJob κ) (m0 : MachineData) (cell : BitVec 64)
    (line : BitVec 64 × Nat) (len : Nat) (st : MachineState) : Prop where
  rsp : rspOf st.data = fr m0 8
  df : st.data.df = false
  frame : Frame y m0 cell st.data.dmem
  scr : ScratchF st.data.dmem cell line (2 ^ 64 - 1) len
  place : (st.pc = Host.addrOf (k + 87) ∧ y.need ≤ 8 * len ∧ reg st.data .rbx = BitVec.ofNat 64 (8 * len) ∧
      reg st.data .rsi = BitVec.ofNat 64 y.need ∧ reg st.data .r15 = y.pass ∧ reg st.data .r12 = y.ntt) ∨
    ((st.pc = Host.addrOf (k + 1608) ∨ (st.pc = Host.addrOf (k + 52) ∧ reg st.data .rcx = cell ∧
        reg st.data .r12 = BitVec.ofNat 64 len)) ∧
      8 * len < y.need ∧ (y.need + 7) / 8 ≤ line.2 ∧ reg st.data .rbx = BitVec.ofNat 64 ((y.need + 7) / 8) ∧
      reg st.data .r13 = BitVec.ofNat 64 y.need ∧ reg st.data .r14 = BitVec.ofNat 64 len ∧
      reg st.data .r15 = BitVec.ofNat 64 ((y.need + 7) / 8 - len))

/-- **At the call of `do_reserve_and_handle`**: `line` has fewer lines than the claim needs. -/
structure AtReserve [Host] (k : Nat) {κ : SrcKind} (y : GJob κ) (m0 : MachineData) (cell : BitVec 64)
    (line : BitVec 64 × Nat) (len : Nat) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! reserveSym
  ret : retOf st.data = Host.addrOf (k + 1608)
  rsp : rspOf st.data = fr m0 0
  df : st.data.df = false
  frame : Frame y m0 cell st.data.dmem
  scr : ScratchF st.data.dmem cell line (2 ^ 64 - 1) len
  short : 8 * len < y.need
  few : line.2 < (y.need + 7) / 8
  rdi : reg st.data .rdi = cell + 8#64
  rsi : reg st.data .rsi = BitVec.ofNat 64 len
  rdx : reg st.data .rdx = BitVec.ofNat 64 ((y.need + 7) / 8 - len)
  rcx : reg st.data .rcx = 64#64
  r8 : reg st.data .r8 = 64#64
  rbx : reg st.data .rbx = BitVec.ofNat 64 ((y.need + 7) / 8)
  r13 : reg st.data .r13 = BitVec.ofNat 64 y.need
  r14 : reg st.data .r14 = BitVec.ofNat 64 len
  r15 : reg st.data .r15 = BitVec.ofNat 64 ((y.need + 7) / 8 - len)

/-- The environment of `wA` and `wB`: the frame and the worker's cell, both written. -/
def envG (m0 : MachineData) (cell : BitVec 64) (d : MachineData) (ret : BitVec 64) : Env :=
  { Env.ofMachine d [(fr m0 0, 520), (cell, scratchCellBytes)] (ret := ret) with roRegions := [] }

/-- **What a leaf of `wB` leaves in memory**, whichever it is. -/
structure Grew {κ : SrcKind} (y : GJob κ) (m0 : MachineData) (cell : BitVec 64) (d d' : MachineData) : Prop where
  kept : Kept d.dmem d'.dmem
  same : SameOutside d.dmem d'.dmem fun q => InRange (fr m0 0) 520 q ∨ InRange cell scratchCellBytes q
  df : d'.df = d.df
  frame : Frame y m0 cell d'.dmem
  scr : ∀ line len, ScratchF d.dmem cell line 0 len → ScratchF d'.dmem cell line (2 ^ 64 - 1) len

end

public section

/-! ## What a claim needs -/

/-- The need of a pass that stages a lane-major message fits, for a pass of at most 18 layers. -/
theorem GJob.need_fits {y : GJob} (hg : y.gp.g ≤ 18) : y.need ≤ 2 ^ 58 := by
  have h2 : 2 ^ y.gp.g ≤ 2 ^ 18 := Nat.pow_le_pow_right (by decide) hg
  show 2 ^ y.gp.g * 64 + (if decide (1 < y.gp.held / y.gp.B) then 2 ^ y.gp.g * 64 else 0) ≤ 2 ^ 58
  split <;> omega

/-- The need of a pass whose source is in the window fits, for a pass of at most 18 layers on at most 4096 lanes. -/
theorem GJob.need_window {κ : SrcKind} {y : GJob κ} (hκ : κ ≠ .lanes) (hg : y.gp.g ≤ 18) (hn : y.gp.numNtts ≤ 4096) :
    y.need ≤ 2 ^ 58 := by
  have hw : 2 ^ y.gp.g * y.gp.numNtts ≤ 2 ^ 18 * 4096 := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hg) hn
  have h1 : ∀ b, srcNeed y.gp b ≤ 2 ^ 58 := fun b => by
    unfold srcNeed
    split <;> omega
  cases κ with
  | lanes => exact absurd rfl hκ
  | copy _ => exact h1 true
  | replicas => exact h1 false

/-- **R13 after the prologue** is the need. -/
theorem GJob.Inv.need [Kraken.Labels] {κ : SrcKind} {y : GJob κ} {d : DataMem} (h : y.Inv d) :
    BitVec.ofNat 64 (wordOf d (off y.pass 160) 8) + BitVec.ofNat 64 (wordOf d (off y.pass 168) 8) =
      BitVec.ofNat 64 y.need := by
  obtain ⟨⟨-, -, -, -, -, hw, -⟩, -⟩ := h
  have key : ∀ a b : Nat, (160, a) ∈ gpassWords y.gp y.src y.stream → (168, b) ∈ gpassWords y.gp y.src y.stream →
      a + b = y.need → BitVec.ofNat 64 (wordOf d (off y.pass 160) 8) + BitVec.ofNat 64 (wordOf d (off y.pass 168) 8) =
        BitVec.ofNat 64 y.need := fun a b ha hb e => by
    rw [(ProverAsm.Bus.X64.wordAt_of_usizeAt (hw (160, a) ha)).2,
      (ProverAsm.Bus.X64.wordAt_of_usizeAt (hw (168, b) hb)).2, ← BitVec.ofNat_add, e]
  rcases κ with _ | (_ | _) | _
  · exact key (2 ^ y.gp.g * 64) (if decide (1 < y.gp.held / y.gp.B) then 2 ^ y.gp.g * 64 else 0)
      (List.mem_of_getElem? (i := 14) rfl) (List.mem_of_getElem? (i := 15) rfl) rfl
  · exact key (2 ^ y.gp.g * y.gp.numNtts) (if decide (1 < y.gp.held / y.gp.B) then 2 ^ y.gp.g * y.gp.numNtts else 0)
      (List.mem_of_getElem? (i := 14) rfl) (List.mem_of_getElem? (i := 15) rfl) rfl
  · exact key (2 ^ y.gp.g * y.gp.numNtts) (if decide (1 < y.gp.held / y.gp.B) then 2 ^ y.gp.g * y.gp.numNtts else 0)
      (List.mem_of_getElem? (i := 14) rfl) (List.mem_of_getElem? (i := 15) rfl) rfl
  · exact key 0 (2 ^ y.gp.g * y.gp.numNtts) (List.mem_of_getElem? (i := 14) rfl) (List.mem_of_getElem? (i := 15) rfl)
      (by
        show 0 + 2 ^ y.gp.g * y.gp.numNtts = srcNeed y.gp false
        unfold srcNeed
        simp)

/-! ## The frame -/

section
variable {κ : SrcKind} {y : GJob κ} {m0 : MachineData} {cell : BitVec 64}

/-- The words of the frame are at offsets from 32 to 512. -/
theorem bodyWords_at {w : Nat × BitVec 64} (hw : w ∈ bodyWords y m0 cell) : 32 ≤ w.1 ∧ w.1 + 8 ≤ 512 := by
  simp only [bodyWords, proWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

/-- **The frame survives** a change of memory that keeps its bytes from offset 32 on. -/
theorem Frame.move {d d' : DataMem} (h : Frame y m0 cell d)
    (hs : ∀ o, 32 ≤ o → o < 520 → d'.get? (fr m0 o) = d.get? (fr m0 o)) : Frame y m0 cell d' := by
  refine ⟨fun w hw => (h.words w hw).of_agree fun i hi => ?_, fun j hj => ?_⟩
  · have := bodyWords_at hw
    rw [fr_add]
    exact hs _ (by omega) (by omega)
  · have e := hs (512 + j) (by omega) (by omega)
    rw [← fr_add, fr_top] at e
    exact e.trans (h.ret j hj)

end

/-! ## The walks -/

section
variable [Host] {k : Nat} {D : Disp} {κ : SrcKind} {y : GJob κ} {m0 d : MachineData} {cell : BitVec 64}

omit [Host] in
/-- The regions of `wA` and `wB`: mapped, not wrapping, the frame apart from the cell. -/
theorem envG_wf {N : Nat} (hN : 512 ≤ N) (hs : StackOk m0 N) (hst : ∀ q, scratchRet m0 N q → (d.dmem.get? q).isSome)
    (hcm : Mapped d.dmem cell scratchCellBytes) (hcn : NoWrap cell scratchCellBytes)
    (hap : ∀ q, InRange cell scratchCellBytes q → ¬ scratchRet m0 N q) (ret : BitVec 64) :
    (envG m0 cell d ret).WFRo := by
  have hF := fr_toNat hs hN (o := 0) (by decide)
  have hsp := hs.2.1
  have hsN := hs.1
  have hfr : ∀ i < 520, scratchRet m0 N (fr m0 0 + BitVec.ofNat 64 i) := fun i hi => by
    rw [fr_add]
    exact fr_stk hs hN (by omega)
  have ap : Apart (fr m0 0) 520 cell scratchCellBytes :=
    ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hin => by
      have e := hfr _ hin
      rw [BarFix.at_off] at e
      exact hap _ (ProverAsm.Runtime.inRange_ofLt hi) e
  refine Env.wf_of_ro (env := envG m0 cell d ret) ⟨⟨fun i hi => hst _ (hfr i hi), ?_⟩, ⟨hcm, hcn⟩, trivial⟩ ?_
  · unfold NoWrap
    rw [hF]
    omega
  · intro r r' b b' n n' _ hne h1 h2
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hr2' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    rcases (show (r = 0 ∧ r' = 1) ∨ (r = 1 ∧ r' = 0) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases h1
      cases h2
      exact ap
    · cases h1
      cases h2
      unfold Apart at ap ⊢
      omega

omit [Host] in
/-- The regions' bytes are the frame's and the cell's. -/
theorem envG_acc {ret : BitVec 64} {A : BitVec 64 → Prop}
    (hA : ∀ q, InRange (fr m0 0) 520 q ∨ InRange cell scratchCellBytes q → A q) (r : Nat) (b : BitVec 64) (n : Nat)
    (hb : (envG m0 cell d ret).regions[r]? = some (b, n)) (i : Nat) (hi : i < n) : A (b + BitVec.ofNat 64 i) := by
  rcases r with _ | _ | r
  · cases hb
    exact hA _ (.inl (ProverAsm.Runtime.inRange_ofLt hi))
  · cases hb
    exact hA _ (.inr (ProverAsm.Runtime.inRange_ofLt hi))
  · simp [envG, Env.ofMachine] at hb

/-- A byte of a region that no write covers is as at the walk's start. -/
theorem envG_byte {ret : BitVec 64} {S : SState} {d' : MachineData} (hm : Match (envG m0 cell d ret) S d') {r : Nat}
    {b : BitVec 64} {n : Nat} (hb : (envG m0 cell d ret).regions[r]? = some (b, n)) {ws : List (Nat × Nat)}
    (hk : ProverX64V3Clmul.Runtime.keepsOff r n ws S.mem = true) {o : Nat} (ho : o < n)
    (hw : ∀ ab ∈ ws, ¬ (ab.1 ≤ o ∧ o < ab.2)) :
    d'.dmem.get? (b + BitVec.ofNat 64 o) = d.dmem.get? (b + BitVec.ofNat 64 o) := by
  have e := hm.mem r b n hb o ho
  unfold memByte at e
  rw [ProverX64V3Clmul.Runtime.keepsOff_none hk ho hw] at e
  exact e

/-- The writes of a walk are in the regions `rs`. -/
theorem envG_same {ret : BitVec 64} (hwf : (envG m0 cell d ret).WFRo) {S : SState} {d' : MachineData}
    (hm : Match (envG m0 cell d ret) S d') {rs : List Nat} (hwi : ProverX64V3Clmul.Trace.writesIn rs S = true) :
    SameOutside d.dmem d'.dmem fun q => (0 ∈ rs ∧ InRange (fr m0 0) 520 q) ∨
      (1 ∈ rs ∧ InRange cell scratchCellBytes q) := fun q hq => by
  refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf hwi fun r hr b sz hb hin => hq ?_
  rcases r with _ | _ | r
  · cases hb
    exact .inl ⟨hr, hin⟩
  · cases hb
    exact .inr ⟨hr, hin⟩
  · simp [envG, Env.ofMachine] at hb

/-- **A leaf of `wB`** has the writes of `grewOk` only. -/
theorem grew_of {ret : BitVec 64} (hwf : (envG m0 cell d ret).WFRo) (hB : Body D y m0 d)
    (hcell : WordAt d.dmem (fr m0 152) 8 cell.toNat) {S : SState} {d' : MachineData}
    (hm : Match (envG m0 cell d ret) S d') (hok : grewOk S = true) : Grew y m0 cell d d' := by
  simp only [grewOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨hwi, hf⟩, hc⟩, w32⟩, w168⟩, wflag⟩ := hok
  have hb0 : (envG m0 cell d ret).regions[0]? = some (fr m0 0, 520) := rfl
  have hb1 : (envG m0 cell d ret).regions[1]? = some (cell, scratchCellBytes) := rfl
  have hfr : ∀ o, 8 ≤ o → o < 520 → ¬ (32 ≤ o ∧ o < 40) → ¬ (168 ≤ o ∧ o < 176) →
      d'.dmem.get? (fr m0 o) = d.dmem.get? (fr m0 o) := fun o h8 ho h1 h2 => by
    rw [← Nat.zero_add o, ← fr_add]
    exact envG_byte hm hb0 hf ho (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro ab (rfl | rfl | rfl) <;> simp only <;> omega)
  have keep : ∀ (o v : Nat), 8 ≤ o → o + 8 ≤ 520 → (o + 8 ≤ 32 ∨ (40 ≤ o ∧ o + 8 ≤ 168) ∨ 176 ≤ o) →
      WordAt d.dmem (fr m0 o) 8 v → WordAt d'.dmem (fr m0 o) 8 v := fun o v h1 h2 h3 hw =>
    hw.of_agree fun i hi => by
      rw [fr_add]
      exact hfr _ (by omega) (by omega) (by omega) (by omega)
  have wrote : ∀ (o : Nat) (r : Reg64), o + 8 ≤ 520 →
      ProverX64V3Clmul.Runtime.wroteAt 0 o 8 (.reg r) S.mem = true → WordAt d'.dmem (fr m0 o) 8 (reg d r).toNat :=
    fun o r ho hw => by
      have e := ProverX64V3Clmul.Trace.wordAt_of_bytesAt
        (hm.bytesAt_write hb0 (o := o) ho (ProverX64V3Clmul.Runtime.wroteAt_get hw))
      rw [fr_add, Nat.zero_add] at e
      exact e
  have hkept : Kept d.dmem d'.dmem := hm.kept_ro hwf
  refine ⟨hkept, fun q hq => envG_same hwf hm hwi q fun h => hq (h.imp And.right And.right), hm.df, ⟨?_, ?_⟩, ?_⟩
  · intro w hw
    have hpro : w ∈ proWords y m0 → WordAt d'.dmem (fr m0 w.1) 8 w.2.toNat := fun hp => by
      refine keep _ _ ?_ ?_ ?_ (hB.words w hp) <;>
        · simp only [proWords, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
    rcases List.mem_cons.mp hw with rfl | hw
    · have e := wrote 32 .r15 (by decide) w32
      rwa [hB.r15] at e
    rcases List.mem_cons.mp hw with rfl | hw
    · exact keep 152 _ (by decide) (by decide) (by decide) hcell
    rcases List.mem_cons.mp hw with rfl | hw
    · have e := wrote 168 .r12 (by decide) w168
      rwa [hB.r12] at e
    exact hpro hw
  · intro j hj
    have e := hfr (512 + j) (by omega) (by omega) (by omega) (by omega)
    rw [← fr_add, fr_top] at e
    exact e.trans (hB.ret j hj)
  · intro line len hs
    refine hs.setFlag hkept (R := fun q => d'.dmem.get? q ≠ d.dmem.get? q) (fun q hq => Classical.not_not.mp hq)
      (fun i h8 hi hne => hne (envG_byte hm hb1 hc hi (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro ab rfl
        simp only
        omega))) (ProverX64V3Clmul.Ntt.Transpose.wordAt_m1
      (hm.bytesAt_write hb1 (o := 0) (by decide) (ProverX64V3Clmul.Runtime.wroteAt_get wflag)))

/-- **From the return of `register` to the borrow**: the state byte is set to `0`. -/
theorem alive_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 1593)) (hrsp : rspOf st.data = fr m0 8) (hbx : reg st.data .rbx = cell)
    (hwf : (envG m0 cell st.data 0).WFRo) {line : BitVec 64 × Nat} (hline : ScratchAt st.data.dmem cell line)
    {Rd Wr : BitVec 64 → Prop}
    (hRd : ∀ q, InRange (fr m0 0) 520 q ∨ InRange cell scratchCellBytes q → Rd q)
    (hWr : ∀ q, InRange (fr m0 0) 520 q ∨ InRange cell scratchCellBytes q → Wr q) :
    Eventually (step1Acc Rd Wr Host.exe) (fun s => s.pc = Host.addrOf (k + 27) ∧ rspOf s.data = fr m0 8 ∧
      reg s.data .rbx = cell ∧ s.data.df = st.data.df ∧ reg s.data .r15 = reg st.data .r15 ∧
      reg s.data .r12 = reg st.data .r12 ∧ reg s.data .r13 = reg st.data .r13 ∧ Kept st.data.dmem s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem (InRange cell scratchCellBytes) ∧ ScratchAt s.data.dmem cell line) st := by
  have hb1 : (envG m0 cell st.data 0).regions[1]? = some (cell, scratchCellBytes) := rfl
  have hm0 : Match (envG m0 cell st.data 0) sA st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show reg st.data .rsp = fr m0 0 + BitVec.ofInt 64 8
      rw [show reg st.data .rsp = _ from hrsp]
      exact (fr_add m0 0 8).symm
    · show reg st.data .rbx = cell + BitVec.ofInt 64 0
      rw [hbx, ProverX64V3Clmul.Trace.add_ofInt_zero]
  have lb : (envG m0 cell st.data 0).load 1 0 8 = BitVec.ofNat 64 0 := ProverX64V3Clmul.Trace.eval_load (by
    show WordAt st.data.dmem (cell + BitVec.ofNat 64 0) 8 0
    rw [BitVec.add_zero]
    exact hline.1)
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := wA_borrow
  refine walk_thenAcc hk wA hwf ⟨trivial, trivial, trivial⟩ (envG_acc hRd) (fun r b n hb _ => envG_acc hWr r b n hb)
    hpc hm0 ⟨?_, ?_, trivial⟩
  · -- the borrow
    rintro s ⟨hm, -, hpc'⟩
    have hm : Match (envG m0 cell st.data 0) wA.S0 s.data := hm
    have hkept : Kept st.data.dmem s.data.dmem := hm.kept_ro hwf
    refine .done _ ⟨hpc', (hm.regs .rsp _ g1).trans (fr_add m0 0 8), (hm.regs .rbx _ g2).trans
      (ProverX64V3Clmul.Trace.add_ofInt_zero _), hm.df, hm.regs .r15 _ g3, hm.regs .r12 _ g4, hm.regs .r13 _ g5, hkept,
      fun q hq => envG_same hwf hm g6 q fun h => h.elim (fun h => absurd h.1 (by decide)) fun h => hq h.2, ?_⟩
    refine ProverX64V3Clmul.Ntt.Transpose.ScratchAt.setAlive hline hkept (fun q hq => ?_) ?_
    · by_cases hin : InRange cell scratchCellBytes q
      · rw [← BarFix.at_off cell q]
        refine envG_byte hm hb1 g7 hin ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro ab rfl
        simp only
        intro h
        refine hq ?_
        show q = cell + 32#64
        rw [← BarFix.at_off cell q, show (q - cell).toNat = 32 by omega]
      · exact envG_same hwf hm g6 q fun h => h.elim (fun h => absurd h.1 (by decide)) fun h => hin h.2
    · have e := hm.mem 1 cell scratchCellBytes hb1 32 (by decide)
      unfold memByte at e
      rw [show findWrite 1 32 wA.S0.mem = some (.lit 0, 0) from
        ProverX64V3Clmul.Runtime.wroteAt_get g8 0 (by decide)] at e
      refine e.trans ?_
      show some (Sym.byteOf (BitVec.ofNat 64 0) 0) = some 0
      decide
  · -- the cell in use: its borrow flag is not `0`
    rintro s ⟨-, ⟨hc1, -⟩, -⟩
    exfalso
    simp only [SBool.eval, Sym.eval] at hc1
    rw [lb] at hc1
    exact absurd hc1 (by decide)

/-- **From the borrow** to the lines ready, or to the call of `do_reserve_and_handle`. -/
theorem take_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (hg : y.need ≤ 2 ^ 58)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 27)) (hrsp : rspOf st.data = fr m0 8)
    (hbx : reg st.data .rbx = cell) (hdf : st.data.df = false) (hB : Body D y m0 st.data) (hI : y.Inv D.mem)
    (hcell : WordAt st.data.dmem (fr m0 152) 8 cell.toNat)
    (hwf : (envG m0 cell st.data (Host.addrOf (k + 1608)).toBitVec).WFRo) {line : BitVec 64 × Nat}
    (hline : ScratchAt st.data.dmem cell line) {Rd Wr : BitVec 64 → Prop}
    (hRd : ∀ q, InRange (fr m0 0) 520 q ∨ InRange cell scratchCellBytes q → Rd q)
    (hWr : ∀ q, InRange (fr m0 0) 520 q ∨ InRange cell scratchCellBytes q → Wr q) :
    Eventually (step1Acc Rd Wr Host.exe) (fun s => Grew y m0 cell st.data s.data ∧ ∃ len,
      Ready k y m0 cell line len s ∨ AtReserve k y m0 cell line len s) st := by
  obtain ⟨len, hF⟩ := ScratchF.of_scratchAt hline
  have hn : y.need < 2 ^ 64 := Nat.lt_of_le_of_lt hg (by decide)
  have h13 : (envG m0 cell st.data (Host.addrOf (k + 1608)).toBitVec).regs .r13 = BitVec.ofNat 64 y.need :=
    hB.r13.trans hI.need
  have hl : (envG m0 cell st.data (Host.addrOf (k + 1608)).toBitVec).load 1 24 8 = BitVec.ofNat 64 len :=
    ProverX64V3Clmul.Trace.eval_load hF.2.2.2.1.1
  have hc : (envG m0 cell st.data (Host.addrOf (k + 1608)).toBitVec).load 1 8 8 = BitVec.ofNat 64 line.2 :=
    ProverX64V3Clmul.Trace.eval_load hF.2.1
  have h152 : (envG m0 cell st.data (Host.addrOf (k + 1608)).toBitVec).load 0 152 8 = cell := by
    have e : (envG m0 cell st.data (Host.addrOf (k + 1608)).toBitVec).load 0 152 8 = BitVec.ofNat 64 cell.toNat :=
      ProverX64V3Clmul.Trace.eval_load (by
        show WordAt st.data.dmem (fr m0 0 + BitVec.ofNat 64 152) 8 cell.toNat
        rw [fr_add]
        exact hcell)
    rw [e]
    exact ProverX64V3Clmul.Trace.ofNat_toNat' cell
  have hle : len ≤ line.2 := hF.2.2.2.1.2
  have hnw : line.1.toNat + 64 * line.2 ≤ 2 ^ 64 := hF.2.2.2.2.2.2.1
  have hcap : line.2 < 2 ^ 64 := by omega
  have hlen : 8 * len < 2 ^ 64 := by omega
  have hm0 : Match (envG m0 cell st.data (Host.addrOf (k + 1608)).toBitVec) sB st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = fr m0 0 + BitVec.ofInt 64 8
      rw [show reg st.data .rsp = _ from hrsp]
      exact (fr_add m0 0 8).symm
    · show reg st.data .rbx = cell + BitVec.ofInt 64 0
      rw [hbx, ProverX64V3Clmul.Trace.add_ofInt_zero]
    · show (envG m0 cell st.data (Host.addrOf (k + 1608)).toBitVec).load 0 152 8 = cell + BitVec.ofInt 64 0
      rw [h152, ProverX64V3Clmul.Trace.add_ofInt_zero]
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := wB_full
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ := wB_call
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := wB_room
  have hcf := cFull_iff h13 hn hl hlen
  refine walk_thenAcc hk wB hwf ⟨trivial, trivial, rfl, trivial, trivial⟩ (envG_acc hRd)
    (fun r b n hb _ => envG_acc hWr r b n hb) hpc hm0 ⟨?_, ?_, ?_, ?_, trivial⟩
  · -- 87
    rintro s ⟨hm, hcs, hpc'⟩
    have G := grew_of hwf hB hcell hm f6
    have h1 : cFull.eval (envG m0 cell st.data (Host.addrOf (k + 1608)).toBitVec) = true := hcs.1
    rw [hcf, decide_eq_true_iff] at h1
    exact .done _ ⟨G, len, .inl ⟨(hm.regs .rsp _ f1).trans (fr_add m0 0 8), G.df.trans hdf, G.frame, G.scr _ _ hF,
      .inl ⟨hpc', h1, (hm.regs .rbx _ f2).trans (len8S_eval hl), (hm.regs .rsi _ f3).trans h13,
        (hm.regs .r15 _ f4).trans hB.r15, (hm.regs .r12 _ f5).trans hB.r12⟩⟩⟩
  · -- 81
    rintro s ⟨-, hcs, -⟩
    exfalso
    have h1 : cFull.eval (envG m0 cell st.data (Host.addrOf (k + 1608)).toBitVec) = false := hcs.2.1
    have h2 : cNone.eval (envG m0 cell st.data (Host.addrOf (k + 1608)).toBitVec) = true := hcs.1
    rw [hcf, decide_eq_false_iff_not] at h1
    rw [cNone_round h13 hn hl (by omega)] at h2
    exact Bool.false_ne_true h2
  · -- the call
    rintro s ⟨hm, hcs, hpc'⟩
    have G := grew_of hwf hB hcell hm r11
    have h1 : cFull.eval (envG m0 cell st.data (Host.addrOf (k + 1608)).toBitVec) = false := hcs.2.2.1
    have h2 : cRoom.eval (envG m0 cell st.data (Host.addrOf (k + 1608)).toBitVec) = true := hcs.1
    rw [hcf, decide_eq_false_iff_not, Nat.not_le] at h1
    rw [cRoom_round h13 hn hl hc hcap hle h1, decide_eq_true_iff] at h2
    have hadd := addS_round h13 hn hl (by omega)
    refine .done _ ⟨G, len, .inr ⟨hpc'.1, hpc'.2, ?_, G.df.trans hdf, G.frame, G.scr _ _ hF, h1, h2, ?_,
      (hm.regs .rsi _ r3).trans hl, (hm.regs .rdx _ r4).trans hadd, hm.regs .rcx _ r5, hm.regs .r8 _ r6,
      (hm.regs .rbx _ r7).trans (linesS_round h13 hn), (hm.regs .r13 _ r8).trans h13, (hm.regs .r14 _ r9).trans hl,
      (hm.regs .r15 _ r10).trans hadd⟩⟩
    · exact (hm.regs .rsp _ r1).trans (ProverX64V3Clmul.Trace.add_ofInt_zero _)
    · refine (hm.regs .rdi _ r2).trans ?_
      show BinOp.apply .add .W64 ((envG m0 cell st.data (Host.addrOf (k + 1608)).toBitVec).load 0 152 8)
        (BitVec.ofNat 64 8) = _
      rw [ProverX64V3Clmul.Trace.add_apply, h152]
  · -- 52
    rintro s ⟨hm, hcs, hpc'⟩
    have G := grew_of hwf hB hcell hm p8
    have h1 : cFull.eval (envG m0 cell st.data (Host.addrOf (k + 1608)).toBitVec) = false := hcs.2.2.1
    have h2 : cRoom.eval (envG m0 cell st.data (Host.addrOf (k + 1608)).toBitVec) = false := hcs.1
    rw [hcf, decide_eq_false_iff_not, Nat.not_le] at h1
    rw [cRoom_round h13 hn hl hc hcap hle h1, decide_eq_false_iff_not, Nat.not_lt] at h2
    exact .done _ ⟨G, len, .inl ⟨(hm.regs .rsp _ p1).trans (fr_add m0 0 8), G.df.trans hdf, G.frame, G.scr _ _ hF,
      .inr ⟨.inr ⟨hpc', (hm.regs .rcx _ p2).trans h152, (hm.regs .r12 _ p3).trans hl⟩, h1, h2,
        (hm.regs .rbx _ p4).trans (linesS_round h13 hn), (hm.regs .r13 _ p5).trans h13,
        (hm.regs .r14 _ p6).trans hl, (hm.regs .r15 _ p7).trans (addS_round h13 hn hl (by omega))⟩⟩⟩

/-- **From boundary 2**, at the return of `register` or at the borrow, to the lines ready or to the call of
`do_reserve_and_handle`. The code writes the frame and the cell. -/
theorem borrow_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (hg : y.need ≤ 2 ^ 58)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 1593) ∨ st.pc = Host.addrOf (k + 27))
    (hrsp : rspOf st.data = fr m0 8) (hbx : reg st.data .rbx = cell) (hdf : st.data.df = false)
    (hB : Body D y m0 st.data) (hI : y.Inv D.mem) (hcell : WordAt st.data.dmem (fr m0 152) 8 cell.toNat) {N : Nat}
    (hN : 512 ≤ N) (hs0 : StackOk m0 N) (hst : ∀ q, scratchRet m0 N q → (st.data.dmem.get? q).isSome)
    (hap : ∀ q, InRange cell scratchCellBytes q → ¬ scratchRet m0 N q) {line : BitVec 64 × Nat}
    (hline : ScratchAt st.data.dmem cell line) {Rd Wr : BitVec 64 → Prop}
    (hRd : ∀ q, InRange (fr m0 0) 520 q ∨ InRange cell scratchCellBytes q → Rd q)
    (hWr : ∀ q, InRange (fr m0 0) 520 q ∨ InRange cell scratchCellBytes q → Wr q) :
    Eventually (step1Acc Rd Wr Host.exe) (fun s => Kept st.data.dmem s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem (fun q => InRange (fr m0 0) 520 q ∨ InRange cell scratchCellBytes q) ∧
      ∃ len, Ready k y m0 cell line len s ∨ AtReserve k y m0 cell line len s) st := by
  have hcm := hline.2.2.2.2.2.2.2.2.1
  have hcn := hline.2.2.2.2.2.2.2.2.2
  have wf : ∀ (s : MachineData) (ret : BitVec 64), Kept st.data.dmem s.dmem → (envG m0 cell s ret).WFRo :=
    fun s ret hkp => envG_wf hN hs0 (fun q hq => hkp q (hst q hq)) (fun i hi => hkp _ (hcm i hi)) hcn hap ret
  rcases hpc with hpc | hpc
  · refine (alive_run hk hpc hrsp hbx (wf _ _ fun _ h => h) hline hRd hWr).bindR ?_
    rintro s ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩
    -- the frame is off the cell
    have hoff : ∀ o, o < 520 → s.data.dmem.get? (fr m0 o) = st.data.dmem.get? (fr m0 o) := fun o ho =>
      s9 _ fun h => hap _ h (fr_stk hs0 hN ho)
    refine (take_run hk hg s1 s2 s3 (s4.trans hdf) (hB.move s5 s6 s7 fun o _ ho _ => hoff o ho) hI
      (hcell.of_agree fun i hi => ?_) (wf _ _ s8) s10 hRd hWr).monoR ?_
    · rw [fr_add]
      exact hoff _ (by omega)
    · rintro s' ⟨G, h⟩
      exact ⟨fun q hq => G.kept q (s8 q hq), fun q hq => (G.same q hq).trans (s9 q fun h => hq (.inr h)), h⟩
  · exact (take_run hk hg hpc hrsp hbx hdf hB hI hcell (wf _ _ fun _ h => h) hline hRd hWr).monoR
      fun s' ⟨G, h⟩ => ⟨G.kept, G.same, h⟩

end

end

#guard_axioms borrow_run

end ProverX64V3Clmul.Ntt.GatheredRun
