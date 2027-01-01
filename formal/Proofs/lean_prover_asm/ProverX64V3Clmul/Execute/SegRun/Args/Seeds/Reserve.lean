module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.CapFn.Spec
public import ProverX64V3Clmul.Execute.SegRun.Args.Seeds.Contract
public import ProverX64V3Clmul.Execute.SegRun.Args.Seeds.Walks
public import ProverAsm.Runtime.X64.TableLone
public import ProverAsm.Model.HashTable.Rehash
public import ProverAsm.Runtime.X64.CallRule
-- The walks' states, whose registers and writes the proofs read.
import all ProverX64V3Clmul.Execute.SegRun.Args.Seeds.Walks
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# The seeds' `reserve_rehash`, x86v3clmul: the proof

On a table without a block the code only calls `fallible_with_capacity` and copies the new header: half the empty table's capacity is 0, so
the rehash in place is out of reach; there is no entry to move and no block to free.

- `Call0`, `call0`: the call of `fallible_with_capacity`; `At32`, `Call0.after`: its return; `end32`: the end. They are facts of the walks' leaves, for every run.
- `goReserve`: its walk, as a claim's callee has it: one segment end, the call of `malloc`.
- `seedsReserve_spec`: `SeedsReserveSpec`, on the C library's contracts (`AllocGo.lone`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args.Seeds

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.HashTable ProverAsm.Runtime.Topo.HashSet
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverAsm.Runtime.Hrk (word_written load_word inRange_at apart_of_off inRange_off)
open ProverX64V3Clmul.Execute.CapFn (BkOk CapPre CapPost NewTab capFn nbN halfB needB need_empty addC_of toNat_lt64 ofNat_self sub64 toNat_sub_le)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (HeapSeen BlocksIn)
open ProverX64V3Clmul.Execute.ExecuteCellClosure0 (code)
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt)
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Segments (foldHash)

@[expose] public section

/-- **The entry**: an empty table without a block at RDI, `add` in RSI. -/
structure Ent [Kraken.Labels] (S add : Nat) (W : BitVec 64 → Prop) (m : MachineData) : Prop where
  stack : StackOk m S
  df : CallRule m
  got : HeapSeen m S
  own : ∀ q, W q → (m.dmem.get? q).isSome ∧ ¬ scratchRet m S q
  noWrap : NoWrap (reg m .rdi) 32
  wr : ∀ q, InRange (reg m .rdi) 32 q → W q
  mask : WordAt m.dmem (reg m .rdi + 8#64) 8 0
  items : WordAt m.dmem (reg m .rdi + 24#64) 8 0
  rsi : (reg m .rsi).toNat = add
  pos : 0 < add
  le : add ≤ 2 ^ 32

/-- The new table's `b` buckets hold the capacity `add`. -/
def Fit (add b : Nat) : Prop := (∃ e, b = 2 ^ e ∧ 2 ≤ e) ∧ add ≤ capOf (b - 1) ∧ b < 2 ^ 60

/-- **The return**: the header at RDI is that of a new table, in the only block. -/
def End [Kraken.Labels] (add : Nat) (m0 : MachineData) (cs' : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    (∀ g, calleeSaved g = true → st.data.regs.get64 g = m0.regs.get64 g) ∧ st.data.df = false ∧ RetSame m0 st.data ∧
    ∃ (p : BitVec 64) (n : Nat), cs' = [(p, nbN 40 n)] ∧ Fit add n ∧ NewTab st.data.dmem (reg m0 .rdi) p 40 n

/-- The pushed registers: every callee-saved one. -/
def pu : List (Reg64 × Nat) := [(.rbx, 64), (.r12, 72), (.r13, 80), (.r14, 88), (.r15, 96), (.rbp, 104)]

/-- The frame's words at `fallible_with_capacity`'s return: the new table's header. -/
def exP (nb : BitVec 64) (b : Nat) : List (Nat × BitVec 64) :=
  [(32, nb + BitVec.ofNat 64 (ctrlOff 40 b)), (40, BitVec.ofNat 64 (b - 1)), (48, BitVec.ofNat 64 (capOf (b - 1)))]

/-- **The state after the call.** -/
structure At32 [Kraken.Labels] (S add : Nat) (W : BitVec 64 → Prop) (m0 : MachineData) (nb : BitVec 64) (b : Nat) (m : MachineData) : Prop where
  frm : Frm S 112 8 (exP nb b) pu m0 m
  bk : Fit add b
  align : nb.toNat % 16 = 0
  ne : nb ≠ 0
  top : nb.toNat + nbN 40 b < 2 ^ 64
  off : ∀ q, InRange nb (nbN 40 b) q → ¬ AllocRd S (fun _ ↦ False) W m0 [] q
  ctrl : ∀ j < b + 16, m.dmem.get? (nb + BitVec.ofNat 64 (ctrlOff 40 b + j)) = some ctrlEmpty
  hdr : ∀ i < 32, m.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) = m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i)
  rbx : reg m .rbx = reg m0 .rdi
  r12 : reg m .r12 = 0
  r15 : reg m .r15 = 0

/-- **The state at the call.** -/
structure Call0 [Host] (S add k' : Nat) (m0 : MachineData) (st : MachineState) : Prop where
  frm : Frm S 112 0 [] pu m0 st.data
  pc : st.pc = Kraken.label! fallibleCapLabel
  ret : retOf st.data = Host.addrOf (k' + 32)
  off : ∀ q, ¬ scratchRet m0 S q → st.data.dmem.get? q = m0.dmem.get? q
  rdi : reg st.data .rdi = fr 112 m0 + BitVec.ofNat 64 32
  rsi : (reg st.data .rsi).toNat = 40
  rdx : (reg st.data .rdx).toNat = add
  rbx : reg st.data .rbx = reg m0 .rdi
  r12 : reg st.data .r12 = 0
  r15 : reg st.data .r15 = 0

end

public section

theorem saved_all (r : Reg64) (h : calleeSaved r = true) : r ∈ ([] : List Reg64) ∨ r ∈ pu.map (·.1) := by
  cases r <;> first
    | (cases h; done)
    | simp [pu]

section
variable [Host] {rt : Runtime} {S add j k' k'' : Nat} {tb : BitVec 64} {W : BitVec 64 → Prop} {nb : BitVec 64} {m0 : MachineData} {b : Nat}
  {stop : MachineState → Prop} {st : MachineState}

/-- The header is a range that the walk after the call may write. -/
theorem At32.rng (he : Ent S add W m0) (h : At32 S add W m0 nb b st.data) :
    Rng S m0 st.data (AllocWr S W m0 [(nb, nbN 40 b)]) (reg m0 .rdi, 32) :=
  (Rng.of (r := (reg m0 .rdi, 32)) (A := W) (Nat.succ_pos _) (fun i hi ↦ by
    rw [h.hdr i hi]
    exact (he.own _ (he.wr _ (inRange_at he.noWrap hi))).1) he.noWrap he.wr fun q hq ↦ (he.own q hq).2).mono fun _ h ↦ .inl h

/-- **After the call**: a leaf is the return, the new header written. -/
theorem end32 (he : Ent S add W m0) (hS : 112 ≤ S) (h : At32 S add W m0 nb b st.data) {lv : List Leaf}
    (hw : run code (jumpTable code) cuts 32 cutP = some lv) {lf : Leaf} (hlf : lf ∈ lv) {st1 : MachineState}
    (hh : lf.Holds (wenv 112 m0 [(reg m0 .rdi, 32)] [] st.data (Host.addrOf (k' + 32)).toBitVec) k' st1)
    (hs : SameOutside st.data.dmem st1.data.dmem (InLim (wenv 112 m0 [(reg m0 .rdi, 32)] [] st.data (Host.addrOf (k' + 32)).toBitVec)
      [(0, 24, 32), (1, 0, 24)]))
    (hk : Kept st.data.dmem st1.data.dmem) (hoff : OffWs S m0 [(reg m0 .rdi, 32)] st.data.dmem st1.data.dmem) :
    End add m0 [(nb, nbN 40 b)] st1 := by
  obtain rfl := Option.some.inj (w32.symm.trans hw)
  have hf := h.frm
  obtain ⟨⟨e, hb, he2⟩, hcap, hle⟩ := h.bk
  have hadd := he.le
  have hcl := RawTable.capOf_lt (b - 1)
  have hw := h.rng he
  have hnw := he.noWrap
  have hin : ∀ o < nbN 40 b, InRange nb (nbN 40 b) (nb + BitVec.ofNat 64 o) := fun o ho ↦
    inRange_at (by have := h.top; unfold NoWrap; omega) ho
  have hwin : ∀ w ∈ [((reg m0 .rdi, 32) : BitVec 64 × Nat)], Win S m0 st.data w := fun w hw' ↦ by
    rw [List.mem_singleton] at hw'
    rw [hw']
    exact hw.win
  have l32 : (Sym.load 0 32 8).eval (wenv 112 m0 [(reg m0 .rdi, 32)] [] st.data (Host.addrOf (k' + 32)).toBitVec) =
      nb + BitVec.ofNat 64 (ctrlOff 40 b) := hf.fm.load (List.mem_append_left _ (by simp [exP]))
  have l40 : (Sym.load 0 40 8).eval (wenv 112 m0 [(reg m0 .rdi, 32)] [] st.data (Host.addrOf (k' + 32)).toBitVec) =
      BitVec.ofNat 64 (b - 1) := hf.fm.load (List.mem_append_left _ (by simp [exP]))
  have l48 : (Sym.load 0 48 8).eval (wenv 112 m0 [(reg m0 .rdi, 32)] [] st.data (Host.addrOf (k' + 32)).toBitVec) =
      BitVec.ofNat 64 (capOf (b - 1)) := hf.fm.load (List.mem_append_left _ (by simp [exP]))
  rcases List.mem_cons.mp hlf with rfl | hlf
  · -- The new table's address is not null.
    have h1 := congrArg BitVec.toNat (l32.symm.trans (zero64 hh.2.1.1))
    have h2 := h.top
    have h3 : 0 < nb.toNat := BitVec.toNat_pos_of_ne_zero h.ne
    unfold nbN at h2
    rw [toNat_add_of_lt (by omega)] at h1
    have h4 : nb.toNat + ctrlOff 40 b = 0 := h1
    omega
  rcases List.mem_cons.mp hlf with rfl | hlf
  · obtain ⟨hm, hc, hpc1⟩ := hh
    obtain ⟨h1, h2, h3, h4⟩ := hf.fm.back hm rfl (by decide +kernel) rfl saved_all hpc1
    have hf1 := (hf.sub (ex' := []) fun _ h ↦ nomatch h).next (Ws := [(reg m0 .rdi, 32)]) he.stack hS hwin hm hk hs (b := 32) rfl rfl
      (d' := 120) rfl
    have hlt : ∀ x : BitVec 64, x.toNat < 256 ^ 8 := fun x ↦ Nat.lt_of_lt_of_eq x.isLt (by decide)
    have w0 := word_written hm (r := 1) (o := 0) (n := 8) (b := reg m0 .rdi) (sz := 32) rfl (by decide) (v := .load 0 32 8)
      (by decide +kernel) (hlt _)
    have w8 := word_written hm (r := 1) (o := 8) (n := 8) (b := reg m0 .rdi) (sz := 32) rfl (by decide) (v := .load 0 40 8)
      (by decide +kernel) (hlt _)
    have w16 := word_written hm (r := 1) (o := 16) (n := 8) (b := reg m0 .rdi) (sz := 32) rfl (by decide)
      (v := .bin .sub .W64 (.load 0 48 8) (.reg .r15)) (by decide +kernel) (hlt _)
    rw [l32, show reg m0 .rdi + BitVec.ofNat 64 0 = reg m0 .rdi from BitVec.add_zero _] at w0
    rw [l40, toNat_lt64 (by omega)] at w8
    rw [show (Sym.bin .sub .W64 (.load 0 48 8) (.reg .r15)).eval
        (wenv 112 m0 [(reg m0 .rdi, 32)] [] st.data (Host.addrOf (k' + 32)).toBitVec) = _ from sub64, l48,
      show (Sym.reg .r15).eval (wenv 112 m0 [(reg m0 .rdi, 32)] [] st.data (Host.addrOf (k' + 32)).toBitVec) = 0#64 from h.r15,
      BitVec.sub_zero, toNat_lt64 (by omega)] at w16
    refine ⟨h1, h2, h3, h4, hf1.retSame he.stack hS, nb, b, rfl, h.bk, w0, w8, w16, ?_, h.align, fun j hj ↦ ?_⟩
    · -- The count stays 0.
      refine he.items.of_agree fun i hi ↦ ?_
      rw [show reg m0 .rdi + 24#64 + BitVec.ofNat 64 i = reg m0 .rdi + BitVec.ofNat 64 (24 + i) from addr_add _ 24 i]
      refine (hs _ fun hp ↦ ?_).trans (h.hdr (24 + i) (by omega))
      have hj := (he.own _ (he.wr _ (inRange_at he.noWrap (i := 24 + i) (by omega)))).2
      have ha : (reg m0 .rdi + BitVec.ofNat 64 (24 + i)).toNat = (reg m0 .rdi).toNat + (24 + i) :=
        toNat_add_of_lt (by unfold NoWrap at hnw; omega)
      obtain ⟨q, hq, x, sz, hx, h3, h4⟩ := hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · have hx' : some (fr 112 m0, 112 + 8) = some (x, sz) := hx
        cases hx'
        refine hj ?_
        have h5 := he.stack.1
        have h6 := he.stack.2.1
        rw [fr_toNat he.stack hS] at h3 h4
        rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff h5 h6]
        simp only at h3 h4
        omega
      · have hx' : some (reg m0 .rdi, 32) = some (x, sz) := hx
        cases hx'
        simp only at h4
        omega
    · have hj' : ctrlOff 40 b + j < nbN 40 b := by unfold nbN; omega
      refine (hoff _ (fun hs ↦ h.off _ (hin _ hj') (allocRd_stk hs)) fun w hw hq ↦ ?_).trans (h.ctrl j hj)
      rw [List.mem_singleton] at hw
      subst hw
      exact h.off _ (hin _ hj') (.inr (.inl (he.wr _ hq)))
  rcases List.mem_cons.mp hlf with rfl | hlf
  · exact absurd h.r12 (ne64 hh.2.1.1)
  · rw [List.mem_singleton] at hlf
    subst hlf
    exact absurd h.r15 (ne64 hh.2.1.1)

/-- The walk after the call, as a claim's. -/
theorem at32 (hp : NativeRustcX64.Placed code k') (he : Ent S add W m0) (hS : 112 ≤ S) (h : At32 S add W m0 nb b st.data)
    (hpc : st.pc = Host.addrOf (k' + 32)) :
    AllocGo rt S tb (fun _ ↦ False) W m0 (fun _ _ ↦ True) stop (End add m0) 0 [(nb, nbN 40 b)] st := by
  have hf := h.frm
  refine goWalk (Ws := [(reg m0 .rdi, 32)]) (Rs := []) (j := 32) hp w32 he.stack hS hf.stk
    (fun w hw' ↦ by rw [List.mem_singleton] at hw'; rw [hw']; exact h.rng he) (fun _ h ↦ nomatch h)
    (List.pairwise_singleton _ _) (fun _ _ _ h ↦ nomatch h) hpc (by decide +kernel) rfl ⟨rfl, rfl, trivial⟩
    ⟨hf.fm.rsp, h.rbx.trans (BitVec.add_zero _).symm, trivial⟩ trivial (fun _ h ↦ nomatch h) trivial trivial
    [(0, 24, 32), (1, 0, 24)] (b := 32) (by decide +kernel) rfl (by decide) fun lf hlf st1 hh hk hs hoff ↦ ?_
  exact goEnd (end32 he hS h w32 hlf hh hs hk hoff)

/-- **From the entry**: a leaf is the call. -/
theorem call0 (he : Ent S add W m0) (hS' : 112 ≤ S) {lv : List Leaf} (hw : run code (jumpTable code) cuts 0 cutE = some lv) {lf : Leaf}
    (hlf : lf ∈ lv) {st1 : MachineState} (hh : lf.Holds (wenv 112 m0 [] [(reg m0 .rdi, 32)] m0 (Host.addrOf (k' + 32)).toBitVec) k' st1)
    (hs : SameOutside m0.dmem st1.data.dmem (InLim (wenv 112 m0 [] [(reg m0 .rdi, 32)] m0 (Host.addrOf (k' + 32)).toBitVec) [(0, 0, 112)]))
    (hk : Kept m0.dmem st1.data.dmem) (hoff : OffWs S m0 [] m0.dmem st1.data.dmem) : Call0 S add k' m0 st1 := by
  obtain rfl := Option.some.inj (w0.symm.trans hw)
  have hstk : StackAt S m0 m0 := fun p hp ↦ ProverX64V3Clmul.KeccakGkr.stackOk_mapped he.stack hp
  have hrsi := he.rsi
  have hpos := he.pos
  have hle := he.le
  -- The header's counts are 0.
  have l8 : (Sym.load 1 8 8).eval (wenv 112 m0 [] [(reg m0 .rdi, 32)] m0 (Host.addrOf (k' + 32)).toBitVec) = 0 :=
    load_word (v := 0) (by rw [Env.base_eq (n := 32) rfl]) he.mask
  have l24 : (Sym.load 1 24 8).eval (wenv 112 m0 [] [(reg m0 .rdi, 32)] m0 (Host.addrOf (k' + 32)).toBitVec) = 0 :=
    load_word (v := 0) (by rw [Env.base_eq (n := 32) rfl]) he.items
  obtain ⟨hhalf, hneed⟩ := need_empty (A := reg m0 .rsi) fun h0 ↦ by
    rw [h0] at hrsi
    have : 0 = add := hrsi
    omega
  have half : ∀ {x : Bool}, x = true → x = halfB ((Sym.load 1 8 8).eval (wenv 112 m0 [] [(reg m0 .rdi, 32)] m0 (Host.addrOf (k' + 32)).toBitVec))
      ((Sym.load 1 24 8).eval (wenv 112 m0 [] [(reg m0 .rdi, 32)] m0 (Host.addrOf (k' + 32)).toBitVec)) (reg m0 .rsi) → False := fun h1 h2 ↦ by
    rw [l8, l24, hhalf] at h2
    exact absurd (h2.symm.trans h1) (by decide)
  rcases List.mem_cons.mp hlf with rfl | hlf
  · -- The sum overflows: dead.
    have h1 : CmpOp.apply .addC .W64 ((Sym.load 1 24 8).eval (wenv 112 m0 [] [(reg m0 .rdi, 32)] m0 (Host.addrOf (k' + 32)).toBitVec))
      (reg m0 .rsi) = true := hh.2.1.1
    rw [l24, addC_of (by rw [hrsi]; exact Nat.lt_of_le_of_lt (Nat.zero_add _).le (by omega))] at h1
    exact absurd h1 (by decide)
  rcases List.mem_cons.mp hlf with rfl | hlf
  · exact (half hh.2.1.2.1 rfl).elim
  rcases List.mem_cons.mp hlf with rfl | hlf
  · exact (half hh.2.1.2.2.1 rfl).elim
  rcases List.mem_cons.mp hlf with rfl | hlf
  · exact (half hh.2.1.2.2.1 rfl).elim
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm, -, hpc1⟩ := hh
  have hf0 : Frm S 112 0 [] pu m0 st1.data := ⟨Fr.start (Ws := []) he.stack hS' (fun _ h ↦ nomatch h) he.df.df hm hs
    (by decide +kernel) rfl (by decide +kernel) rfl, fun p hp ↦ hk p (hstk p hp)⟩
  have hoff1 : ∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = m0.dmem.get? q := fun q hq ↦ hoff q hq fun _ h ↦ nomatch h
  have hdi : reg st1.data .rdi = fr 112 m0 + BitVec.ofNat 64 32 := (hm.regs .rdi (.ptr 0 32) (by decide +kernel)).trans (eval_ptr (sz := 120) rfl 32)
  have hsi : (reg st1.data .rsi).toNat = 40 := congrArg BitVec.toNat (hm.regs .rsi (.lit 40) (by decide +kernel))
  have hdx : (reg st1.data .rdx).toNat = add := by
    have h1 : reg st1.data .rdx = needB ((Sym.load 1 8 8).eval (wenv 112 m0 [] [(reg m0 .rdi, 32)] m0 (Host.addrOf (k' + 32)).toBitVec))
      ((Sym.load 1 24 8).eval (wenv 112 m0 [] [(reg m0 .rdi, 32)] m0 (Host.addrOf (k' + 32)).toBitVec)) (reg m0 .rsi) := hm.regs .rdx _ rfl
    rw [h1, l8, l24, hneed, hrsi]
  exact ⟨hf0, hpc1.1, hpc1.2, hoff1, hdi, hsi, hdx,
    (hm.regs .rbx (.ptr 1 0) (by decide +kernel)).trans ((eval_ptr (sz := 32) rfl 0).trans (BitVec.add_zero _)),
    (hm.regs .r12 (.load 1 8 8) (by decide +kernel)).trans l8, (hm.regs .r15 (.load 1 24 8) (by decide +kernel)).trans l24⟩

omit [Host] in
/-- The result's words are in the frame. -/
theorem out_noWrap (h0 : StackOk m0 S) (hS' : 112 ≤ S) : NoWrap (fr 112 m0 + BitVec.ofNat 64 32) 32 := by
  have h1 := fr_noWrap h0 hS'
  have h2 := fr_off h0 hS' (o := 32) (by decide)
  have h3 := fr_toNat h0 hS'
  unfold NoWrap at h1 ⊢
  omega

omit [Host] in
theorem out_in {q : BitVec 64} (hq : InRange (fr 112 m0 + BitVec.ofNat 64 32) 32 q) : ∃ o, 32 ≤ o ∧ o < 64 ∧ q = fr 112 m0 + BitVec.ofNat 64 o := by
  obtain ⟨i, hi, rfl⟩ := inRange_off hq
  exact ⟨32 + i, by omega, by omega, addr_add _ _ _⟩

/-- **The state after the call**, by what `fallible_with_capacity` did: it kept the registers and the bytes off its result and its stack, and made a new
table. -/
theorem Call0.after (he : Ent S add W m0) (h : Call0 S add k' m0 st) {S' : Nat} (hS2 : 112 + S' ≤ S) {st2 : MachineState}
    (hrsp : rspOf st2.data = rspOf st.data + 8#64) (hreg : ∀ r, calleeSaved r = true → reg st2.data r = reg st.data r) (hdf : st2.data.df = false)
    (hmap : StackAt S m0 st2.data)
    (hsame : ∀ q, AllocRd S (fun _ ↦ False) W m0 [] q → ¬ InRange (fr 112 m0 + BitVec.ofNat 64 32) 32 q → ¬ scratchRet st.data S' q →
      st2.data.dmem.get? q = st.data.dmem.get? q)
    (hbk : Fit add b) (htab : NewTab st2.data.dmem (fr 112 m0 + BitVec.ofNat 64 32) nb 40 b) (hne : nb ≠ 0) (htop : nb.toNat + nbN 40 b < 2 ^ 64)
    (hoff : ∀ q, InRange nb (nbN 40 b) q → ¬ AllocRd S (fun _ ↦ False) W m0 [] q) : At32 S add W m0 nb b st2.data := by
  have hS' : 112 ≤ S := by omega
  have hf0 := h.frm
  have hnw := out_noWrap he.stack hS'
  obtain ⟨wp, wm, wg, -, hal, hctrl⟩ := htab
  have hb2 := hbk.2.2
  have hcl := RawTable.capOf_lt (b - 1)
  -- The frame.
  have hf2 : Frm S 112 8 [] pu m0 st2.data := by
    refine hf0.call hrsp hdf hmap fun q hq i hi ↦ ?_
    obtain ⟨h1, h2⟩ := above (b := 64) (show aboveOk 64 112 [] pu = true from rfl) hq
    refine hsame _ (allocRd_stk (frame_scr he.stack hS' (by omega))) (fun h3 ↦ ?_) (hf0.miss he.stack hS2 (by omega) (by omega))
    rw [Sym.inRange_iff hnw, fr_off he.stack hS' (by omega), fr_off he.stack hS' (by omega)] at h3
    omega
  have a8 : fr 112 m0 + BitVec.ofNat 64 32 + 8#64 = fr 112 m0 + BitVec.ofNat 64 40 := addr_add _ 32 8
  have a16 : fr 112 m0 + BitVec.ofNat 64 32 + 16#64 = fr 112 m0 + BitVec.ofNat 64 48 := addr_add _ 32 16
  rw [a8, ← toNat_lt64 (n := b - 1) (by omega)] at wm
  rw [a16, ← toNat_lt64 (n := capOf (b - 1)) (by omega)] at wg
  have hdr : ∀ i < 32, st2.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) = m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) := fun i hi ↦ by
    have hq := he.wr _ (inRange_at he.noWrap hi)
    have hn := (he.own _ hq).2
    refine (hsame _ (.inr (.inl hq)) (fun h2 ↦ ?_) fun h2 ↦ hn (hf0.down he.stack hS2 h2)).trans (h.off _ hn)
    obtain ⟨o, ho, ho', e⟩ := out_in h2
    exact hn (e ▸ frame_scr he.stack hS' (by omega))
  exact ⟨((hf2.add wg).add wm).add wp, hbk, hal, hne, htop, hoff, hctrl,
    fun i hi ↦ hdr i hi, (hreg .rbx rfl).trans h.rbx, (hreg .r12 rfl).trans h.r12, (hreg .r15 rfl).trans h.r15⟩

/-- **The walk from the entry.** -/
theorem goReserve (hp : NativeRustcX64.Placed code k') (hpc' : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal.code k'')
    (hS : rt.budget + 176 ≤ S) (hstop : ∀ st, AllocAbort st → stop st) (he : Ent S add W m0) :
    AllocGo rt S tb (fun _ ↦ False) W m0 (fun _ _ ↦ True) stop (End add m0) 1 [] ⟨m0, Kraken.label! seedsRehashLabel⟩ := by
  have hS' : 112 ≤ S := by omega
  have hS2 : 112 + (rt.budget + 64) ≤ S := by omega
  have hstk : StackAt S m0 m0 := fun p hp ↦ ProverX64V3Clmul.KeccakGkr.stackOk_mapped he.stack hp
  have hpos := he.pos
  have hle := he.le
  have hw : Rng S m0 m0 (AllocRd S (fun _ ↦ False) W m0 []) (reg m0 .rdi, 32) :=
    (Rng.of (r := (reg m0 .rdi, 32)) (A := W) (Nat.succ_pos _) (fun i hi ↦ (he.own _ (he.wr _ (inRange_at he.noWrap hi))).1) he.noWrap he.wr
      fun q hq ↦ (he.own q hq).2).mono fun _ h ↦ .inr (.inl h)
  refine goWalk (st := ⟨m0, Kraken.label! seedsRehashLabel⟩) (F := 112) (Ws := []) (Rs := [(reg m0 .rdi, 32)]) (j := 32) hp w0 he.stack hS' hstk
    (fun _ h ↦ nomatch h) (fun r hr ↦ by rw [List.mem_singleton] at hr; rw [hr]; exact hw) .nil (fun _ h ↦ nomatch h)
    (hp.label (j := 0) rfl) (by decide +kernel) rfl ⟨rfl, rfl, trivial⟩ ⟨?_, (BitVec.add_zero _).symm, trivial⟩ trivial (fun _ h ↦ nomatch h)
    trivial trivial [(0, 0, 112)] (b := 112) (by decide +kernel) rfl (by decide) fun lf hlf st1 hh hk hs hoff ↦ ?_
  · show rspOf m0 = _
    exact ((eval_ptr (sz := 120) rfl 112).trans (BitVec.sub_add_cancel _ _)).symm
  have hc := call0 he hS' w0 hlf hh hs hk hoff
  have hf0 := hc.frm
  have hdi := hc.rdi
  have hsi := hc.rsi
  have hdx := hc.rdx
  have hnw := out_noWrap he.stack hS'
  have hsk := stackOk_down he.stack hf0.stk hf0.rsp0 hS2
  -- The call.
  refine AllocFn.call (k₂ := 0) (k := 1) (S' := rt.budget + 64) (R' := fun _ ↦ False) (W' := InRange (fr 112 m0 + BitVec.ofNat 64 32) 32)
    (cs := []) (rest := []) (capFn hpc' (Nat.le_refl _) hstop) hc.pc ⟨hsk, (by call_rule hf0.fm.df), fun l hl hne ↦ ?_, hdi ▸ hnw,
      fun q hq ↦ hdi ▸ hq, fun q hq ↦ ?_, by omega, by omega, by omega, rfl⟩
    ⟨fun _ h ↦ h.elim, fun q hq ↦ ?_, fun q hq ↦ hf0.down he.stack hS2 hq⟩ (fun q ⟨_, h, _⟩ ↦ nomatch h) fun cs' st2 hpc2 hrsp hreg hQ hfr ↦ ?_
  · obtain ⟨h1, h2, h3⟩ := he.got l hl hne
    exact ⟨h1.of_agree fun i hi ↦ hc.off _ (h3 _ (inRange_at h2 hi)), h2, fun q hq h4 ↦ h3 q hq (hf0.down he.stack hS2 h4)⟩
  · obtain ⟨o, ho, ho', rfl⟩ := out_in hq
    exact ⟨hf0.stk _ (frame_scr he.stack hS' (by omega)), hf0.miss he.stack hS2 (by omega) (by omega)⟩
  · obtain ⟨o, ho, ho', rfl⟩ := out_in hq
    exact .inr (.inl (frame_scr he.stack hS' (by omega)))
  -- The new table.
  obtain ⟨hdf, nb, b, rfl, hbk, htab, hblk⟩ := hQ
  rw [hsi] at htab hblk hfr ⊢
  rw [hdx] at hbk
  rw [hdi] at htab
  obtain ⟨hne, -, -, -, htop⟩ := hblk _ (List.mem_singleton_self _)
  have hb2 := hbk.2.2
  obtain ⟨⟨e, he1, he2, -⟩, hcap, -⟩ := hbk
  exact at32 hp he hS' (b := b) (hc.after he hS2 hrsp hreg hdf (fun p hp ↦ hfr.mapped p (allocRd_stk hp) (hf0.stk p hp)) hfr.same
    ⟨⟨e, he1, he2⟩, hcap, by omega⟩ htab hne htop fun q hq ↦ hfr.off q ⟨_, List.mem_singleton_self _, hq⟩) (hpc2.trans hc.ret)

omit [Host] in
/-- A table without a block holds nothing. -/
theorem map_empty {t : RawTable Nat Cell} {mp : Nat → Option Cell} (h : t.Rep foldHash mp) (h0 : t.mask = 0) : mp = fun _ ↦ none :=
  funext fun x ↦ by
    cases hx : mp x with
    | none => rfl
    | some v =>
      obtain ⟨_, -, j, -, hf, -⟩ := h.reach x v hx
      rw [h0, Nat.and_zero] at hf
      unfold RawTable.Full at hf
      rw [(h.empty h0).2.2 0 (by decide)] at hf
      exact absurd hf (by decide)

/-- **`SeedsReserveSpec`**, on the C library's contracts. -/
theorem seedsReserve_spec (hp : NativeRustcX64.Placed code k') (hpc' : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal.code k'')
    (L : LoneLib rt tb) (hS : rt.budget + 176 ≤ S) : SeedsReserveSpec rt S := by
  intro add σ ctrl t mp hm0 hpos hle m h
  have h0 := h.lone (R := fun _ ↦ False) h.2.2.2.2.2.2.2.2.2.2 fun _ h ↦ h.elim
  have hnil : block 40 ctrl t.mask = [] := by rw [block, ite_eq_left hm0]
  have hrep := h.2.2.2.1
  have hi0 := (hrep.empty hm0).1
  have he : Ent S add (InRange (reg m .rdi) 32) m :=
    { stack := h0.rt.1
      df := h.1
      got := h0.seen
      own := fun q hq ↦ ⟨(h0.use q (.inr hq)).1, h.hdr_off hq⟩
      noWrap := h.2.2.2.2.2.2.1.1 _ List.mem_cons_self
      wr := fun _ h ↦ h
      mask := hm0 ▸ h.2.2.1.mask
      items := hi0 ▸ h.2.2.1.items
      rsi := h.2.2.2.2.2.2.2.2.2.1
      pos := hpos
      le := hle }
  have hgo := goReserve (rt := rt) (tb := tb) (stop := AllocAbort) hp hpc' hS (fun _ h ↦ h) he
  rw [← hnil] at hgo
  refine (AllocGo.lone L h0 _ _ σ ⟨m, _⟩ h0.start hgo).monoR fun st' h' ↦ h'.symm.imp_left ?_
  rintro ⟨σ', bs, hl, h1, h2, h3, hd, hret, p, n, rfl, ⟨⟨e, hn, he2⟩, hcap, -⟩, hT⟩
  have h4 : 2 ^ 2 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he2
  have hn1 : n - 1 + 1 = n := by omega
  -- The new table, empty.
  let t' : RawTable Nat Cell := { t with mask := n - 1, items := 0, growth := capOf (n - 1), ctrl := fun _ ↦ ctrlEmpty }
  have hbl : [(p, nbN 40 n)] = block 40 (p + BitVec.ofNat 64 (ctrlOff 40 n)) t'.mask := by
    rw [block, ite_eq_right (show ¬ n - 1 = 0 by omega), show t'.mask + 1 = n from hn1, BitVec.add_sub_cancel]
    unfold nbN
    rw [show ctrlOff 40 n + t'.mask + 1 + 16 = ctrlOff 40 n + n + 16 by show ctrlOff 40 n + (n - 1) + 1 + 16 = _; omega]
  rw [hbl] at hl
  have hbt := hl.body.at_.2.1.2.2 (p, nbN 40 n) (hl.body.mem_live (hbl ▸ List.mem_singleton_self _))
  have htop : p.toNat + nbN 40 n < 2 ^ 64 := hbt.2.2.2.2.2
  refine ⟨h1, h2, h.post h0 hl hret h3 hd (show n - 1 ≠ 0 by omega) ⟨hT.ptr, hT.mask, hT.growth, hT.items, ?_, fun j hj ↦ ?_, fun j _ hf ↦ ?_⟩ ?_ hcap,
    hl.body.hole⟩
  · have := hT.align
    unfold nbN at htop
    rw [toNat_add_of_lt (by omega)]
    unfold ctrlOff
    omega
  · have hj : j < n - 1 + 16 := hj
    rw [addr_add]
    exact hT.ctrl j (by omega)
  · exact absurd (show ctrlEmpty.toNat < 0x80 from hf) (by decide)
  · rw [map_empty hrep hm0]
    exact RawTable.rep_fresh (t := t') ⟨e, hn1.trans hn⟩ (.inr (show 3 ≤ n - 1 by omega)) rfl rfl fun _ _ ↦ rfl

#guard_axioms seedsReserve_spec

end

end

end ProverX64V3Clmul.Execute.SegRun.Args.Seeds
