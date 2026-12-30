module

public import ProverX64V3Clmul.Ntt.Rebuild.Kit
import ProverAsm.Heavy

/-!
# `Rebuild::run`'s closure: the borrow

- `linesV_eval`, `cRoomV_eval`: the lines that a claim needs, and the tests on them, as numbers.
- `alive_run`: from `register`'s return to the borrow. The state byte is set to 0.
- `take_run`: from the borrow to the lines ready, to the resize, or to the call of `do_reserve_and_handle`.
-/

namespace ProverX64V3Clmul.Ntt.Rebuild

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverX64V3Clmul.Ntt.GatheredRun (regsOk toRun reserveSym keep_byte scratchF_congr lines_words reserve_at Bare
  lineTok_pos lineTok_zero live_apart wf3 apart_of)
open ProverX64V3Clmul.Ntt.Deep
open ProverAsm.Model.Ntt (Plan)
open ProverX64V3Clmul.Ntt.RunClosure02 (code)

set_option Elab.async false

@[expose] public section

/-- **At the call of `do_reserve_and_handle`**: `line` has fewer lines than the claim needs. -/
structure AtReserve [Host] (k : Nat) (x : RbArgs) (m0 : MachineData) (cell : BitVec 64) (line : BitVec 64 × Nat)
    (len : Nat) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! reserveSym
  ret : retOf st.data = Host.addrOf (k + 637)
  rsp : rspOf st.data = fr m0 0
  df : st.data.df = false
  frame : Frame (capW x m0 cell) m0 st.data.dmem
  scr : ScratchF st.data.dmem cell line (2 ^ 64 - 1) len
  short : 8 * len < x.words
  few : line.2 < x.need
  rdi : reg st.data .rdi = cell + 8#64
  rsi : reg st.data .rsi = BitVec.ofNat 64 len
  rdx : reg st.data .rdx = BitVec.ofNat 64 (x.need - len)
  rcx : reg st.data .rcx = 64#64
  r8 : reg st.data .r8 = 64#64
  r14 : reg st.data .r14 = BitVec.ofNat 64 (x.need - len)
  r13 : reg st.data .r13 = BitVec.ofNat 64 x.need
  r15 : reg st.data .r15 = BitVec.ofNat 64 len
  task : Task x (reg st.data)

end

public section

/-! ## The numbers of the lines -/

section
variable [Kraken.Labels] {env : Env} {n len cap : Nat}

/-- `a` and `b` as numbers. -/
theorem cMoreV_eval {a b : Sym} {m n : Nat} (ha : a.eval env = BitVec.ofNat 64 m) (hb : b.eval env = BitVec.ofNat 64 n)
    (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) : (cMoreV a b).eval env = decide (n < m) := by
  have e1 := toNat_ofNat_lt hm
  have e2 := toNat_ofNat_lt hn
  show ((!(low .W64 (a.eval env)).ult (low .W64 (b.eval env))) &&
    !(low .W64 (a.eval env) == low .W64 (b.eval env))) = _
  rw [low_W64, low_W64, ha, hb]
  have h1 : (BitVec.ofNat 64 m).ult (BitVec.ofNat 64 n) = decide (m < n) := by
    show decide ((BitVec.ofNat 64 m).toNat < (BitVec.ofNat 64 n).toNat) = _
    rw [e1, e2]
  have h2 : (BitVec.ofNat 64 m == BitVec.ofNat 64 n) = decide (m = n) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    refine ⟨fun e => ?_, fun e => by rw [e]⟩
    have := congrArg BitVec.toNat e
    rwa [e1, e2] at this
  rw [h1, h2, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

/-- The words of `n` rows, and the lines. -/
theorem needV_eval (hb : env.regs .rbp = BitVec.ofNat 64 n) : needV.eval env = BitVec.ofNat 64 (n * 128) := by
  show BinOp.apply .shl .W64 (env.regs .rbp) (BitVec.ofNat 64 7) = _
  rw [hb]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 7) = 7 by decide, BitVec.shiftLeft_eq_mul_twoPow]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (BitVec.twoPow 64 7).toNat = 128 by decide,
    Nat.mod_mul_mod]

theorem linesV_eval (hb : env.regs .rbp = BitVec.ofNat 64 n) (hn : n * 128 < 2 ^ 64) :
    linesV.eval env = BitVec.ofNat 64 (n * 16) := by
  show BinOp.apply .shr .W64 (needV.eval env) (BitVec.ofNat 64 3) = _
  rw [needV_eval hb]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 by decide]
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 64 (n * 128) >>> 3).toNat = _
  rw [BitVec.toNat_ushiftRight, toNat_ofNat_lt hn, Nat.shiftRight_eq_div_pow, toNat_ofNat_lt (by omega)]
  omega

theorem len8V_eval (hl : env.load 1 24 8 = BitVec.ofNat 64 len) : len8V.eval env = BitVec.ofNat 64 (8 * len) := by
  show BinOp.apply .mul .W64 (env.load 1 24 8) (BitVec.ofNat 64 8) = _
  rw [hl, ProverX64V3Clmul.Trace.mul_apply, Nat.mul_comm]

theorem addV_eval (hb : env.regs .rbp = BitVec.ofNat 64 n) (hn : n * 128 < 2 ^ 64)
    (hl : env.load 1 24 8 = BitVec.ofNat 64 len) (hle : len ≤ n * 16) :
    addV.eval env = BitVec.ofNat 64 (n * 16 - len) := by
  show BinOp.apply .sub .W64 (linesV.eval env) (env.load 1 24 8) = _
  rw [linesV_eval hb hn, hl, ProverX64V3Clmul.Ntt.HandOver.sub_ofNat hle (by omega)]

theorem cEnoughV_eval (hb : env.regs .rbp = BitVec.ofNat 64 n) (hn : n * 128 < 2 ^ 64)
    (hl : env.load 1 24 8 = BitVec.ofNat 64 len) (hlen : 8 * len < 2 ^ 64) :
    cEnoughV.eval env = decide (n * 128 ≤ 8 * len) := by
  show (!((low .W64 (len8V.eval env)).ult (low .W64 (needV.eval env)))) = _
  rw [low_W64, low_W64, len8V_eval hl, needV_eval hb]
  show (!decide ((BitVec.ofNat 64 (8 * len)).toNat < (BitVec.ofNat 64 (n * 128)).toNat)) = _
  rw [toNat_ofNat_lt hlen, toNat_ofNat_lt hn, ← decide_not]
  exact decide_eq_decide.mpr Nat.not_lt

/-- 80 has no run while the lines hold fewer than the words. -/
theorem cNoneV_eval (hb : env.regs .rbp = BitVec.ofNat 64 n) (hn : n * 128 < 2 ^ 64)
    (hl : env.load 1 24 8 = BitVec.ofNat 64 len) (hlt : 8 * len < n * 128) : cNoneV.eval env = false := by
  show ((low .W64 (linesV.eval env)).ult (low .W64 (env.load 1 24 8)) ||
    (low .W64 (linesV.eval env) == low .W64 (env.load 1 24 8))) = false
  rw [low_W64, low_W64, linesV_eval hb hn, hl, Bool.or_eq_false_iff]
  have e1 := toNat_ofNat_lt (n := n * 16) (by omega)
  have e2 := toNat_ofNat_lt (n := len) (by omega)
  refine ⟨?_, beq_eq_false_iff_ne.mpr fun e => ?_⟩
  · show decide ((BitVec.ofNat 64 (n * 16)).toNat < (BitVec.ofNat 64 len).toNat) = false
    rw [e1, e2]
    exact decide_eq_false (by omega)
  · have := congrArg BitVec.toNat e
    rw [e1, e2] at this
    omega

/-- The call of `do_reserve_and_handle`: the capacity is below the lines. -/
theorem cRoomV_eval (hb : env.regs .rbp = BitVec.ofNat 64 n) (hn : n * 128 < 2 ^ 64)
    (hl : env.load 1 24 8 = BitVec.ofNat 64 len) (hc : env.load 1 8 8 = BitVec.ofNat 64 cap) (hcap : cap < 2 ^ 64)
    (hle : len ≤ cap) (hlt : 8 * len < n * 128) : cRoomV.eval env = decide (cap < n * 16) := by
  have ea := addV_eval hb hn hl (by omega)
  have ef : freeV.eval env = BitVec.ofNat 64 (cap - len) := by
    show BinOp.apply .sub .W64 (env.load 1 8 8) (env.load 1 24 8) = _
    rw [hc, hl, ProverX64V3Clmul.Ntt.HandOver.sub_ofNat hle hcap]
  refine (cMoreV_eval ea ef (by omega) (by omega)).trans (decide_eq_decide.mpr ?_)
  omega

end

section
variable [Host] {D : Disp} {x : RbArgs} {k ka kf kr kl N0 : Nat} {c : Claim} {m0 : MachineData} {γ : Ghost}
  {d : DataMem} {st s : MachineState} {e : Nat} {line : BitVec 64 × Nat} {len : Nat} {sv : Reg64 → BitVec 64}
  {nc q : BitVec 64}

omit [Host] in
/-- The registers of a claim at a leaf of a walk that keeps them. -/
theorem Task.leaf [Kraken.Labels] {env : Env} {S : SState} {m m1 : MachineData} (h : Task x (reg m))
    (hm : Match env S m1) (he : ∀ r, env.regs r = reg m r) {rs : List (Reg64 × Sym)} (hr : regsOk rs S = true)
    (hs : ∀ w ∈ keepRs, w ∈ rs) : Task x (reg m1) := by
  have g : ∀ r, (r, Sym.reg r) ∈ keepRs → reg m1 r = reg m r := fun r hin =>
    (regs_get hm hr (hs _ hin)).trans (he r)
  exact ⟨(g .rbx (by simp [keepRs])).trans h.rbx, (g .rbp (by simp [keepRs])).trans h.rbp⟩

omit [Host] in
theorem RbArgs.Shape.rows_eq (h : x.Shape) : x.rows * 2 ^ x.ls = 2 ^ (x.p.logD - x.p.start) := by
  have h1 := h.start
  have h2 := h.deep
  rw [RbArgs.rows, RbArgs.g, RbArgs.ls, Plan.logSub, ← Nat.pow_add]
  congr 1
  omega

omit [Host] in
/-- The rows of a sub-block are whole batches of 8. -/
theorem RbArgs.Shape.sub_dvd (h : x.Shape) : 8 * (2 ^ x.ls / 8) = 2 ^ x.ls :=
  Nat.mul_div_cancel' (Nat.pow_dvd_pow 2 h.sub8 : 2 ^ 3 ∣ 2 ^ x.ls)

omit [Host] in
theorem RbArgs.Shape.n_ge (h : x.Shape) : 8 ≤ x.n := by
  have := h.pos
  have := h.n8
  omega

omit [Host] in
theorem RbArgs.Shape.rows_pos (_ : x.Shape) : 0 < x.rows := Nat.two_pow_pos _

omit [Host] in
theorem RbArgs.Shape.words_le (h : x.Shape) : x.words ≤ 2 ^ 62 := by
  have h1 : 2 ^ (x.p.logD - x.p.start) ≤ 2 ^ x.p.logD := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have h2 : 8 ≤ 2 ^ x.ls := Nat.pow_le_pow_right (n := 2) (by decide) h.sub8
  have h3 := Nat.mul_le_mul_left x.rows h2
  have h4 := Nat.mul_le_mul h.n_ge (Nat.le_trans (Nat.le_trans h3 (Nat.le_of_eq h.rows_eq)) h1)
  have h5 := h.fits
  unfold RbArgs.words
  omega

omit [Host] in
theorem RbArgs.Shape.words_pos (h : x.Shape) : 0 < x.words := Nat.mul_pos h.rows_pos (by decide)

/-- **From `register`'s return to the borrow**: the state byte is set to 0. -/
theorem alive_run (C : Cx D x k ka kf kr kl N0 c m0 γ st.data.dmem) (hpc : st.pc = Host.addrOf (k + 619))
    (hrsp : rspOf st.data = fr m0 8) (h14 : reg st.data .r14 = cellOf D c)
    (hline : ScratchAt st.data.dmem (cellOf D c) line) :
    Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe) (fun s => s.pc = Host.addrOf (k + 34) ∧
      rspOf s.data = fr m0 8 ∧ reg s.data .r14 = cellOf D c ∧ s.data.df = st.data.df ∧
      (∀ r ∈ [Reg64.rbp], reg s.data r = reg st.data r) ∧ Kept st.data.dmem s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem (InRange (cellOf D c) scratchCellBytes) ∧
      ScratchAt s.data.dmem (cellOf D c) line) st := by
  have hwf := C.wf2 0
  have hb1 : (wenv st.data [(fr m0 0, 328), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0).regions[1]? =
      some (cellOf D c, scratchCellBytes) := rfl
  have hm : Match (wenv st.data [(fr m0 0, 328), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0) sA st.data :=
    match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨hrsp.trans (fr_add m0 0 8).symm, h14.trans (ofInt_zero _), trivial⟩ trivial
      trivial trivial
  have lb : (wenv st.data [(fr m0 0, 328), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0).load 1 0 8 =
      BitVec.ofNat 64 0 := ProverX64V3Clmul.Trace.eval_load (by
    show WordAt st.data.dmem (cellOf D c + BitVec.ofNat 64 0) 8 0
    rw [BitVec.add_zero]
    exact hline.1)
  obtain ⟨S0, hw, g1, g2, g3, g4⟩ := wA_ok
  refine go C.at_.code hw hwf ⟨trivial, trivial, trivial⟩ (fun p hp q hq => rd_wr (C.rd2 p hp q hq))
    (fun r p hp _ q hq => C.rd2 p (List.mem_of_getElem? hp) q hq) hpc hm ⟨?_, ?_, trivial⟩
  · rintro s ⟨hm', -, hpc'⟩
    have hk : Kept st.data.dmem s.data.dmem := hm'.kept_ro hwf
    have hs : SameOutside st.data.dmem s.data.dmem (InRange (cellOf D c) scratchCellBytes) := fun q hq => by
      refine ProverX64V3Clmul.Trace.get?_of_unwritten hm' hwf g2 fun r hr b sz hb hin => hq ?_
      obtain rfl := List.mem_singleton.mp hr
      rw [hb1] at hb
      cases hb
      exact hin
    refine .done _ ⟨hpc', (regs_get hm' g1 List.mem_cons_self).trans (fr_add m0 0 8), (regs_get hm' g1 (r := .r14)
      (v := .ptr 1 0) (by simp)).trans (ofInt_zero _).symm, hm'.df, fun r hr => ?_, hk, hs,
      ProverX64V3Clmul.Ntt.Transpose.ScratchAt.setAlive hline hk (fun q hq => ?_) ?_⟩
    · rw [List.mem_singleton.mp hr]
      exact regs_get hm' g1 (r := .rbp) (v := .reg .rbp) (by simp)
    · by_cases hin : InRange (cellOf D c) scratchCellBytes q
      · rw [← BarFix.at_off (cellOf D c) q]
        refine keep_byte hm' hb1 g3 hin ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro ab rfl
        simp only
        intro h
        refine hq ?_
        show q = cellOf D c + 32#64
        rw [← BarFix.at_off (cellOf D c) q, show (q - cellOf D c).toNat = 32 by omega]
      · exact hs q hin
    · have e := hm'.mem 1 _ scratchCellBytes hb1 32 (by decide)
      unfold memByte at e
      rw [show findWrite 1 32 S0.mem = some (.lit 0, 0) from
        ProverX64V3Clmul.Runtime.wroteAt_get g4 0 (by decide)] at e
      refine e.trans ?_
      show some (Sym.byteOf (BitVec.ofNat 64 0) 0) = some 0
      decide
  · -- the cell in use: its borrow flag is not 0
    rintro s ⟨-, ⟨hc1, -⟩, -⟩
    exfalso
    simp only [SBool.eval, Sym.eval] at hc1
    rw [lb] at hc1
    exact absurd hc1 (by decide)

/-- **From the borrow** to the lines ready, or to the call of `do_reserve_and_handle`. -/
theorem take_run (C : Cx D x k ka kf kr kl N0 c m0 γ st.data.dmem) (hpc : st.pc = Host.addrOf (k + 34))
    (hrsp : rspOf st.data = fr m0 8) (h14 : reg st.data .r14 = cellOf D c) (hdf : st.data.df = false)
    (hbp : reg st.data .rbp = BitVec.ofNat 64 x.rows) (hF : Frame (headW x m0) m0 st.data.dmem)
    (hline : ScratchAt st.data.dmem (cellOf D c) line) :
    Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe) (fun s => Kept st.data.dmem s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem
        (fun q => InRange (fr m0 0) 328 q ∨ InRange (cellOf D c) scratchCellBytes q) ∧
      ∃ len, Ready k x m0 (cellOf D c) line len s ∨ AtReserve k x m0 (cellOf D c) line len s) st := by
  obtain ⟨len, hS⟩ := ScratchF.of_scratchAt hline
  obtain ⟨E, hE⟩ : ∃ E, E = wenv st.data [(fr m0 0, 328), (cellOf D c, scratchCellBytes)] [] (fun _ => 0)
    (Host.addrOf (k + 637)).toBitVec := ⟨_, rfl⟩
  have hwf : E.WFRo := hE ▸ C.wf2 _
  have hb0 : E.regions[0]? = some (fr m0 0, 328) := by rw [hE]; rfl
  have hb1 : E.regions[1]? = some (cellOf D c, scratchCellBytes) := by rw [hE]; rfl
  have hE0 : E.mem0 = st.data.dmem := by rw [hE]; rfl
  have hn : x.rows * 128 < 2 ^ 64 := Nat.lt_of_le_of_lt (C.at_.shape.words_le) (by decide)
  have hb : E.regs .rbp = BitVec.ofNat 64 x.rows := by rw [hE]; exact hbp
  have hl : E.load 1 24 8 = BitVec.ofNat 64 len := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load hS.2.2.2.1.1
  have hc : E.load 1 8 8 = BitVec.ofNat 64 line.2 := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load hS.2.1
  have hcell : (Sym.ptr 1 0).eval E = cellOf D c := by
    rw [hE]
    exact (ofInt_zero _).symm
  have hle : len ≤ line.2 := hS.2.2.2.1.2
  have hnw : line.1.toNat + 64 * line.2 ≤ 2 ^ 64 := hS.2.2.2.2.2.2.1
  have hcap : line.2 < 2 ^ 64 := by omega
  have hlen : 8 * len < 2 ^ 64 := by omega
  have hw : x.words = x.rows * 128 := rfl
  have hnd : x.need = x.rows * 16 := rfl
  have hm : Match E sB st.data := by
    rw [hE]
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨hrsp.trans (fr_add m0 0 8).symm, h14.trans (ofInt_zero _), trivial⟩
      trivial trivial trivial
  have hcf := cEnoughV_eval hb hn hl hlen
  -- what a leaf leaves in memory
  have mem : ∀ {S : SState} {s : MachineState}, Match E S s.data → takenOk S = true →
      Kept st.data.dmem s.data.dmem ∧ SameOutside st.data.dmem s.data.dmem (fun q => InRange (fr m0 0) 328 q ∨
        InRange (cellOf D c) scratchCellBytes q) ∧ Frame (capW x m0 (cellOf D c)) m0 s.data.dmem ∧
        ScratchF s.data.dmem (cellOf D c) line (2 ^ 64 - 1) len := by
    intro S s hm' ok
    simp only [takenOk, Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩ := ok
    have hk : Kept st.data.dmem s.data.dmem := by
      have h := hm'.kept_ro hwf
      rwa [hE0] at h
    have keep : ∀ o, 8 ≤ o → o < 328 → (o < 16 ∨ 24 ≤ o) →
        s.data.dmem.get? (fr m0 o) = st.data.dmem.get? (fr m0 o) := fun o h1 h2 h3 => by
      have h := keep_byte hm' hb0 o3 h2 fun ab hab => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
        rcases hab with rfl | rfl <;> simp only <;> omega
      rwa [fr_add, Nat.zero_add, hE0] at h
    refine ⟨hk, fun q hq => ?_, ⟨fun w hw => ?_, fun j hj => ?_⟩, ?_⟩
    · have h := ProverX64V3Clmul.Trace.get?_of_unwritten (q := q) hm' hwf o2 fun r hr b sz hb hin => hq ?_
      · rwa [hE0] at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [hb0] at hb
          cases hb
          exact .inl hin
        · rw [hb1] at hb
          cases hb
          exact .inr hin
    · rcases List.mem_cons.mp hw with rfl | hw
      · have h := ProverX64V3Clmul.Trace.wordAt_of_bytesAt
          (hm'.bytesAt_write hb0 (o := 16) (by decide) (ProverX64V3Clmul.Runtime.wroteAt_get o1))
        rwa [fr_add, Nat.zero_add, hcell] at h
      · refine (hF.words w hw).of_agree fun j hj => ?_
        have hat : 24 ≤ w.1 ∧ w.1 + 8 ≤ 320 := by
          simp only [headW, proW, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp
        rw [fr_add]
        exact keep _ (by omega) (by omega) (by omega)
    · have h := keep (320 + j) (by omega) (by omega) (by omega)
      rw [← fr_add, fr_top] at h
      exact h.trans (hF.ret j hj)
    · refine hS.setFlag hk (R := fun q => s.data.dmem.get? q ≠ st.data.dmem.get? q)
        (fun q hq => Classical.not_not.mp hq) (fun j h8 hj hne => hne ?_)
        (ProverX64V3Clmul.Ntt.Transpose.wordAt_m1 (hm'.bytesAt_write hb1 (o := 0) (by decide)
          (ProverX64V3Clmul.Runtime.wroteAt_get o5)))
      have h := keep_byte hm' hb1 o4 hj (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro ab rfl
        simp only
        omega)
      rwa [hE0] at h
  have task : ∀ {S : SState} {s : MachineState} {rs : List (Reg64 × Sym)}, Match E S s.data →
      regsOk rs S = true → (.rbx, needV) ∈ rs → (.rbp, .reg .rbp) ∈ rs → Task x (reg s.data) :=
    fun hm' hr h1 h2 => ⟨(regs_get hm' hr h1).trans (needV_eval hb), (regs_get hm' hr h2).trans hb⟩
  have rsp8 : (Sym.ptr 0 8).eval E = fr m0 8 := by
    rw [hE]
    exact fr_add m0 0 8
  have rsp0 : (Sym.ptr 0 0).eval E = fr m0 0 := by
    rw [hE]
    exact (ofInt_zero _).symm
  have cell8 : (Sym.ptr 1 8).eval E = cellOf D c + 8#64 := by
    rw [hE]
    rfl
  obtain ⟨S0, S1, S2, S3, hw', ⟨f1, f2⟩, ⟨r1, r2⟩, p1, p2⟩ := wB_ok
  subst hE
  refine go C.at_.code hw' hwf ⟨trivial, trivial, rfl, trivial, trivial⟩ (fun p hp q hq => rd_wr (C.rd2 p hp q hq))
    (fun r p hp _ q hq => C.rd2 p (List.mem_of_getElem? hp) q hq) hpc hm ⟨?_, ?_, ?_, ?_, trivial⟩
  · -- lines enough
    rintro s ⟨hm', ⟨h1, -⟩, hpc'⟩
    obtain ⟨a1, a2, a3, a4⟩ := mem hm' f1
    rw [hcf] at h1
    exact .done _ ⟨a1, a2, len, .inl ⟨(regs_get hm' f2 (r := .rsp) (v := .ptr 0 8) (by simp)).trans rsp8,
      hm'.df.trans hdf, a3, a4, task hm' f2 (by simp) (by simp),
      .inl ⟨hpc', of_decide_eq_true h1, (regs_get hm' f2 (r := .r13) (v := len8V) (by simp)).trans (len8V_eval hl),
        (regs_get hm' f2 (r := .r14) (v := .ptr 1 0) (by simp)).trans hcell⟩⟩⟩
  · -- no line to add
    rintro s ⟨-, ⟨h1, h2, -⟩, -⟩
    exfalso
    rw [hcf] at h2
    have h2 := of_decide_eq_false h2
    rw [cNoneV_eval hb hn hl (by omega)] at h1
    exact Bool.false_ne_true h1
  · -- the call
    rintro s ⟨hm', ⟨h1, -, h2, -⟩, hpc'⟩
    obtain ⟨a1, a2, a3, a4⟩ := mem hm' r1
    rw [hcf] at h2
    have h2 := of_decide_eq_false h2
    rw [cRoomV_eval hb hn hl hc hcap hle (by omega)] at h1
    have h1 := of_decide_eq_true h1
    have hadd := addV_eval hb hn hl (by omega)
    exact .done _ ⟨a1, a2, len, .inr ⟨hpc'.1, hpc'.2,
      (regs_get hm' r2 (r := .rsp) (v := .ptr 0 0) (by simp)).trans rsp0, hm'.df.trans hdf, a3, a4,
      by omega, h1, (regs_get hm' r2 (r := .rdi) (v := .ptr 1 8) (by simp)).trans cell8,
      (regs_get hm' r2 (r := .rsi) (v := lenV) (by simp)).trans hl,
      (regs_get hm' r2 (r := .rdx) (v := addV) (by simp)).trans hadd,
      regs_get hm' r2 (r := .rcx) (v := .lit 64) (by simp), regs_get hm' r2 (r := .r8) (v := .lit 64) (by simp),
      (regs_get hm' r2 (r := .r14) (v := addV) (by simp)).trans hadd,
      (regs_get hm' r2 (r := .r13) (v := linesV) (by simp)).trans (linesV_eval hb hn),
      (regs_get hm' r2 (r := .r15) (v := lenV) (by simp)).trans hl, task hm' r2 (by simp) (by simp)⟩⟩
  · -- the resize
    rintro s ⟨hm', ⟨h1, -, h2, -⟩, hpc'⟩
    obtain ⟨a1, a2, a3, a4⟩ := mem hm' p1
    rw [hcf] at h2
    have h2 := of_decide_eq_false h2
    rw [cRoomV_eval hb hn hl hc hcap hle (by omega)] at h1
    have h1 := of_decide_eq_false h1
    exact .done _ ⟨a1, a2, len, .inl ⟨(regs_get hm' p2 (r := .rsp) (v := .ptr 0 8) (by simp)).trans rsp8,
      hm'.df.trans hdf, a3, a4, task hm' p2 (by simp) (by simp),
      .inr ⟨.inr ⟨hpc', (regs_get hm' p2 (r := .rcx) (v := .ptr 1 0) (by simp)).trans hcell,
          (regs_get hm' p2 (r := .r12) (v := lenV) (by simp)).trans hl⟩, by omega, by omega,
        (regs_get hm' p2 (r := .r14) (v := addV) (by simp)).trans (addV_eval hb hn hl (by omega)),
        (regs_get hm' p2 (r := .r13) (v := linesV) (by simp)).trans (linesV_eval hb hn),
        (regs_get hm' p2 (r := .r15) (v := lenV) (by simp)).trans hl⟩⟩⟩

end

end

#guard_axioms alive_run
#guard_axioms take_run

end ProverX64V3Clmul.Ntt.Rebuild
