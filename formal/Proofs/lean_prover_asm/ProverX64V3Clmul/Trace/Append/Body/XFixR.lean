module

public import ProverX64V3Clmul.Trace.Append.Body.XFix
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.XFix

/-!
# The end of the `XOR` table's dispatch, with R14 (x86-64)

`XFix`'s walks (`wXr95` to `wXr187`) again, with what they say of R14: `.LBB507_95` and `.LBB507_187` load it from the frame's
word at `F + 88`, the parts' array `pp`, and the other blocks keep it. `xr_run` is `xf_run` with R14 `pp` at the end (`XREnd`);
the `MUL` table's tasks' loop reads its first part's entry from it.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

section
variable [Host]

/-- `XJ98` with R14 `pp`. -/
def XR98 (k : Nat) (F sf ptr it : BitVec 64) (E start Cn : Nat) (d0 : DataMem) (pp : BitVec 64) (st : MachineState) : Prop :=
  XJ98 k F sf ptr it E start Cn d0 st ∧ reg st.data .r14 = pp

/-- `XJ100` with R14 `pp`. -/
def XR100 (k : Nat) (F sf ptr it : BitVec 64) (E start Cn : Nat) (d0 : DataMem) (pp : BitVec 64) (c : Nat)
    (st : MachineState) : Prop :=
  XJ100 k F sf ptr it E start Cn d0 c st ∧ reg st.data .r14 = pp

/-- `XJ101` with R14 `pp`. -/
def XR101 (k : Nat) (F sf ptr it : BitVec 64) (E start Cn : Nat) (d0 : DataMem) (pp : BitVec 64) (st : MachineState) : Prop :=
  XJ101 k F sf ptr it E start Cn d0 st ∧ reg st.data .r14 = pp

/-- `XJEnd` with R14 `pp`. -/
def XREnd (k : Nat) (F sf ptr it : BitVec 64) (E start Cn : Nat) (d0 : DataMem) (pp : BitVec 64) (st : MachineState) : Prop :=
  XJEnd k F sf ptr it E start Cn d0 st ∧ reg st.data .r14 = pp

end

end

set_option Elab.async false

sym_walk wXr95 := run xEndSeg (jumpTable xEndSeg) xECuts 0 x95S
sym_walk wXr98 := run xEndSeg (jumpTable xEndSeg) xECuts 16 x98S
sym_walk wXr100 := run xEndSeg (jumpTable xEndSeg) xECuts 34 x100S
sym_walk wXr101 := run xEndSeg (jumpTable xEndSeg) [44] 42 x101S
sym_walk wXr187 := run x187Seg (jumpTable x187Seg) [] 0 x187S

public section

section
variable [Host] {k k' : Nat} {F sf ptr it pp : BitVec 64} {E start Cn : Nat} {d0 : DataMem}

/-- **The first chunk's length** (`.LBB507_98`): to chunk `c0 + 1` (`.LBB507_100`), or to the table's length (`.LBB507_101`) if
it is the last. -/
theorem xr_98 (hp : Placed xEndSeg k) (h : XCl F sf ptr it E start Cn d0) {st : MachineState}
    (hs : XR98 k F sf ptr it E start Cn d0 pp st) :
    Eventually (step1 Host.exe) (fun st' ↦ XR100 k F sf ptr it E start Cn d0 pp (start / 16384 + 1) st' ∨
      XR101 k F sf ptr it E start Cn d0 pp st') st := by
  obtain ⟨hpc, hc, hrsp, hdf, hrcx, hrdx, hr8, hrdi, hrax, hr10, hrbx, l⟩ := hs.1
  have hr14 := hs.2
  set c0 := start / 16384 with hc0
  have hcn := h.cn
  have hE := h.eLt
  have hnw := h.entNw
  have hcE : 16384 * c0 < E := by rw [hcn] at hc; unfold chunksOf at hc; omega
  let env : Env := { Env.ofMachine st.data [(centry ptr c0 + 16#64, 8)] with roRegions := [] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨fun i hi ↦ l.kept _ (h.entM c0 hc i hi), h.entNw' hc⟩, trivial⟩ ?_
    intro r r' b b' n n' _ hne h1 h2
    have h1' : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
    have h2' : r' < 1 := (List.getElem?_eq_some_iff.mp h2).1
    omega
  have hm0 : Match env x98S st.data := by
    refine match_ofMachine_ro (ro := []) ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .r8 = centry ptr c0 + 16#64 + BitVec.ofInt 64 (-16)
    rw [hr8, add16_neg16]
  have hv : (BinOp.apply .sub .W64 (reg st.data .r10) (reg st.data .rdi)) = BitVec.ofNat 64 E - BitVec.ofNat 64 (16384 * c0) := by
    rw [hr10, hrdi, xsub_apply]
  have hend : (Sym.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.reg .rdx) (.lit 2)))
      (.lit 8))).eval env = centry ptr Cn := by
    show BinOp.apply .add .W64 (reg st.data .rcx) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (reg st.data .rdx)
      (BinOp.apply .mul .W64 (reg st.data .rdx) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
    rw [hrcx, hrdx, mul_apply, add_ofNat_apply, mul_apply, add_apply]
    unfold centry
    congr 2
    omega
  have hnext : (Sym.ptr 0 8).eval env = centry ptr (c0 + 1) := centry_next ptr c0
  have hcond : (SBool.cmp .eq .W64 (.ptr 0 8) (.bin .add .W64 (.reg .rcx) (.bin .mul .W64
      (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.reg .rdx) (.lit 2))) (.lit 8)))).eval env = decide (c0 + 1 = Cn) := by
    show CmpOp.apply .eq .W64 ((Sym.ptr 0 8).eval env) (Sym.eval env _) = _
    rw [hnext, hend, ← ofNat_toNat' (centry ptr (c0 + 1)), ← ofNat_toNat' (centry ptr Cn),
      centry_toNat (by omega), centry_toNat (by omega), eq_apply (by omega) (by omega)]
    simp only [decide_eq_decide]
    omega
  -- The write: chunk `c0`'s length, and nothing else.
  have post : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [0] S' = true →
      wroteAt 0 0 8 (.ite (SBool.cmp .ult .W64 (.bin .sub .W64 (.reg .r10) (.reg .rdi)) (.lit 16384)).not (.lit 16384)
        (.bin .sub .W64 (.reg .r10) (.reg .rdi))) S'.mem = true →
      XLens it ptr E c0 (c0 + 1) d0 d.dmem := by
    intro S' d hm hwi hw
    refine l.step h (Nat.le_refl _) hc (hm.kept_ro hwf) (fun q hq ↦ get?_of_unwritten hm hwf hwi fun r hr b sz hb hin ↦ ?_) ?_
    · simp only [List.mem_singleton] at hr
      subst hr
      cases hb
      exact hq hin
    · have := wordAt_of_bytesAt (hm.bytesAt_write (r := 0) rfl (o := 0) (n := 8) (by omega) (wroteAt_get hw))
      rw [add_ofNat_zero] at this
      have hval : (Sym.ite (SBool.cmp .ult .W64 (.bin .sub .W64 (.reg .r10) (.reg .rdi)) (.lit 16384)).not (.lit 16384)
          (.bin .sub .W64 (.reg .r10) (.reg .rdi))).eval env = BitVec.ofNat 64 (xLen E c0) := by
        show (if (!CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (reg st.data .r10) (reg st.data .rdi))
          (BitVec.ofNat 64 16384)) = true then BitVec.ofNat 64 16384 else
            BinOp.apply .sub .W64 (reg st.data .r10) (reg st.data .rdi)) = _
        rw [hv]
        exact xLen_eval hcE (by omega)
      rw [hval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (xLen_lt E c0)] at this
      exact this
  refine walk_then hp wXr98 hwf ⟨trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, trivial⟩
  · -- The last chunk.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [hcond] at hc1
    have e : c0 + 1 = Cn := of_decide_eq_true hc1
    refine .done _ (.inr ⟨⟨hpc', (hm'.regs .rsp _ rfl).trans hrsp, hm'.df.trans hdf, (hm'.regs .r10 _ rfl).trans hr10,
      (hm'.regs .rbx _ rfl).trans hrbx, ?_⟩, (hm'.regs .r14 _ rfl).trans hr14⟩)
    rw [← e]
    exact post hm' (by decide) rfl
  · -- The next chunk.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [hcond] at hc1
    have e : ¬ c0 + 1 = Cn := of_decide_eq_false hc1
    have hlt : 16384 * (c0 + 1) < E := by rw [hcn] at e hc; unfold chunksOf at e hc; omega
    have hrax : (Sym.bin .add .W64 (.lit 18446744073709535232) (.bin .sub .W64 (.reg .r10)
        (.bin .shl .W64 (.reg .rax) (.lit 14)))).eval env = BitVec.ofNat 64 (E - 16384 * (c0 + 1)) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709535232) (BinOp.apply .sub .W64 (reg st.data .r10)
        (BinOp.apply .shl .W64 (reg st.data .rax) (BitVec.ofNat 64 14))) = _
      rw [hr10, hrax, shl_apply _ _ (by decide), xsub_apply, add_apply]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    exact .done _ (.inl ⟨⟨hpc', by omega, by omega, (hm'.regs .rsp _ rfl).trans hrsp, hm'.df.trans hdf,
      (hm'.regs .rcx _ rfl).trans hend, hm'.regs .rdx (.lit 16384) rfl, (hm'.regs .rsi _ rfl).trans hnext,
      (hm'.regs .rax _ rfl).trans hrax, (hm'.regs .rdi _ rfl).trans hrax, (hm'.regs .r10 _ rfl).trans hr10,
      (hm'.regs .rbx _ rfl).trans hrbx, post hm' (by decide) rfl⟩, (hm'.regs .r14 _ rfl).trans hr14⟩)

/-- **A next chunk's length** (`.LBB507_100`): to chunk `c + 1`, or to the table's length after the last. -/
theorem xr_100 (hp : Placed xEndSeg k) (h : XCl F sf ptr it E start Cn d0) {c : Nat} {st : MachineState}
    (hs : XR100 k F sf ptr it E start Cn d0 pp c st) :
    Eventually (step1 Host.exe) (fun st' ↦ XR100 k F sf ptr it E start Cn d0 pp (c + 1) st' ∨
      XR101 k F sf ptr it E start Cn d0 pp st') st := by
  obtain ⟨hpc, hc0, hc, hrsp, hdf, hrcx, hrdx, hrsi, hrax, hrdi, hr10, hrbx, l⟩ := hs.1
  have hr14 := hs.2
  have hcn := h.cn
  have hE := h.eLt
  have hnw := h.entNw
  have hcE : 16384 * c < E := by rw [hcn] at hc; unfold chunksOf at hc; omega
  let env : Env := { Env.ofMachine st.data [(centry ptr c + 16#64, 8)] with roRegions := [] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨fun i hi ↦ l.kept _ (h.entM c hc i hi), h.entNw' hc⟩, trivial⟩ ?_
    intro r r' b b' n n' _ hne h1 h2
    have h1' : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
    have h2' : r' < 1 := (List.getElem?_eq_some_iff.mp h2).1
    omega
  have hm0 : Match env x100S st.data := by
    refine match_ofMachine_ro (ro := []) ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsi = centry ptr c + 16#64 + BitVec.ofInt 64 (-16)
    rw [hrsi, add16_neg16]
  have hnext : (Sym.ptr 0 8).eval env = centry ptr (c + 1) := centry_next ptr c
  have hcond : ((SBool.cmp .eq .W64 (.ptr 0 8) (.reg .rcx)).not).eval env = !decide (c + 1 = Cn) := by
    show (!CmpOp.apply .eq .W64 ((Sym.ptr 0 8).eval env) (reg st.data .rcx)) = _
    rw [hnext, hrcx, ← ofNat_toNat' (centry ptr (c + 1)), ← ofNat_toNat' (centry ptr Cn),
      centry_toNat (by omega), centry_toNat (by omega), eq_apply (by omega) (by omega)]
    congr 1
    simp only [decide_eq_decide]
    omega
  have post : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [0] S' = true →
      wroteAt 0 0 8 (.ite (SBool.cmp .ult .W64 (.reg .rax) (.lit 16384)).not (.reg .rdx) (.reg .rdi)) S'.mem = true →
      XLens it ptr E (start / 16384) (c + 1) d0 d.dmem := by
    intro S' d hm hwi hw
    refine l.step h (Nat.le_of_lt hc0) hc (hm.kept_ro hwf) (fun q hq ↦ get?_of_unwritten hm hwf hwi fun r hr b sz hb hin ↦ ?_) ?_
    · simp only [List.mem_singleton] at hr
      subst hr
      cases hb
      exact hq hin
    · have := wordAt_of_bytesAt (hm.bytesAt_write (r := 0) rfl (o := 0) (n := 8) (by omega) (wroteAt_get hw))
      rw [add_ofNat_zero] at this
      have hval : (Sym.ite (SBool.cmp .ult .W64 (.reg .rax) (.lit 16384)).not (.reg .rdx) (.reg .rdi)).eval env =
          BitVec.ofNat 64 (xLen E c) := by
        show (if (!CmpOp.apply .ult .W64 (reg st.data .rax) (BitVec.ofNat 64 16384)) = true then reg st.data .rdx else
          reg st.data .rdi) = _
        rw [hrax, hrdx, hrdi, ← xofNat_sub (a := E) (b := 16384 * c) (by omega) (by omega)]
        exact xLen_eval hcE (by omega)
      rw [hval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (xLen_lt E c)] at this
      exact this
  refine walk_then hp wXr100 hwf ⟨trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, trivial⟩
  · -- The next chunk.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [hcond] at hc1
    have e : ¬ c + 1 = Cn := by simpa using hc1
    have hlt : 16384 * (c + 1) < E := by rw [hcn] at e hc; unfold chunksOf at e hc; omega
    have hrax' : (Sym.bin .sub .W64 (.reg .rax) (.lit 16384)).eval env = BitVec.ofNat 64 (E - 16384 * (c + 1)) := by
      show BinOp.apply .sub .W64 (reg st.data .rax) (BitVec.ofNat 64 16384) = _
      rw [hrax, xsub_apply, xofNat_sub (a := E - 16384 * c) (b := 16384) (by omega) (by omega),
        show E - 16384 * c - 16384 = E - 16384 * (c + 1) by omega]
    exact .done _ (.inl ⟨⟨hpc', by omega, by omega, (hm'.regs .rsp _ rfl).trans hrsp, hm'.df.trans hdf,
      (hm'.regs .rcx _ rfl).trans hrcx, (hm'.regs .rdx _ rfl).trans hrdx, (hm'.regs .rsi _ rfl).trans hnext,
      (hm'.regs .rax _ rfl).trans hrax', (hm'.regs .rdi _ rfl).trans hrax', (hm'.regs .r10 _ rfl).trans hr10,
      (hm'.regs .rbx _ rfl).trans hrbx, post hm' (by decide) rfl⟩, (hm'.regs .r14 _ rfl).trans hr14⟩)
  · -- The last chunk.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [hcond] at hc1
    have e : c + 1 = Cn := by simpa using hc1
    refine .done _ (.inr ⟨⟨hpc', (hm'.regs .rsp _ rfl).trans hrsp, hm'.df.trans hdf, (hm'.regs .r10 _ rfl).trans hr10,
      (hm'.regs .rbx _ rfl).trans hrbx, ?_⟩, (hm'.regs .r14 _ rfl).trans hr14⟩)
    rw [← e]
    exact post hm' (by decide) rfl

/-- **The table's length** (`.LBB507_101`): `E` at `sf + 24`; to the dispatch's end done. -/
theorem xr_101 (hp : Placed xEndSeg k) (h : XCl F sf ptr it E start Cn d0) {st : MachineState}
    (hs : XR101 k F sf ptr it E start Cn d0 pp st) : Eventually (step1 Host.exe) (XREnd k F sf ptr it E start Cn d0 pp) st := by
  obtain ⟨hpc, hrsp, hdf, hr10, hrbx, l⟩ := hs.1
  have hr14 := hs.2
  have hE := h.eLt
  have hnw := h.hdrNw
  have hlnw : NoWrap (sf + BitVec.ofNat 64 24) 8 := by
    unfold NoWrap at hnw ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hlm : Mapped st.data.dmem (sf + BitVec.ofNat 64 24) 8 := fun i hi ↦ by
    rw [add_ofNat_add_ofNat]
    exact l.kept _ (h.hdrM (24 + i) (by omega))
  let env : Env := { Env.ofMachine st.data [(sf + BitVec.ofNat 64 24, 8)] with roRegions := [] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hlm, hlnw⟩, trivial⟩ ?_
    intro r r' b b' n n' _ hne h1 h2
    have h1' : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
    have h2' : r' < 1 := (List.getElem?_eq_some_iff.mp h2).1
    omega
  have hm0 : Match env x101S st.data := by
    refine match_ofMachine_ro (ro := []) ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rbx = sf + BitVec.ofNat 64 24 + BitVec.ofInt 64 (-24)
    rw [hrbx, add24_neg24]
  refine walk_then hp wXr101 hwf ⟨trivial, trivial⟩ hpc hm0 ⟨?_, trivial⟩
  rintro ⟨d, pc⟩ ⟨hm', -, hpc'⟩
  have hk := hm'.kept_ro hwf
  have hs : SameOutside st.data.dmem d.dmem (InRange (sf + BitVec.ofNat 64 24) 8) := fun q hq ↦
    get?_of_unwritten hm' hwf (rs := [0]) (by decide) fun r hr b sz hb hin ↦ by
      simp only [List.mem_singleton] at hr
      subst hr
      cases hb
      exact hq hin
  have hw : WordAt d.dmem (sf + BitVec.ofNat 64 24) 8 E := by
    have := wordAt_of_bytesAt (hm'.bytesAt_write (r := 0) rfl (o := 0) (n := 8) (by omega)
      (wroteAt_get (v := .reg .r10) rfl))
    rw [add_ofNat_zero] at this
    rw [show (Sym.reg .r10).eval env = BitVec.ofNat 64 E from hr10, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)] at this
    exact this
  -- The table's length word is in the `RowSet`'s 32 bytes, apart from `IN_TASK` and the length words.
  have hlenIn : ∀ {q}, InRange (sf + BitVec.ofNat 64 24) 8 q → InRange sf 32 q := fun hq ↦
    inRange_of_add hq (by omega) (by omega)
  refine .done _ ⟨⟨hpc', (hm'.regs .rsp _ rfl).trans hrsp, hm'.df.trans hdf, (hm'.regs .rbx _ rfl).trans (add24_neg24 sf),
    fun q hq ↦ hk q (l.kept q hq), fun q hq ↦ ?_, l.it.of_agree fun i hi ↦ ?_, hw, fun c h0 h1 ↦ ?_⟩, (hm'.regs .r14 _ rfl).trans hr14⟩
  · simp only [not_or] at hq
    obtain ⟨h1, h2, h3⟩ := hq
    exact (hs q h2).trans (l.same q fun h' ↦ h'.elim h1 fun ⟨c, a, b, e⟩ ↦ h3 ⟨c, a, b, e⟩)
  · refine hs _ fun hq ↦ inRange_apart h.itHdr h.itNw hnw (inRange_off0 hi (by decide)) (hlenIn hq)
  · exact (l.lens c h0 h1).of_agree fun i hi ↦ hs _ fun hq ↦
      inRange_apart (h.lenEnt c h1) hlnw (h.entNw' h1) hq (inRange_off0 hi (by decide))

/-- **`.LBB507_187`**: the first chunk to set is past the chunks (to the table's length), or chunk `c0` (to `.LBB507_98`). -/
theorem xr_187 (hp : Placed xEndSeg k) (hp' : Placed x187Seg k') (h : XCl F sf ptr it E start Cn d0)
    (hpp : WordAt d0 (slot F 88) 8 pp.toNat) {st : MachineState}
    (l : XLens it ptr E (start / 16384) (start / 16384) d0 st.data.dmem) (hpc : st.pc = Host.addrOf (k' + 0))
    (hrsp : reg st.data .rsp = F) (hdf : st.data.df = false) (hrax : reg st.data .rax = BitVec.ofNat 64 (start / 16384))
    (hrdx : reg st.data .rdx = BitVec.ofNat 64 Cn) (hrcx : reg st.data .rcx = ptr)
    (hrdi : reg st.data .rdi = BitVec.ofNat 64 start) (hrbx : reg st.data .rbx = sf) :
    Eventually (step1 Host.exe) (fun st' ↦ XR98 k F sf ptr it E start Cn d0 pp st' ∨ XR101 k F sf ptr it E start Cn d0 pp st')
      st := by
  have hE := h.eLt
  have hst := h.start
  have hcn := h.cn
  have hnw := h.entNw
  have hst64 : start < 2 ^ 64 := by omega
  have hCn64 : Cn < 2 ^ 64 := by omega
  have hc064 : start / 16384 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hst64
  -- The frame is as at `d0`: `IN_TASK` and no length word is in it.
  have hfr : ∀ q, InRange (F - 8#64) 176 q → st.data.dmem.get? q = d0.get? q := fun q hq ↦
    l.same q fun h' ↦ h'.elim (fun hi ↦ inRange_apart (apart_symm h.itFrame) h.frameNw h.itNw hq hi)
      fun ⟨_, a, b, _⟩ ↦ absurd b (by omega)
  let env : Env := { Env.ofMachine st.data [(F - 8#64, 176)] with roRegions := [0] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨fun i hi ↦ l.kept _ (h.frameM i hi), h.frameNw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have h1' : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
    exact absurd (List.mem_singleton.mpr (by omega)) hr
  have hm0 : Match env x187S st.data := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, fb_add8]
  have hF24 : env.load 0 24 8 = BitVec.ofNat 64 E :=
    frame_load (env := env) rfl rfl (h.fE.of_agree fun i hi ↦ hfr _ (frame_byte (o := 16) (by omega)))
  have h88 : env.load 0 96 8 = pp := by
    rw [frame_load (env := env) rfl rfl (hpp.of_agree fun i hi ↦ hfr _ (frame_byte (o := 88) (by omega))), ofNat_toNat']
  have hcond : ((SBool.cmp .ult .W64 (.reg .rax) (.reg .rdx)).not).eval env = !decide (start / 16384 < Cn) := by
    show (!CmpOp.apply .ult .W64 (reg st.data .rax) (reg st.data .rdx)) = _
    rw [hrax, hrdx, ult_apply hc064 hCn64]
  have hdm : ∀ {S' : SState} {d : MachineData}, Match env S' d → S'.mem = [] → d.dmem = st.data.dmem :=
    fun hm hmem ↦ hm.dmem_eq_ro hwf hmem
  refine walk_then hp' wXr187 hwf ⟨trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, trivial⟩
  · -- Past the chunks: to the table's length.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [hcond] at hc1
    have e : ¬ start / 16384 < Cn := by simpa using hc1
    refine .done _ (.inr ⟨⟨hpc'.trans (hp.label rfl), (hm'.regs .rsp _ rfl).trans (fb_add8 F), hm'.df.trans hdf,
      (hm'.regs .r10 _ rfl).trans hF24, (hm'.regs .rbx _ rfl).trans hrbx, ?_⟩, (hm'.regs .r14 _ rfl).trans h88⟩)
    show XLens it ptr E (start / 16384) Cn d0 d.dmem
    rw [hdm hm' rfl]
    exact l.empty (Nat.le_refl _) (by omega)
  · -- Chunk `c0`.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [hcond] at hc1
    have e : start / 16384 < Cn := by simpa using hc1
    have hr8 : (Sym.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax)
        (.lit 2))) (.lit 8))).eval env = centry ptr (start / 16384) := by
      show BinOp.apply .add .W64 (reg st.data .rcx) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (reg st.data .rax)
        (BinOp.apply .mul .W64 (reg st.data .rax) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
      rw [hrcx, hrax, mul_apply, add_ofNat_apply, mul_apply, add_apply,
        show (start / 16384 + start / 16384 * 2) * 8 = 24 * (start / 16384) by omega]
      rfl
    have hrdi' : (Sym.bin .and .W64 (.reg .rdi) (.lit 18446744073709535232)).eval env =
        BitVec.ofNat 64 (16384 * (start / 16384)) := by
      show BinOp.apply .and .W64 (reg st.data .rdi) (BitVec.ofNat 64 18446744073709535232) = _
      rw [hrdi]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hst64, show 18446744073709535232 % 2 ^ 64 = 18446744073709535232 from rfl,
        and_mask14 hst64, Nat.mod_eq_of_lt (by omega)]
    refine .done _ (.inl ⟨⟨hpc'.trans (hp.label rfl), e, (hm'.regs .rsp _ rfl).trans (fb_add8 F), hm'.df.trans hdf,
      (hm'.regs .rcx _ rfl).trans hrcx, (hm'.regs .rdx _ rfl).trans hrdx, (hm'.regs .r8 _ rfl).trans hr8,
      (hm'.regs .rdi _ rfl).trans hrdi', (hm'.regs .rax _ rfl).trans hrax, (hm'.regs .r10 _ rfl).trans hF24,
      (hm'.regs .rbx _ rfl).trans hrbx, ?_⟩, (hm'.regs .r14 _ rfl).trans h88⟩)
    show XLens it ptr E (start / 16384) (start / 16384) d0 d.dmem
    rw [hdm hm' rfl]
    exact l

/-- **`.LBB507_95`**: `IN_TASK` cleared, the table's words read; to the first chunk to set (`.LBB507_98`, through
`.LBB507_187` when it is not chunk `0`), or to the table's length when there is none. -/
theorem xr_95 (hp : Placed xEndSeg k) (hp' : Placed x187Seg k') {st : MachineState}
    (h : XCl F sf ptr it E start Cn st.data.dmem) (hpp : WordAt st.data.dmem (slot F 88) 8 pp.toNat)
    (hpc : st.pc = Host.addrOf (k + 0)) (hrsp : reg st.data .rsp = F)
    (hdf : st.data.df = false) :
    Eventually (step1 Host.exe) (fun st' ↦ XR98 k F sf ptr it E start Cn st.data.dmem pp st' ∨
      XR101 k F sf ptr it E start Cn st.data.dmem pp st') st := by
  have hE := h.eLt
  have hst := h.start
  have hcn := h.cn
  have hnw := h.entNw
  have hst64 : start < 2 ^ 64 := by omega
  have hCn64 : Cn < 2 ^ 64 := by omega
  let env : Env := { Env.ofMachine st.data [(F - 8#64, 176), (it, 1), (sf, 32)] with roRegions := [0, 2] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨h.frameM, h.frameNw⟩, ⟨h.itM, h.itNw⟩, ⟨h.hdrM, h.hdrNw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr1 : r = 1 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    subst hr1
    cases h1
    rcases (show r' = 0 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
    · exact h.itFrame
    · exact h.itHdr
  have hA16 : env.load 0 16 8 = it := by rw [frame_load (env := env) rfl rfl h.fIt, ofNat_toNat']
  have hA88 : env.load 0 88 8 = sf := by rw [frame_load (env := env) rfl rfl h.fSf, ofNat_toNat']
  have hF24 : env.load 0 24 8 = BitVec.ofNat 64 E := frame_load (env := env) rfl rfl h.fE
  have h88 : env.load 0 96 8 = pp := by rw [frame_load (env := env) rfl rfl hpp, ofNat_toNat']
  have hL24 : env.load 2 24 8 = BitVec.ofNat 64 start := eval_load h.hLen
  have hL16 : env.load 2 16 8 = BitVec.ofNat 64 Cn := eval_load h.hCn
  have hL8 : env.load 2 8 8 = ptr := by rw [eval_load (v := ptr.toNat) h.hPtr, ofNat_toNat']
  have hm0 : Match env x95S st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, ?_, trivial⟩
    · show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
      rw [hrsp, fb_add8]
    · show env.load 0 16 8 = it + BitVec.ofInt 64 0
      rw [hA16, add_ofInt_zero]
    · show env.load 0 88 8 = sf + BitVec.ofInt 64 0
      rw [hA88, add_ofInt_zero]
  have hshr : (Sym.bin .shr .W64 (.load 2 24 8) (.lit 14)).eval env = BitVec.ofNat 64 (start / 16384) := by
    show BinOp.apply .shr .W64 (env.load 2 24 8) (BitVec.ofNat 64 14) = _
    rw [hL24, shr_apply hst64 14 (by decide)]
    rfl
  have c_shr : ((SBool.cmp .eq .W64 (.bin .shr .W64 (.load 2 24 8) (.lit 14)) (.lit 0)).not).eval env =
      !decide (start / 16384 = 0) := by
    show (!CmpOp.apply .eq .W64 ((Sym.bin .shr .W64 (.load 2 24 8) (.lit 14)).eval env) (BitVec.ofNat 64 0)) = _
    rw [hshr, eq_apply (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hst64) (by decide)]
  have c_cn : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 2 16 8) (.load 2 16 8)) (.lit 0)).eval env = decide (Cn = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 2 16 8) (env.load 2 16 8)) (BitVec.ofNat 64 0) = _
    rw [hL16]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    exact eq_apply hCn64 (by decide)
  -- After the clear: `IN_TASK` `0`, every other byte as before.
  have post : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [1] S' = true →
      wroteAt 1 0 1 (.lit 0) S'.mem = true →
      XLens it ptr E (start / 16384) (start / 16384) st.data.dmem d.dmem := by
    intro S' d hm hwi hw
    refine ⟨hm.kept_ro hwf, fun q hq ↦ get?_of_unwritten hm hwf hwi fun r hr b sz hb hin ↦ ?_, ?_,
      fun _ a b ↦ absurd b (by omega)⟩
    · simp only [List.mem_singleton] at hr
      subst hr
      cases hb
      exact hq (.inl hin)
    · have := wordAt1_of_bytesAt (hm.bytesAt_write (r := 1) rfl (o := 0) (n := 1) (by omega) (wroteAt_get hw))
        (by show (BitVec.ofNat 64 0).toNat < 256; decide)
      rw [add_ofNat_zero] at this
      exact this
  refine walk_then hp wXr95 hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, ?_, trivial⟩
  · -- `start / 2^14` not `0`: `.LBB507_187`.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    refine xr_187 hp hp' h hpp (post hm' (by decide) rfl) (hpc'.trans (hp'.label rfl)) ((hm'.regs .rsp _ rfl).trans
      (fb_add8 F)) (hm'.df.trans hdf) ((hm'.regs .rax _ rfl).trans hshr) ((hm'.regs .rdx _ rfl).trans hL16)
      ((hm'.regs .rcx _ rfl).trans hL8) ((hm'.regs .rdi _ rfl).trans hL24) ((hm'.regs .rbx _ rfl).trans hA88)
  · -- No chunk: to the table's length.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    rw [c_cn] at hc1
    rw [c_shr] at hc2
    have e1 : Cn = 0 := of_decide_eq_true hc1
    have e2 : start / 16384 = 0 := by simpa using hc2
    refine .done _ (.inr ⟨⟨hpc', (hm'.regs .rsp _ rfl).trans (fb_add8 F), hm'.df.trans hdf,
      (hm'.regs .r10 _ rfl).trans hF24, (hm'.regs .rbx _ rfl).trans hA88, ?_⟩, (hm'.regs .r14 _ rfl).trans h88⟩)
    exact (post hm' (by decide) rfl).empty (Nat.le_refl _) (by omega)
  · -- Chunk `0`.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    rw [c_cn] at hc1
    rw [c_shr] at hc2
    have e1 : ¬ Cn = 0 := of_decide_eq_false hc1
    have e2 : start / 16384 = 0 := by simpa using hc2
    have hr8 : (Sym.load 2 8 8).eval env = centry ptr (start / 16384) := by
      show env.load 2 8 8 = _
      rw [hL8, e2]
      unfold centry
      rw [Nat.mul_zero, add_ofNat_zero]
    have hrdi : (Sym.lit 0).eval env = BitVec.ofNat 64 (16384 * (start / 16384)) := by
      rw [e2]
      rfl
    exact .done _ (.inl ⟨⟨hpc', by omega, (hm'.regs .rsp _ rfl).trans (fb_add8 F), hm'.df.trans hdf,
      (hm'.regs .rcx _ rfl).trans hL8, (hm'.regs .rdx _ rfl).trans hL16, (hm'.regs .r8 _ rfl).trans hr8,
      (hm'.regs .rdi _ rfl).trans hrdi, (hm'.regs .rax _ rfl).trans hshr, (hm'.regs .r10 _ rfl).trans hF24,
      (hm'.regs .rbx _ rfl).trans hA88, post hm' (by decide) rfl⟩, (hm'.regs .r14 _ rfl).trans h88⟩)

/-- **The dispatch's end** (x86-64): from `.LBB507_95` with what it reads (`XCl`), the code clears `IN_TASK`, sets every chunk's
length from chunk `start / 2^14` on, stores the table's length and reaches the test before `dst`'s `free` (`XJEnd`). -/
theorem xr_run (hp : Placed xEndSeg k) (hp' : Placed x187Seg k') {st : MachineState}
    (h : XCl F sf ptr it E start Cn st.data.dmem) (hpp : WordAt st.data.dmem (slot F 88) 8 pp.toNat) (hpc : st.pc = Host.addrOf (k + 0)) (hrsp : reg st.data .rsp = F)
    (hdf : st.data.df = false) : Eventually (step1 Host.exe) (XREnd k F sf ptr it E start Cn st.data.dmem pp) st := by
  have loop : ∀ r c, Cn - c = r → ∀ st', XR100 k F sf ptr it E start Cn st.data.dmem pp c st' →
      Eventually (step1 Host.exe) (XR101 k F sf ptr it E start Cn st.data.dmem pp) st' := by
    intro r
    induction r with
    | zero => intro c e st' hs; have := hs.1.2.2.1; omega
    | succ r ih =>
      intro c e st' hs
      refine (xr_100 hp h hs).bind fun st'' h' ↦ ?_
      rcases h' with h' | h'
      · exact ih (c + 1) (by have := h'.1.2.2.1; omega) st'' h'
      · exact .done _ h'
  refine (xr_95 hp hp' h hpp hpc hrsp hdf).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | h1
  · refine (xr_98 hp h h1).bind fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · exact (loop _ _ rfl st2 h2).bind fun st3 h3 ↦ xr_101 hp h h3
    · exact xr_101 hp h h2
  · exact xr_101 hp h h1

end

end


#guard_axioms xr_98
#guard_axioms xr_100
#guard_axioms xr_101
#guard_axioms xr_187
#guard_axioms xr_95
#guard_axioms xr_run

end ProverX64V3Clmul.Trace.Append.Body
