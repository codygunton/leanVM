module

public import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.TaskRows
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure12
public meta import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.ClaimWalks
import ProverAsm.Heavy

/-!
# `Round::fold`'s pass closure: the rows of a task's quad (x86-64)

`quad_go`: from 838 to the weight's load (948), the addresses of the quad's four rows in the registers: row `k` is the task's row `k % group` in the buffer if the task has so many, else the
segment's padding row (`qPtr`). No slice check's panic is reached.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.FoldPass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.ProverSumsClosure12
open ProverX64V3Clmul.KeccakGkr.Layer.Pass
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wenv add_off ldW ld ptr0 at0)
open ProverX64V3Clmul.KeccakGkr.Value (Win Win.walk Win.byte)

@[expose] public section

/-- The address of row `k` of the quad of the task `t`. -/
def qPtr (x : Cx) (a : BitVec 64) (t k : Nat) : BitVec 64 :=
  if k % x.M.group < x.M.n t then a + BitVec.ofNat 64 (8 * (4800 * (k % x.M.group))) else x.E.pads + BitVec.ofNat 64 (8 * (4800 * x.M.seg t))

/-- **The first `i` rows of the quad picked**, in R9, R10, R11. -/
structure Picked [Kraken.Labels] (x : Cx) (P : PassModel) (W : FoldModel) (T : FoldEnv) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (t i : Nat) (m : MachineData) : Prop extends
    QuadSt x P W T a v t m where
  rbx : reg m .rbx = BitVec.ofNat 64 (x.M.seg t)
  rcx : reg m .rcx = BitVec.ofNat 64 x.M.group
  r8 : reg m .r8 = x.E.pads
  rsi : reg m .rsi = BitVec.ofNat 64 x.E.nPads
  rdi : reg m .rdi = x.R.rd
  r9 : 1 ≤ i → reg m .r9 = qPtr x a t 0
  r10 : 2 ≤ i → reg m .r10 = qPtr x a t 1
  r11 : 3 ≤ i → reg m .r11 = qPtr x a t 2

/-- The registers of `Picked`. -/
def pickRegs (i : Nat) : List Reg64 := [.rbp, .r13, .r14, .r15, .rbx, .rcx, .r8, .rsi, .rdi] ++ [Reg64.r9, .r10, .r11].take i

/-- Whether `group` is `1`, as the code computes `1 % group`. -/
def oneT : Sym := .bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W64 (.reg .rcx) (.lit 1))) (.lit 1) (.lit 0))
def one48T : Sym := .ite (.not (.cmp .eq .W64 (.reg .rcx) (.lit 1))) (.lit 4800) (.lit 0)

end

sym_walk w838 := run code jt cuts 838 s838
sym_walk w859 := run code jt cuts 859 frS
sym_walk w896 := run code jt cuts 896 frS
sym_walk w927 := run code jt cuts 927 frS

public section

variable [Host] {k : Nat} {x : Cx} {P : PassModel} {W : FoldModel} {T : FoldEnv} {slots dst : BitVec 64} {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {v : Fin 8 → ℕ → ℕ} {t i : Nat}

omit [Host] in
theorem QuadSt.keep [Kraken.Labels] (hx : FOk x P W T slots dst) (ht : t < x.c.stop) {m m' : MachineData} (h : QuadSt x P W T a v t m) (h1 : rspOf m' = rspOf m) (h2 : m'.df = m.df)
    (h3 : ∀ q, m'.dmem.get? q = m.dmem.get? q) (h4 : ∀ r ∈ [Reg64.rbp, .r13, .r14, .r15], reg m' r = reg m r) : QuadSt x P W T a v t m' :=
  ⟨h1.trans h.rsp, h2.trans h.df, h.body.same hx.toOk (Nat.le_of_lt ht) h3, h.buf.agree hx.toOk (hx.toOk.task ht).2.2.2.2.1 fun q _ ↦ h3 q, (h4 _ (by simp)).trans h.rbp,
    (h4 _ (by simp)).trans h.r13, (h4 _ (by simp)).trans h.r14, (h4 _ (by simp)).trans h.r15⟩

omit [Host] in
theorem Picked.keep [Kraken.Labels] (hx : FOk x P W T slots dst) (ht : t < x.c.stop) (hi : i ≤ 3) {m m' : MachineData} (h : Picked x P W T a v t i m) (h1 : rspOf m' = rspOf m)
    (h2 : m'.df = m.df) (h3 : ∀ q, m'.dmem.get? q = m.dmem.get? q) (h4 : ∀ r ∈ pickRegs i, reg m' r = reg m r) : Picked x P W T a v t i m' := by
  have c : ∀ r ∈ [Reg64.rbp, .r13, .r14, .r15, .rbx, .rcx, .r8, .rsi, .rdi], reg m' r = reg m r := fun r hr ↦ h4 r (List.mem_append_left _ hr)
  refine ⟨h.toQuadSt.keep hx ht h1 h2 h3 fun r hr ↦ c r ?_, (c _ (by simp)).trans h.rbx, (c _ (by simp)).trans h.rcx, (c _ (by simp)).trans h.r8, (c _ (by simp)).trans h.rsi,
    (c _ (by simp)).trans h.rdi, fun h' ↦ (h4 _ ?_).trans (h.r9 h'), fun h' ↦ (h4 _ ?_).trans (h.r10 h'), fun h' ↦ (h4 _ ?_).trans (h.r11 h')⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto
  all_goals interval_cases i <;> simp_all [pickRegs]

omit [Host] in
/-- **The padding row of the task's segment is there.** -/
theorem FOk.pad [Kraken.Labels] (hx : FOk x P W T slots dst) (ht : t < x.c.stop) : 4800 * x.M.seg t + 4800 ≤ x.E.nPads ∧ x.E.nPads < 2 ^ 64 := by
  have h1 := (hx.toOk.task ht).1
  have h2 : 4800 * x.M.segments ≤ x.E.nPads := hx.inp.lens.1
  have h3 : WordAt x.e (x.E.write + BitVec.ofNat 64 (8 * 6)) 8 x.E.nPads := hx.inv.1 6 (by decide)
  exact ⟨by omega, by rw [← h3.2]; exact wordOf_lt_pow _ _ 8⟩

section
variable [Kraken.Labels] {E : Env} {g : Nat}

omit [Host] in
theorem one_val (h : ((Sym.reg .rcx).eval E).toNat = g) (h0 : 0 < g) : (oneT.eval E).toNat = 1 % g ∧ (one48T.eval E).toNat = 4800 * (1 % g) := by
  have c : (SBool.not (.cmp .eq .W64 (.reg .rcx) (.lit 1))).eval E = !decide (g = 1) := by rw [cv_not, cv_eq, h, tn_lit]
  have e : ∀ n : Nat, (Sym.ite (.not (.cmp .eq .W64 (.reg .rcx) (.lit 1))) (.lit n) (.lit 0)).eval E = if g = 1 then 0#64 else BitVec.ofNat 64 n := fun n ↦ by
    rw [Sym.eval, c]
    by_cases h1 : g = 1 <;> simp [h1, Sym.eval]
  have e1 : (oneT.eval E).toNat = (BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (if g = 1 then 0#64 else BitVec.ofNat 64 1)).toNat := by
    rw [← e 1]; rfl
  rw [e1, show one48T.eval E = _ from e 4800]
  by_cases h1 : g = 1
  · subst h1; decide
  · rw [Nat.mod_eq_of_lt (by omega : 1 < g), ite_eq_right h1, ite_eq_right h1]; decide

omit [Host] [Kraken.Labels] in
/-- **A row that is in the buffer passes the slice's check.** -/
theorem slice_ok {i e : Nat} (h : i < e) (he : e ≤ 4) :
    ¬ (18446744073709551616 - i * 4800 % 18446744073709551616 + 4800 * e) % 18446744073709551616 < 4800 ∧
      ¬ (18446744073709551616 - 4800 * i + 4800 * e) % 18446744073709551616 < 4800 := by
  interval_cases e <;> interval_cases i <;> decide

end

/-- **A remainder**: 32 bits wide, of `c` by `group`. -/
theorem rem_go (hx : FOk x P W T slots dst) (hp : Placed code k) (ht : t < x.c.stop) (hi : i ≤ 3) {j : Nat} (hc : ProverSumsClosure12.code[j]? = some (divDir .W32 .rcx)) {c : Nat}
    (hc4 : c < 4) {st : MachineState} (hpc : st.pc = Host.addrOf (k + j)) (h : Picked x P W T a v t i st.data) (hax : reg st.data .rax = BitVec.ofNat 64 c)
    (hdx : reg st.data .rdx = 0) :
    Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + (j + 1)) ∧ Picked x P W T a v t i s.data ∧ reg s.data .rdx = BitVec.ofNat 64 (c % x.M.group)) st := by
  have g := hx.inp.group
  refine (div_go hp (.inl rfl) hc hpc hax h.rcx hdx (by omega) (by omega) g.1 fun _ ↦ ⟨by omega, by omega⟩).monoR fun s ⟨p1, _, e2, e3, e4, e5⟩ ↦
    ⟨p1, h.keep hx ht hi (e3 .rsp (by decide) (by decide)) e5 e4 fun r hr ↦ e3 r ?_ ?_, e2⟩
  all_goals rintro rfl; interval_cases i <;> simp [pickRegs] at hr

/-- What the walks of the picks share: their window, and the numbers in the registers and the locals. -/
theorem Picked.env (hx : FOk x P W T slots dst) (hb : Buf x bs a) (ht : t < x.c.stop) {m : MachineData} (h : Picked x P W T a v t i m) :
    Win (x.rd bs) (x.wr bs) m.dmem [(x.B, x.F)] [] ∧ Match (wenv m [(x.B, x.F)] [] 0) frS m ∧
    ((Sym.load 0 32 8).eval (wenv m [(x.B, x.F)] [] 0)).toNat = x.M.n t ∧ (Sym.load 0 24 8).eval (wenv m [(x.B, x.F)] [] 0) = a ∧
    ((Sym.reg .rcx).eval (wenv m [(x.B, x.F)] [] 0)).toNat = x.M.group ∧ ((Sym.reg .r14).eval (wenv m [(x.B, x.F)] [] 0)).toNat = 4800 * x.M.group ∧
    ((Sym.reg .rsi).eval (wenv m [(x.B, x.F)] [] 0)).toNat = x.E.nPads ∧ ((Sym.reg .rbx).eval (wenv m [(x.B, x.F)] [] 0)).toNat = x.M.seg t := by
  obtain ⟨-, -, -, n0, ng, -, -, -, -⟩ := hx.toOk.task ht
  have g := hx.inp.group
  have p := hx.pad ht
  have num : ∀ {r : Reg64} {n : Nat}, reg m r = BitVec.ofNat 64 n → n < 2 ^ 64 → ((Sym.reg r).eval (wenv m [(x.B, x.F)] [] 0)).toNat = n := fun h h' ↦
    (congrArg _ h).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt h'))
  exact ⟨h.body.mem.win hx.toOk hb.opt (rs := [(.loc, x.B, x.F)]) ⟨hx.toOk.locR, trivial⟩ rfl, frM hx h.rsp, h.body.mem.loadN (by simp [lTask]) (by omega),
    h.body.mem.load (v := a) (by simp [lTask]), num h.rcx (by omega), num h.r14 (by omega), num h.rsi p.2, num h.rbx (by omega)⟩

/-- **The first row.** -/
theorem quad0_go (hx : FOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed code k) (ht : t < x.c.stop) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 838))
    (h : QuadSt x P W T a v t st.data) (hax : reg st.data .rax = BitVec.ofNat 64 (x.M.seg t)) (hcx : reg st.data .rcx = BitVec.ofNat 64 x.M.group) :
    Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 859) ∧ Picked x P W T a v t 1 s.data) st := by
  obtain ⟨-, -, -, n0, ng, -, -, -, -⟩ := hx.toOk.task ht
  obtain ⟨g1, g2⟩ := hx.inp.group
  obtain ⟨p1, p2⟩ := hx.pad ht
  obtain ⟨R1, e1⟩ := hx.toOk.foldR (some a)
  obtain ⟨-, -, -, -, a4, a5, a6, -⟩ := e1 _ _ h.body.mem
  have W1 : Win (x.rd bs) (x.wr bs) st.data.dmem [(x.B, x.F), (x.E.fold, 80)] [1] :=
    h.body.mem.win hx.toOk hb.opt (rs := [(.loc, x.B, x.F), (.fix, x.E.fold, 80)]) ⟨hx.toOk.locR, R1, trivial⟩ rfl
  have hm : Match (wenv st.data [(x.B, x.F), (x.E.fold, 80)] [1] 0) s838 st.data := match_ofMachine_ro ⟨hx.hF.symm, rfl, trivial⟩ ⟨h.rsp, h.rbp.trans (ptr0 _).symm, trivial⟩
    trivial trivial trivial
  have eC : ((Sym.reg .rcx).eval (wenv st.data [(x.B, x.F), (x.E.fold, 80)] [1] 0)).toNat = x.M.group := (congrArg _ hcx).trans ((BitVec.toNat_ofNat _ _).trans (by omega))
  have e14 : ((Sym.reg .r14).eval (wenv st.data [(x.B, x.F), (x.E.fold, 80)] [1] 0)).toNat = 4800 * x.M.group := (congrArg _ h.r14).trans ((BitVec.toNat_ofNat _ _).trans (by omega))
  have eN : ((Sym.load 0 32 8).eval (wenv st.data [(x.B, x.F), (x.E.fold, 80)] [1] 0)).toNat = x.M.n t := h.body.mem.loadN (by simp [lTask]) (by omega)
  have l : ∀ {o : Nat} {y : BitVec 64}, WordAt st.data.dmem (x.E.fold + BitVec.ofNat 64 o) 8 y.toNat → (Sym.load 1 o 8).eval (wenv st.data [(x.B, x.F), (x.E.fold, 80)] [1] 0) = y :=
    fun h ↦ ldW (env := wenv st.data [(x.B, x.F), (x.E.fold, 80)] [1] 0) (r := 1) (b := x.E.fold) rfl h
  have key : ∀ {S : SState} {s : MachineState}, Match (wenv st.data [(x.B, x.F), (x.E.fold, 80)] [1] 0) S s.data → writesWithin S [] = true → S.reg .rsp = some (.ptr 0 8) →
      S.reg .rbp = some (.ptr 1 0) → stays S [.r13, .r14, .r15, .rcx] = true → S.reg .rbx = some (.reg .rax) → S.reg .r8 = some (.load 1 32 8) → S.reg .rsi = some (.load 1 40 8) →
      S.reg .rdi = some (.load 1 48 8) → reg s.data .r9 = qPtr x a t 0 → Picked x P W T a v t 1 s.data := fun h1 c1 c2 c3 c4 c5 c6 c7 c8 h9 ↦ by
    have s4 := stays_at h1 c4
    refine ⟨h.keep hx ht ((h1.regs .rsp _ c2).trans h.rsp.symm) h1.df (quiet W1.wf h1 c1) fun r hr ↦ ?_, (h1.regs _ _ c5).trans hax, (s4 _ (by simp)).trans hcx, (h1.regs _ _ c6).trans (l a4),
      (h1.regs _ _ c7).trans ((ld (b := x.E.fold) rfl a5)), (h1.regs _ _ c8).trans (l a6), fun _ ↦ h9, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (h1.regs .rbp _ c3).trans ((ptr0 _).trans h.rbp.symm)
    all_goals exact s4 _ (by simp)
  refine W1.walk hx.toOk.lift hp w838 (ret := 0) hpc hm (by ats) ⟨fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ ?_,
    fun s ⟨h1, cc, h3⟩ ↦ .done _ ⟨h3, key h1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) ((h1.regs .r9 (.load 0 24 8) (by decide +kernel)).trans ((h.body.mem.load (v := a) (by simp [lTask])).trans ?_))⟩, fun s ⟨h1, cc, h3⟩ ↦ ?_, trivial⟩
  case refine_5 => unfold qPtr; rw [Nat.zero_mod, ite_eq_left n0]; exact (BitVec.add_zero _).symm
  all_goals
    exfalso
    ev [eC, e14, eN] at cc
    omega

/-- **The second row.** -/
theorem quad1_go (hx : FOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed code k) (ht : t < x.c.stop) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 859))
    (h : Picked x P W T a v t 1 st.data) :
    Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 896) ∧ Picked x P W T a v t 2 s.data ∧ reg s.data .rdx = BitVec.ofNat 64 (2 % x.M.group)) st := by
  obtain ⟨-, -, -, n0, ng, -, -, -, -⟩ := hx.toOk.task ht
  obtain ⟨g1, g2⟩ := hx.inp.group
  obtain ⟨p1, p2⟩ := hx.pad ht
  obtain ⟨W1, hm, eN, ea, eC, e14, eI, eB⟩ := h.env hx hb ht
  obtain ⟨o1, o2⟩ := one_val eC g1
  have m1 := Nat.mod_lt 1 g1
  have e8 : (Sym.reg .r8).eval (wenv st.data [(x.B, x.F)] [] 0) = x.E.pads := h.r8
  have key : ∀ {S : SState} {s : MachineState}, Match (wenv st.data [(x.B, x.F)] [] 0) S s.data → writesWithin S [] = true → S.reg .rsp = some (.ptr 0 8) → stays S (pickRegs 1) = true →
      reg s.data .r10 = qPtr x a t 1 → Picked x P W T a v t 2 s.data := fun h1 c1 c2 c3 h10 ↦
    { h.keep hx ht (by decide) ((h1.regs .rsp _ c2).trans h.rsp.symm) h1.df (quiet W1.wf h1 c1) (stays_at h1 c3) with
      r9 := fun _ ↦ (h.keep hx ht (by decide) ((h1.regs .rsp _ c2).trans h.rsp.symm) h1.df (quiet W1.wf h1 c1) (stays_at h1 c3)).r9 (by decide)
      r10 := fun _ ↦ h10, r11 := fun h ↦ absurd h (by decide) }
  have pad : ¬ 1 % x.M.group < x.M.n t → (Sym.bin .add .W64 (.reg .r8) (.bin .mul .W64 (.bin .mul .W64 (.reg .rbx) (.lit 4800)) (.lit 8))).eval (wenv st.data [(x.B, x.F)] [] 0) = qPtr x a t 1 :=
    fun hn ↦ by unfold qPtr; rw [ite_eq_right hn]; exact ptr_eq e8 (by rw [tn_mul, tn_mul, eB, tn_lit, tn_lit]; omega)
  have buf : 1 % x.M.group < x.M.n t → (Sym.bin .add .W64 (.load 0 24 8) (.bin .mul .W64 one48T (.lit 8))).eval (wenv st.data [(x.B, x.F)] [] 0) = qPtr x a t 1 :=
    fun hn ↦ by unfold qPtr; rw [ite_eq_left hn]; exact ptr_eq ea (by rw [tn_mul, o2, tn_lit]; omega)
  have r2 : 2 < x.M.group → (BitVec.ofNat 64 2 : BitVec 64) = BitVec.ofNat 64 (2 % x.M.group) := fun h ↦ by rw [Nat.mod_eq_of_lt h]
  unfold oneT at o1
  unfold one48T at o2 buf
  refine W1.walk hx.toOk.lift hp w859 (ret := 0) hpc hm (by ats) ⟨fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ .done _ ?_, fun s ⟨h1, cc, h3⟩ ↦ ?_,
    fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ .done _ ?_, trivial⟩
  all_goals ev [eC, e14, eN, eI, eB, o1, o2] at cc
  · omega
  · omega
  · exact ⟨h3, key h1 (by decide +kernel) (by decide +kernel) (by decide +kernel) ((h1.regs .r10 _ (by decide +kernel)).trans (pad (by omega))),
      (h1.regs .rdx (.lit 2) (by decide +kernel)).trans (r2 (by omega))⟩
  · exact rem_go hx hp ht (by decide) (by decide +kernel) (by decide) h3 (key h1 (by decide +kernel) (by decide +kernel) (by decide +kernel) ((h1.regs .r10 _ (by decide +kernel)).trans
      (pad (by omega)))) (h1.regs .rax (.lit 2) (by decide +kernel)) (h1.regs .rdx (.lit 0) (by decide +kernel))
  · omega
  · exact ((slice_ok m1 g2).2 cc.1).elim
  · exact rem_go hx hp ht (by decide) (by decide +kernel) (by decide) h3 (key h1 (by decide +kernel) (by decide +kernel) (by decide +kernel) ((h1.regs .r10 _ (by decide +kernel)).trans
      (buf (by omega)))) (h1.regs .rax (.lit 2) (by decide +kernel)) (h1.regs .rdx (.lit 0) (by decide +kernel))
  · exact ⟨h3, key h1 (by decide +kernel) (by decide +kernel) (by decide +kernel) ((h1.regs .r10 _ (by decide +kernel)).trans (buf (by omega))),
      (h1.regs .rdx (.lit 2) (by decide +kernel)).trans (r2 (by omega))⟩

omit [Host] in
/-- The address of a row of the quad, as the code computes it from `k % group`. -/
theorem qPtr_val [Kraken.Labels] {m : MachineData} {n : Nat} (hg : 0 < x.M.group ∧ x.M.group ≤ 4) (e8 : (Sym.reg .r8).eval (wenv m [(x.B, x.F)] [] 0) = x.E.pads)
    (ea : (Sym.load 0 24 8).eval (wenv m [(x.B, x.F)] [] 0) = a) (eB : ((Sym.reg .rbx).eval (wenv m [(x.B, x.F)] [] 0)).toNat = x.M.seg t)
    (eD : ((Sym.reg .rdx).eval (wenv m [(x.B, x.F)] [] 0)).toNat = n % x.M.group) :
    (¬ n % x.M.group < x.M.n t → (Sym.bin .add .W64 (.reg .r8) (.bin .mul .W64 (.bin .mul .W64 (.reg .rbx) (.lit 4800)) (.lit 8))).eval (wenv m [(x.B, x.F)] [] 0) = qPtr x a t n) ∧
    (n % x.M.group < x.M.n t → (Sym.bin .add .W64 (.load 0 24 8) (.bin .mul .W64 (.bin .mul .W64 (.reg .rdx) (.lit 4800)) (.lit 8))).eval (wenv m [(x.B, x.F)] [] 0) = qPtr x a t n) := by
  have m1 := Nat.mod_lt n hg.1
  refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
  · unfold qPtr; rw [ite_eq_right hn]; exact ptr_eq e8 (by rw [tn_mul, tn_mul, eB, tn_lit, tn_lit]; omega)
  · unfold qPtr; rw [ite_eq_left hn]; exact ptr_eq ea (by rw [tn_mul, tn_mul, eD, tn_lit, tn_lit]; omega)

/-- **The third row.** -/
theorem quad2_go (hx : FOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed code k) (ht : t < x.c.stop) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 896))
    (h : Picked x P W T a v t 2 st.data) (hdx : reg st.data .rdx = BitVec.ofNat 64 (2 % x.M.group)) :
    Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 927) ∧ Picked x P W T a v t 3 s.data ∧ reg s.data .rdx = BitVec.ofNat 64 (3 % x.M.group)) st := by
  obtain ⟨-, -, -, n0, ng, -, -, -, -⟩ := hx.toOk.task ht
  obtain ⟨g1, g2⟩ := hx.inp.group
  obtain ⟨p1, p2⟩ := hx.pad ht
  obtain ⟨W1, hm, eN, ea, eC, e14, eI, eB⟩ := h.env hx hb ht
  have m1 := Nat.mod_lt 2 g1
  have eD : ((Sym.reg .rdx).eval (wenv st.data [(x.B, x.F)] [] 0)).toNat = 2 % x.M.group := (congrArg _ hdx).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega)))
  obtain ⟨pad, buf⟩ := qPtr_val (a := a) (t := t) ⟨g1, g2⟩ h.r8 ea eB eD
  have key : ∀ {S : SState} {s : MachineState}, Match (wenv st.data [(x.B, x.F)] [] 0) S s.data → writesWithin S [] = true → S.reg .rsp = some (.ptr 0 8) → stays S (pickRegs 2) = true →
      reg s.data .r11 = qPtr x a t 2 → Picked x P W T a v t 3 s.data := fun h1 c1 c2 c3 h11 ↦ by
    have K := h.keep hx ht (by decide) ((h1.regs .rsp _ c2).trans h.rsp.symm) h1.df (quiet W1.wf h1 c1) (stays_at h1 c3)
    exact { K with r9 := fun _ ↦ K.r9 (by decide), r10 := fun _ ↦ K.r10 (by decide), r11 := fun _ ↦ h11 }
  have r3 : 3 < x.M.group → (BitVec.ofNat 64 3 : BitVec 64) = BitVec.ofNat 64 (3 % x.M.group) := fun h ↦ by rw [Nat.mod_eq_of_lt h]
  refine W1.walk hx.toOk.lift hp w896 (ret := 0) hpc hm (by ats) ⟨fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ .done _ ?_, fun s ⟨h1, cc, h3⟩ ↦ ?_,
    fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ .done _ ?_, trivial⟩
  all_goals ev [eC, e14, eN, eI, eB, eD] at cc
  · omega
  · omega
  · exact ⟨h3, key h1 (by decide +kernel) (by decide +kernel) (by decide +kernel) ((h1.regs .r11 _ (by decide +kernel)).trans (pad (by omega))),
      (h1.regs .rdx (.lit 3) (by decide +kernel)).trans (r3 (by omega))⟩
  · exact rem_go hx hp ht (by decide) (by decide +kernel) (by decide) h3 (key h1 (by decide +kernel) (by decide +kernel) (by decide +kernel) ((h1.regs .r11 _ (by decide +kernel)).trans
      (pad (by omega)))) (h1.regs .rax (.lit 3) (by decide +kernel)) (h1.regs .rdx (.lit 0) (by decide +kernel))
  · omega
  · exact ((slice_ok m1 g2).1 cc.1).elim
  · exact rem_go hx hp ht (by decide) (by decide +kernel) (by decide) h3 (key h1 (by decide +kernel) (by decide +kernel) (by decide +kernel) ((h1.regs .r11 _ (by decide +kernel)).trans
      (buf (by omega)))) (h1.regs .rax (.lit 3) (by decide +kernel)) (h1.regs .rdx (.lit 0) (by decide +kernel))
  · exact ⟨h3, key h1 (by decide +kernel) (by decide +kernel) (by decide +kernel) ((h1.regs .r11 _ (by decide +kernel)).trans (buf (by omega))),
      (h1.regs .rdx (.lit 3) (by decide +kernel)).trans (r3 (by omega))⟩

/-- **The quad picked** (948): the rows' addresses in R9, R10, R11, RAX, the task's segment in RBX. -/
structure Quad [Kraken.Labels] (x : Cx) (P : PassModel) (W : FoldModel) (T : FoldEnv) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (t : Nat) (m : MachineData) : Prop extends
    QuadSt x P W T a v t m where
  rbx : reg m .rbx = BitVec.ofNat 64 (x.M.seg t)
  rdi : reg m .rdi = x.R.rd
  r9 : reg m .r9 = qPtr x a t 0
  r10 : reg m .r10 = qPtr x a t 1
  r11 : reg m .r11 = qPtr x a t 2
  rax : reg m .rax = qPtr x a t 3

/-- **The last row.** -/
theorem quad3_go (hx : FOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed code k) (ht : t < x.c.stop) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 927))
    (h : Picked x P W T a v t 3 st.data) (hdx : reg st.data .rdx = BitVec.ofNat 64 (3 % x.M.group)) :
    Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 948) ∧ Quad x P W T a v t s.data) st := by
  obtain ⟨-, -, -, n0, ng, -, -, -, -⟩ := hx.toOk.task ht
  obtain ⟨g1, g2⟩ := hx.inp.group
  obtain ⟨p1, p2⟩ := hx.pad ht
  obtain ⟨W1, hm, eN, ea, eC, e14, eI, eB⟩ := h.env hx hb ht
  have m1 := Nat.mod_lt 3 g1
  have eD : ((Sym.reg .rdx).eval (wenv st.data [(x.B, x.F)] [] 0)).toNat = 3 % x.M.group := (congrArg _ hdx).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega)))
  obtain ⟨pad, buf⟩ := qPtr_val (a := a) (t := t) ⟨g1, g2⟩ h.r8 ea eB eD
  have key : ∀ {S : SState} {s : MachineState}, Match (wenv st.data [(x.B, x.F)] [] 0) S s.data → writesWithin S [] = true → S.reg .rsp = some (.ptr 0 8) →
      stays S [.rbp, .r13, .r14, .r15, .rbx, .rdi, .r9, .r10, .r11] = true → reg s.data .rax = qPtr x a t 3 → Quad x P W T a v t s.data := fun h1 c1 c2 c3 hax ↦ by
    have s4 := stays_at h1 c3
    exact ⟨h.toQuadSt.keep hx ht ((h1.regs .rsp _ c2).trans h.rsp.symm) h1.df (quiet W1.wf h1 c1) fun r hr ↦ s4 r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto), (s4 _ (by simp)).trans h.rbx, (s4 _ (by simp)).trans h.rdi, (s4 _ (by simp)).trans (h.r9 (by decide)),
      (s4 _ (by simp)).trans (h.r10 (by decide)), (s4 _ (by simp)).trans (h.r11 (by decide)), hax⟩
  refine W1.walk hx.toOk.lift hp w927 (ret := 0) hpc hm (by ats) ⟨fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ .done _ ?_, fun s ⟨h1, cc, h3⟩ ↦ ?_,
    fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ .done _ ?_, trivial⟩
  all_goals ev [e14, eN, eI, eB, eD] at cc
  · omega
  · omega
  · exact ⟨h3, key h1 (by decide +kernel) (by decide +kernel) (by decide +kernel) ((h1.regs .rax _ (by decide +kernel)).trans (pad (by omega)))⟩
  · omega
  · exact ((slice_ok m1 g2).1 cc.1).elim
  · exact ⟨h3, key h1 (by decide +kernel) (by decide +kernel) (by decide +kernel) ((h1.regs .rax _ (by decide +kernel)).trans (buf (by omega)))⟩

/-- **The quad's four rows**, from 838. -/
theorem quad_go (hx : FOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed code k) (ht : t < x.c.stop) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 838))
    (h : QuadSt x P W T a v t st.data) (hax : reg st.data .rax = BitVec.ofNat 64 (x.M.seg t)) (hcx : reg st.data .rcx = BitVec.ofNat 64 x.M.group) :
    Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 948) ∧ Quad x P W T a v t s.data) st :=
  (quad0_go hx hb hp ht hpc h hax hcx).bindR fun _ ⟨p1, h1⟩ ↦ (quad1_go hx hb hp ht p1 h1).bindR fun _ ⟨p2, h2, d2⟩ ↦ (quad2_go hx hb hp ht p2 h2 d2).bindR fun _ ⟨p3, h3, d3⟩ ↦
    quad3_go hx hb hp ht p3 h3 d3

end

end ProverX64V3Clmul.KeccakGkr.Layer.FoldPass
