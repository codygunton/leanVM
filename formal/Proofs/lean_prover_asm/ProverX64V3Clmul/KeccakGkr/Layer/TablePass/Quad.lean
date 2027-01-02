module

public import ProverX64V3Clmul.KeccakGkr.Layer.Pass.Quad
public import ProverX64V3Clmul.KeccakGkr.Layer.TablePass.Rows
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure1
public meta import ProverX64V3Clmul.KeccakGkr.Layer.TablePass.ClaimWalks
import ProverAsm.Heavy

/-!
# `Layer::table`'s pass closure: the rows of a task's quad (x86-64)

`quad_go`: from 478 to the weight's load (587), the addresses of the quad's four rows in the registers (`qPtr`). No slice check's panic is reached.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.TablePass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.Layer.Pass
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wenv add_off ldW ld ptr0 at0)
open ProverX64V3Clmul.KeccakGkr.Value (Win Win.walk Win.byte)

@[expose] public section

/-- **The first `i` rows of the quad picked**, in R9, R10, R11. -/
structure Picked [Kraken.Labels] (x : Cx) (T : TableEnv) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (t i : Nat) (m : MachineData) : Prop extends QuadSt x T a v t m where
  r8 : reg m .r8 = x.E.pads
  rsi : reg m .rsi = BitVec.ofNat 64 x.E.nPads
  rdi : reg m .rdi = x.R.rd
  r9 : 1 ≤ i → reg m .r9 = qPtr x a t 0
  r10 : 2 ≤ i → reg m .r10 = qPtr x a t 1
  r11 : 3 ≤ i → reg m .r11 = qPtr x a t 2

/-- The registers of `Picked`. -/
def pickRegs (i : Nat) : List Reg64 := [.rbx, .r14, .r15, .rcx, .r8, .rsi, .rdi] ++ [Reg64.r9, .r10, .r11].take i

/-- **The quad picked** (587): the rows' addresses in R9, R10, R11, RAX. -/
structure Quad [Kraken.Labels] (x : Cx) (T : TableEnv) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (t : Nat) (m : MachineData) : Prop extends RowsSt x T a v t m where
  rdi : reg m .rdi = x.R.rd
  r9 : reg m .r9 = qPtr x a t 0
  r10 : reg m .r10 = qPtr x a t 1
  r11 : reg m .r11 = qPtr x a t 2
  rax : reg m .rax = qPtr x a t 3

/-- The address of a row that the code picks: the padding row, or the row at the words `w` of the buffer. -/
def padE : Sym := .bin .add .W64 (.reg .r8) (.bin .mul .W64 (.bin .mul .W64 (.reg .r15) (.lit 4800)) (.lit 8))
def bufE (w : Sym) : Sym := .bin .add .W64 (.load 0 16 8) (.bin .mul .W64 w (.lit 8))

end

sym_walk w478 := run ProverSumsClosure1.code claimJt cuts 478 s478
sym_walk w498 := run ProverSumsClosure1.code claimJt cuts 498 frS
sym_walk w535 := run ProverSumsClosure1.code claimJt cuts 535 frS
sym_walk w566 := run ProverSumsClosure1.code claimJt cuts 566 frS

public section

variable [Host] {k : Nat} {x : Cx} {P : PassModel} {W : TableModel} {T : TableEnv} {slots dst : BitVec 64} {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {v : Fin 8 → ℕ → ℕ} {t i : Nat}

omit [Host] in
theorem Picked.keep [Kraken.Labels] (hx : TOk x P W T slots dst) (ht : t < x.c.stop) (hi : i ≤ 3) {m m' : MachineData} (h : Picked x T a v t i m) (h0 : At x a (lBlk x T a t) v t m')
    (h3 : ∀ q, m'.dmem.get? q = m.dmem.get? q) (h4 : ∀ r ∈ pickRegs i, reg m' r = reg m r) : Picked x T a v t i m' := by
  have c : ∀ r ∈ [Reg64.rbx, .r14, .r15, .rcx, .r8, .rsi, .rdi], reg m' r = reg m r := fun r hr ↦ h4 r (List.mem_append_left _ hr)
  refine ⟨⟨⟨h0, h.buf.agree hx.toOk (hx.task ht).2.2.1 fun q _ ↦ h3 q, (c _ (by simp)).trans h.rbx, (c _ (by simp)).trans h.r14, (c _ (by simp)).trans h.r15⟩, (c _ (by simp)).trans h.rcx⟩,
    (c _ (by simp)).trans h.r8, (c _ (by simp)).trans h.rsi, (c _ (by simp)).trans h.rdi, fun h' ↦ (h4 _ ?_).trans (h.r9 h'), fun h' ↦ (h4 _ ?_).trans (h.r10 h'),
    fun h' ↦ (h4 _ ?_).trans (h.r11 h')⟩
  all_goals interval_cases i <;> simp_all [pickRegs]

omit [Host] in
/-- **The padding row of the task's segment is there.** -/
theorem TOk.pad [Kraken.Labels] (hx : TOk x P W T slots dst) (ht : t < x.c.stop) : 4800 * x.M.seg t + 4800 ≤ x.E.nPads ∧ x.E.nPads < 2 ^ 64 := by
  have h1 := (hx.toOk.task ht).1
  have h2 : 4800 * x.M.segments ≤ x.E.nPads := hx.inp.lens.1
  have h3 : x.E.pads.toNat + 8 * x.E.nPads ≤ 2 ^ 64 := hx.inp.noWrap.2.2.2.2.2.2.2.2.2.2.2.2.1
  omega

/-- **A remainder**: 32 bits wide, of `c` by `group`. -/
theorem rem_go (hx : TOk x P W T slots dst) (hp : Placed ProverSumsClosure1.code k) (ht : t < x.c.stop) (hi : i ≤ 3) {j : Nat} (hc : ProverSumsClosure1.code[j]? = some (divDir .W32 .rcx))
    {c : Nat} (hc4 : c < 4) {st : MachineState} (hpc : st.pc = Host.addrOf (k + j)) (h : Picked x T a v t i st.data) (hax : reg st.data .rax = BitVec.ofNat 64 c)
    (hdx : reg st.data .rdx = 0) :
    Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + (j + 1)) ∧ Picked x T a v t i s.data ∧ reg s.data .rdx = BitVec.ofNat 64 (c % x.M.group)) st := by
  have g := hx.inp.group
  refine (div_go hp (.inl rfl) hc hpc hax h.rcx hdx (by omega) (by omega) g.1 fun _ ↦ ⟨by omega, by omega⟩).monoR fun s ⟨p1, _, e2, e3, e4, e5⟩ ↦
    ⟨p1, h.keep hx ht hi ⟨(e3 .rsp (by decide) (by decide)).trans h.rsp, e5.trans h.df, (e3 .rbp (by decide) (by decide)).trans h.rbp, h.body.same hx.toOk (Nat.le_of_lt ht) e4⟩ e4
      fun r hr ↦ e3 r ?_ ?_, e2⟩
  all_goals rintro rfl; interval_cases i <;> simp [pickRegs] at hr

/-- **What the walks of the picks share**: their window, the numbers in the registers and the locals, and the addresses. -/
theorem Picked.env (hx : TOk x P W T slots dst) (hb : Buf x bs a) (ht : t < x.c.stop) {m : MachineData} (h : Picked x T a v t i m) :
    Win (x.rd bs) (x.wr bs) m.dmem [(x.B, x.F)] [] ∧ ∃ E, wenv m [(x.B, x.F)] [] 0 = E ∧ Match E frS m ∧
      ((Sym.load 0 24 8).eval E).toNat = x.M.n t ∧ ((Sym.reg .rcx).eval E).toNat = x.M.group ∧ ((Sym.load 0 8 8).eval E).toNat = 4800 * x.M.group ∧
      ((Sym.reg .rsi).eval E).toNat = x.E.nPads ∧ ((Sym.reg .r15).eval E).toNat = x.M.seg t ∧
      (∀ n, ¬ n % x.M.group < x.M.n t → padE.eval E = qPtr x a t n) ∧
      ∀ n (w : Sym), n % x.M.group < x.M.n t → (w.eval E).toNat = 4800 * (n % x.M.group) → (bufE w).eval E = qPtr x a t n := by
  obtain ⟨n1, n2, n3, -⟩ := hx.task ht
  have p := hx.pad ht
  refine ⟨h.toAt.win hx hb, _, rfl, frM hx h.rsp, h.body.mem.loadN (by simp [lBlk]) (by omega), ?_, h.body.mem.loadN (by simp [lBlk, lLoop]) (by omega), ?_, ?_, fun n hn ↦ ?_, fun n w hn hw ↦ ?_⟩
  · exact (congrArg _ h.rcx).trans ((BitVec.toNat_ofNat _ _).trans (by omega))
  · exact (congrArg _ h.rsi).trans ((BitVec.toNat_ofNat _ _).trans (by omega))
  · exact (congrArg _ h.r15).trans ((BitVec.toNat_ofNat _ _).trans (by omega))
  · unfold qPtr padE
    rw [ite_eq_right hn]
    refine (ProverAsm.Bus.X64.Sort.ev_add _ _).trans (congrArg₂ (· + ·) h.r8 (BitVec.eq_of_toNat_eq ?_))
    have e : ((Sym.reg .r15).eval (wenv m [(x.B, x.F)] [] 0)).toNat = _ := (congrArg _ h.r15).trans (BitVec.toNat_ofNat _ _)
    rw [tn_mul, tn_mul, e, tn_lit, tn_lit, BitVec.toNat_ofNat]
    omega
  · unfold qPtr bufE
    rw [ite_eq_left hn]
    refine (ProverAsm.Bus.X64.Sort.ev_add _ _).trans (congrArg₂ (· + ·) (h.body.mem.load (v := a) (by simp [lBlk, lLoop])) (BitVec.eq_of_toNat_eq ?_))
    rw [tn_mul, hw, tn_lit, BitVec.toNat_ofNat]
    omega

/-- **The first row.** -/
theorem quad0_go (hx : TOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed ProverSumsClosure1.code k) (ht : t < x.c.stop) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 478))
    (h : QuadSt x T a v t st.data) : Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 498) ∧ Picked x T a v t 1 s.data) st := by
  obtain ⟨n1, n2, n3, -⟩ := hx.task ht
  have hle := Nat.le_of_lt ht
  obtain ⟨R1, e1⟩ := hx.toOk.foldR (some a)
  obtain ⟨-, -, -, -, a4, a5, a6, -⟩ := e1 _ _ h.body.mem
  have W1 : Win (x.rd bs) (x.wr bs) st.data.dmem [(x.B, x.F), (x.E.fold, 80)] [1] :=
    h.body.mem.win hx.toOk hb.opt (rs := [(.loc, x.B, x.F), (.fix, x.E.fold, 80)]) ⟨hx.toOk.locR, R1, trivial⟩ rfl
  have hm : Match (wenv st.data [(x.B, x.F), (x.E.fold, 80)] [1] 0) s478 st.data := match_ofMachine_ro ⟨hx.hF.symm, rfl, trivial⟩ ⟨h.rsp, h.rbx.trans (ptr0 _).symm, trivial⟩
    trivial trivial trivial
  have wf := W1.wf (ret := 0)
  have f32 : (Sym.load 1 32 8).eval (wenv st.data [(x.B, x.F), (x.E.fold, 80)] [1] 0) = x.E.pads := ldW (b := x.E.fold) rfl a4
  have f40 : (Sym.load 1 40 8).eval (wenv st.data [(x.B, x.F), (x.E.fold, 80)] [1] 0) = BitVec.ofNat 64 x.E.nPads := ld (b := x.E.fold) rfl a5
  have f48 : (Sym.load 1 48 8).eval (wenv st.data [(x.B, x.F), (x.E.fold, 80)] [1] 0) = x.R.rd := ldW (b := x.E.fold) rfl a6
  have fa : (Sym.load 0 16 8).eval (wenv st.data [(x.B, x.F), (x.E.fold, 80)] [1] 0) = a := h.body.mem.load (by simp [lBlk, lLoop])
  have eC : ((Sym.reg .rcx).eval (wenv st.data [(x.B, x.F), (x.E.fold, 80)] [1] 0)).toNat = x.M.group := (congrArg _ h.rcx).trans ((BitVec.toNat_ofNat _ _).trans (by omega))
  have eN : ((Sym.load 0 24 8).eval (wenv st.data [(x.B, x.F), (x.E.fold, 80)] [1] 0)).toNat = x.M.n t := h.body.mem.loadN (by simp [lBlk]) (by omega)
  have eG : ((Sym.load 0 8 8).eval (wenv st.data [(x.B, x.F), (x.E.fold, 80)] [1] 0)).toNat = 4800 * x.M.group := h.body.mem.loadN (by simp [lBlk, lLoop]) (by omega)
  have hbx : (Sym.ptr 1 0).eval (wenv st.data [(x.B, x.F), (x.E.fold, 80)] [1] 0) = reg st.data .rbx := (ptr0 _).trans h.rbx.symm
  refine W1.walk hx.toOk.lift hp w478 (ret := 0) hpc hm (by ats) ?_
  generalize hE : wenv st.data [(x.B, x.F), (x.E.fold, 80)] [1] 0 = E at hm f32 f40 f48 fa eC eN eG hbx ⊢
  refine ⟨fun s ⟨k1, cc, _⟩ ↦ ?_, fun s ⟨k1, cc, _⟩ ↦ ?_, fun s ⟨k1, cc, _⟩ ↦ ?_, fun s ⟨k1, cc, _⟩ ↦ ?_, fun s ⟨k1, cc, k3⟩ ↦ .done _ ⟨k3, ?_⟩, fun s ⟨k1, cc, _⟩ ↦ ?_, trivial⟩
  case refine_5 =>
    have q : ∀ q, s.data.dmem.get? q = st.data.dmem.get? q := quiet wf (hE ▸ k1) (by decide +kernel)
    have st1 := stays_at (hE ▸ k1) (L := [.rbp, .rcx, .r14, .r15]) (by decide +kernel)
    have e9 : reg s.data .r9 = qPtr x a t 0 := (k1.regs .r9 (.load 0 16 8) (by decide +kernel)).trans (fa.trans (by
      unfold qPtr; rw [Nat.zero_mod, ite_eq_left (by omega)]; exact (BitVec.add_zero _).symm))
    have e1 : rspOf s.data = x.B + 8#64 := by subst hE; exact k1.regs .rsp (.ptr 0 8) (by decide +kernel)
    exact ⟨⟨⟨⟨e1, k1.df.trans (hE ▸ h.df), (st1 _ (by simp)).trans h.rbp, h.body.same hx.toOk hle q⟩, h.buf.agree hx.toOk n3 fun q' _ ↦ q q',
      (k1.regs .rbx (.ptr 1 0) (by decide +kernel)).trans (hbx.trans h.rbx), (st1 _ (by simp)).trans h.r14, (st1 _ (by simp)).trans h.r15⟩, (st1 _ (by simp)).trans h.rcx⟩,
      (k1.regs .r8 (.load 1 32 8) (by decide +kernel)).trans f32, (k1.regs .rsi (.load 1 40 8) (by decide +kernel)).trans f40,
      (k1.regs .rdi (.load 1 48 8) (by decide +kernel)).trans f48, fun _ ↦ e9, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
  all_goals
    exfalso
    ev [eC, eN, eG] at cc
    omega

/-- **The second row.** -/
theorem quad1_go (hx : TOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed ProverSumsClosure1.code k) (ht : t < x.c.stop) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 498))
    (h : Picked x T a v t 1 st.data) :
    Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 535) ∧ Picked x T a v t 2 s.data ∧ reg s.data .rdx = BitVec.ofNat 64 (2 % x.M.group)) st := by
  obtain ⟨-, g2, n3, -⟩ := hx.task ht
  obtain ⟨n1, -⟩ := hx.task ht
  obtain ⟨g1, g4⟩ := hx.inp.group
  have hle := Nat.le_of_lt ht
  obtain ⟨p1, p2⟩ := hx.pad ht
  obtain ⟨W1, E, hE, hm, eN, eC, eL, eI, eS, pad, buf⟩ := h.env hx hb ht
  obtain ⟨o1, o2⟩ := one_val eC g1
  have m1 := Nat.mod_lt 1 g1
  have key : ∀ {S : SState} {s : MachineState}, Match E S s.data → writesWithin S [] = true → bodyOk S (pickRegs 1) = true →
      reg s.data .r10 = qPtr x a t 1 → Picked x T a v t 2 s.data := fun k1 c1 c2 h10 ↦ by
    obtain ⟨A, q, kp⟩ := h.toAt.still hx hle W1.wf (hE ▸ k1) c1 c2
    have K := h.keep hx ht (by decide) A q kp
    exact { K with r9 := fun _ ↦ K.r9 (by decide), r10 := fun _ ↦ h10, r11 := fun h ↦ absurd h (by decide) }
  have r2 : 2 < x.M.group → (BitVec.ofNat 64 2 : BitVec 64) = BitVec.ofNat 64 (2 % x.M.group) := fun h ↦ by rw [Nat.mod_eq_of_lt h]
  have e1 : 1 % x.M.group = 1 := Nat.mod_eq_of_lt (by omega)
  have b1 := buf 1 one48T (by omega) o2
  rw [e1] at o1 o2
  unfold oneT at o1
  unfold one48T at o2 b1
  refine W1.walk hx.toOk.lift hp w498 (ret := 0) hpc (hE ▸ hm) (by ats) ?_
  rw [hE]
  refine ⟨fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ ?_,
    fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ .done _ ?_, trivial⟩
  all_goals ev [eC, eL, eN, eI, eS, o1, o2] at cc
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact rem_go hx hp ht (by decide) (by decide +kernel) (by decide) h3 (key h1 (by decide +kernel) (by decide +kernel) ((h1.regs .r10 _ (by decide +kernel)).trans b1))
      (h1.regs .rax (.lit 2) (by decide +kernel)) (h1.regs .rdx (.lit 0) (by decide +kernel))
  · exact ⟨h3, key h1 (by decide +kernel) (by decide +kernel) ((h1.regs .r10 _ (by decide +kernel)).trans b1), (h1.regs .rdx (.lit 2) (by decide +kernel)).trans (r2 (by omega))⟩

/-- **The third row.** -/
theorem quad2_go (hx : TOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed ProverSumsClosure1.code k) (ht : t < x.c.stop) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 535))
    (h : Picked x T a v t 2 st.data) (hdx : reg st.data .rdx = BitVec.ofNat 64 (2 % x.M.group)) :
    Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 566) ∧ Picked x T a v t 3 s.data ∧ reg s.data .rdx = BitVec.ofNat 64 (3 % x.M.group)) st := by
  obtain ⟨n1, g2, n3, -⟩ := hx.task ht
  obtain ⟨g1, g4⟩ := hx.inp.group
  have hle := Nat.le_of_lt ht
  obtain ⟨p1, p2⟩ := hx.pad ht
  obtain ⟨W1, E, hE, hm, eN, eC, eL, eI, eS, pad, buf⟩ := h.env hx hb ht
  have m1 := Nat.mod_lt 2 g1
  have eD : ((Sym.reg .rdx).eval E).toNat = 2 % x.M.group := hE ▸ (congrArg _ hdx).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega)))
  have key : ∀ {S : SState} {s : MachineState}, Match E S s.data → writesWithin S [] = true → bodyOk S (pickRegs 2) = true →
      reg s.data .r11 = qPtr x a t 2 → Picked x T a v t 3 s.data := fun k1 c1 c2 h11 ↦ by
    obtain ⟨A, q, kp⟩ := h.toAt.still hx hle W1.wf (hE ▸ k1) c1 c2
    have K := h.keep hx ht (by decide) A q kp
    exact { K with r9 := fun _ ↦ K.r9 (by decide), r10 := fun _ ↦ K.r10 (by decide), r11 := fun _ ↦ h11 }
  have r3 : 3 < x.M.group → (BitVec.ofNat 64 3 : BitVec 64) = BitVec.ofNat 64 (3 % x.M.group) := fun h ↦ by rw [Nat.mod_eq_of_lt h]
  have b1 := buf 2 (.bin .mul .W64 (.reg .rdx) (.lit 4800))
  have b2 : ((Sym.bin .mul .W64 (.reg .rdx) (.lit 4800)).eval E).toNat = 4800 * (2 % x.M.group) := by rw [tn_mul, eD, tn_lit]; omega
  refine W1.walk hx.toOk.lift hp w535 (ret := 0) hpc (hE ▸ hm) (by ats) ?_
  rw [hE]
  refine ⟨fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ .done _ ?_, fun s ⟨h1, cc, h3⟩ ↦ ?_,
    fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ .done _ ?_, trivial⟩
  all_goals ev [eC, eL, eN, eI, eS, eD] at cc
  · omega
  · omega
  · exact ⟨h3, key h1 (by decide +kernel) (by decide +kernel) ((h1.regs .r11 _ (by decide +kernel)).trans (pad 2 (by omega))), (h1.regs .rdx (.lit 3) (by decide +kernel)).trans (r3 (by omega))⟩
  · exact rem_go hx hp ht (by decide) (by decide +kernel) (by decide) h3 (key h1 (by decide +kernel) (by decide +kernel) ((h1.regs .r11 _ (by decide +kernel)).trans (pad 2 (by omega))))
      (h1.regs .rax (.lit 3) (by decide +kernel)) (h1.regs .rdx (.lit 0) (by decide +kernel))
  · omega
  · exact ((slice_ok m1 g4).1 cc.1).elim
  · exact rem_go hx hp ht (by decide) (by decide +kernel) (by decide) h3 (key h1 (by decide +kernel) (by decide +kernel) ((h1.regs .r11 _ (by decide +kernel)).trans (b1 (by omega) b2)))
      (h1.regs .rax (.lit 3) (by decide +kernel)) (h1.regs .rdx (.lit 0) (by decide +kernel))
  · exact ⟨h3, key h1 (by decide +kernel) (by decide +kernel) ((h1.regs .r11 _ (by decide +kernel)).trans (b1 (by omega) b2)), (h1.regs .rdx (.lit 3) (by decide +kernel)).trans (r3 (by omega))⟩

/-- **The last row.** -/
theorem quad3_go (hx : TOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed ProverSumsClosure1.code k) (ht : t < x.c.stop) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 566))
    (h : Picked x T a v t 3 st.data) (hdx : reg st.data .rdx = BitVec.ofNat 64 (3 % x.M.group)) :
    Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 587) ∧ Quad x T a v t s.data) st := by
  obtain ⟨n1, g2, n3, -⟩ := hx.task ht
  obtain ⟨g1, g4⟩ := hx.inp.group
  have hle := Nat.le_of_lt ht
  obtain ⟨p1, p2⟩ := hx.pad ht
  obtain ⟨W1, E, hE, hm, eN, eC, eL, eI, eS, pad, buf⟩ := h.env hx hb ht
  have m1 := Nat.mod_lt 3 g1
  have eD : ((Sym.reg .rdx).eval E).toNat = 3 % x.M.group := hE ▸ (congrArg _ hdx).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega)))
  have key : ∀ {S : SState} {s : MachineState}, Match E S s.data → writesWithin S [] = true → bodyOk S [.rbx, .r14, .r15, .rdi, .r9, .r10, .r11] = true →
      reg s.data .rax = qPtr x a t 3 → Quad x T a v t s.data := fun k1 c1 c2 hax ↦ by
    obtain ⟨A, q, kp⟩ := h.toAt.still hx hle W1.wf (hE ▸ k1) c1 c2
    exact ⟨⟨A, h.buf.agree hx.toOk n3 fun q' _ ↦ q q', (kp _ (by simp)).trans h.rbx, (kp _ (by simp)).trans h.r14, (kp _ (by simp)).trans h.r15⟩, (kp _ (by simp)).trans h.rdi, (kp _ (by simp)).trans (h.r9 (by decide)),
      (kp _ (by simp)).trans (h.r10 (by decide)), (kp _ (by simp)).trans (h.r11 (by decide)), hax⟩
  have b1 := buf 3 (.bin .mul .W64 (.reg .rdx) (.lit 4800))
  have b2 : ((Sym.bin .mul .W64 (.reg .rdx) (.lit 4800)).eval E).toNat = 4800 * (3 % x.M.group) := by rw [tn_mul, eD, tn_lit]; omega
  refine W1.walk hx.toOk.lift hp w566 (ret := 0) hpc (hE ▸ hm) (by ats) ?_
  rw [hE]
  refine ⟨fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ .done _ ?_, fun s ⟨h1, cc, h3⟩ ↦ ?_,
    fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ .done _ ?_, trivial⟩
  all_goals ev [eC, eL, eN, eI, eS, eD] at cc
  · omega
  · omega
  · exact ⟨h3, key h1 (by decide +kernel) (by decide +kernel) ((h1.regs .rax _ (by decide +kernel)).trans (pad 3 (by omega)))⟩
  · omega
  · exact ((slice_ok m1 g4).1 cc.1).elim
  · exact ⟨h3, key h1 (by decide +kernel) (by decide +kernel) ((h1.regs .rax _ (by decide +kernel)).trans (b1 (by omega) b2))⟩

/-- **The quad's four rows**, from 478. -/
theorem quad_go (hx : TOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed ProverSumsClosure1.code k) (ht : t < x.c.stop) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 478))
    (h : QuadSt x T a v t st.data) : Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 587) ∧ Quad x T a v t s.data) st :=
  (quad0_go hx hb hp ht hpc h).bindR fun _ ⟨p1, h1⟩ ↦ (quad1_go hx hb hp ht p1 h1).bindR fun _ ⟨p2, h2, d2⟩ ↦ (quad2_go hx hb hp ht p2 h2 d2).bindR fun _ ⟨p3, h3, d3⟩ ↦
    quad3_go hx hb hp ht p3 h3 d3

end

end ProverX64V3Clmul.KeccakGkr.Layer.TablePass
