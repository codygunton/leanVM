module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.PathBack.Slow
public import ProverAsm.Runtime.X64.Topology.PathBack.PopWalks
public import ProverAsm.Heavy
-- The registers' indices, and the walks' states, which this file unfolds.
import all Kraken.X64.Semantics
import all ProverAsm.Runtime.X64.Topology.PathBack.PopWalks

/-!
# `PathBuf::pop` meets its contract

The function makes the `Components` of the whole path in its frame, takes its last component (`next_back`) and, unless
that is the root or none, cuts the vector to the length of what is left (`as_path`). It checks first that the cut is
between two characters (`slow_path`); if not, it stops at a panic. `at28`, `at34`, `at42` and `at51` are the states
after the callees, `Goal` what a run reaches.
-/

namespace ProverAsm.Runtime.Topo.PathBack.Pop

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt scratchRet_iff scratch_iff)
open ProverX64V3Clmul.Runtime.PathBufPop (code jumpTargets)

@[expose] public section

/-- The bytes the function writes for its caller: the vector's length. -/
abbrev G (m0 : MachineData) : BitVec 64 → Prop := InRange (reg m0 .rdi + BitVec.ofNat 64 16) 8

/-- The entry of `pop(self)`. -/
structure Pre [Kraken.Labels] (S : Nat) (p : BitVec 64) (n : Nat) (m : MachineData) : Prop where
  stk : StackOk m S
  df : m.df = false
  vec : Off S m (reg m .rdi) 24
  path : Off S m p n
  ptr : WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 8) 8 p.toNat
  len : WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 16) 8 n
  sep : 0 < n → Apart (reg m .rdi) 24 p n
  table : Utf8Table S m

/-- What the function says of the new length `n'`. -/
structure Len (n : Nat) (b : Nat → Nat) (n' : Nat) : Prop where
  le : n' ≤ n
  eq : n' = n → ∀ i < n, b i = 47 ∨ b i = 46
  name : ∀ s, 0 < s → s + 4 ≤ n → b s = 47 → (∀ i, s < i → i < n → b i ≠ 47) → n' ≤ s
  one : 3 ≤ n → (∀ i, 1 ≤ i → i < n → b i ≠ 47) → n' ≤ 1

/-- What the function's run reaches. -/
def Goal [Kraken.Labels] (S : Nat) (p : BitVec 64) (n : Nat) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ MemEff S (G m0) m0 st.data ∧
    ∃ n', WordAt st.data.dmem (reg m0 .rdi + BitVec.ofNat 64 16) 8 n' ∧ Len n (bts m0.dmem p) n') ∨ TopoStop st

/-- **Every state of the body**, before the length is written. -/
structure Bs (S : Nat) (m0 m : MachineData) : Prop where
  i : In S 176 NoG rs kp m0 m
  rsp : reg m .rsp = fr 176 m0 + 8#64
  rbp : reg m .rbp = fr 176 m0 + 168#64
  rbx : reg m .rbx = reg m0 .rdi

/-- **The call of `next_back`.** -/
structure Cn (S : Nat) (p : BitVec 64) (n R : Nat) (m0 m : MachineData) : Prop where
  i : In S 176 NoG rs kp m0 m
  rsp : reg m .rsp = fr 176 m0
  rbp : reg m .rbp = fr 176 m0 + 168#64
  rbx : reg m .rbx = reg m0 .rdi
  r14 : reg m .r14 = p
  r15 : (reg m .r15).toNat = n
  rdi : reg m .rdi = fr 176 m0 + BitVec.ofNat 64 16
  rsi : reg m .rsi = fr 176 m0 + BitVec.ofNat 64 72
  ptr : WordAt m.dmem (fr 176 m0 + BitVec.ofNat 64 72) 8 p.toNat
  len : WordAt m.dmem (fr 176 m0 + BitVec.ofNat 64 80) 8 n
  front : WordAt m.dmem (fr 176 m0 + BitVec.ofNat 64 128) 1 1
  back : WordAt m.dmem (fr 176 m0 + BitVec.ofNat 64 129) 1 2
  root : WordAt m.dmem (fr 176 m0 + BitVec.ofNat 64 130) 1 R
  r1 : R ≤ 1
  slash : R = 1 → 0 < n ∧ bts m0.dmem p 0 = 47

end

public section

section
variable {S : Nat} {p : BitVec 64} {n x : Nat} {m0 m : MachineData}

theorem fn0 (h : StackOk m0 S) (hS : 176 ≤ S) : Fn S 176 176 NoG [] m0 :=
  ⟨h, hS, Nat.le_refl _, fun _ h ↦ (nomatch h), fun _ hp ↦ hp.elim⟩

theorem fn (h : StackOk m0 S) (hS : 176 ≤ S) : Fn S 176 136 NoG rs m0 := (fn0 h hS).re (by decide) (by decide)

/-- The function where it writes the length. -/
theorem fnG [Kraken.Labels] (h : Pre S p n m0) (hS : 176 ≤ S) : Fn S 176 136 (G m0) rs m0 :=
  ⟨h.stk, hS, by decide, by decide, fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := inRange_off hq
    rw [addr_add]
    exact h.vec.2.2 _ (by omega)⟩

/-- The length's word. -/
theorem len_off [Kraken.Labels] (h : Pre S p n m0) : Off S m0 (reg m0 .rdi + BitVec.ofNat 64 16) 8 :=
  h.vec.part (by decide) (by decide)

/-- The path is not written. -/
theorem path_out [Kraken.Labels] (h : Pre S p n m0) : ∀ i < n, ¬ G m0 (p + BitVec.ofNat 64 i) := fun i hi hq ↦ by
  have h1 := h.vec.2.1
  have h2 := (Sym.inRange_iff (len_off h).2.1).mp hq
  unfold NoWrap at h1
  rw [toNat_add_of_lt (by omega)] at h2
  exact not_inRange_of_apart h.vec.2.1 h.path.2.1 (h.sep (by omega)) ((Sym.inRange_iff h1).mpr (by omega))
    (Hrk.inRange_at h.path.2.1 hi)

/-- The registers of the body, as the walks name them. -/
theorem Bs.regs [Kraken.Labels] (h : Bs S m0 m) {E : Env} {Os Rs : List (BitVec 64 × Nat)}
    (hE : EnvOf E m (regsOf 176 m0 Os Rs)) : AllOf (fun v : Reg64 × Sym ↦ m.regs.get64 v.1 = v.2.eval E) body :=
  ⟨h.rsp.trans (hE.ptr (r := 0) (o := 8) rfl rfl).symm, h.rbp.trans (hE.ptr (r := 0) (o := 168) rfl rfl).symm, trivial⟩

/-- The vector's address, from its length's. -/
theorem vec_ptr [Kraken.Labels] {E : Env} {Rs : List (BitVec 64 × Nat)}
    (hE : EnvOf E m (regsOf 176 m0 [(reg m0 .rdi + BitVec.ofNat 64 16, 8)] Rs)) :
    (Sym.ptr 1 (-16)).eval E = reg m0 .rdi := by
  show E.base 1 + BitVec.ofInt 64 (-16) = _
  rw [hE.base (r := 1) rfl, BitVec.add_assoc,
    show BitVec.ofNat 64 16 + BitVec.ofInt 64 (-16) = 0#64 from by decide, BitVec.add_zero]

end

section
variable [Host] {S S0 k : Nat} {p : BitVec 64} {n x R : Nat} {m0 : MachineData}

/-- **A return with the new length written.** -/
theorem ret_len {st st1 : MachineState} (h : In S 176 NoG rs kp m0 st.data) {E : Env} {L : SState}
    {Rs : List (BitVec 64 × Nat)}
    (hE : EnvOf E st.data (regsOf 176 m0 [(reg m0 .rdi + BitVec.ofNat 64 16, 8)] Rs)) (hm : Match E L st1.data)
    (h1 : In S 176 (G m0) rs kp m0 st1.data) (hx : exitChk L 176 rs kp = true)
    (hpc : st1.pc = Int64.ofBitVec ((Sym.load 0 176 8).eval E)) {v : Sym} (hv : (v.eval E).toNat = x)
    (hw : ∀ i < 8, findWrite 1 (0 + i) L.mem = some (v, i)) (hl : Len n (bts m0.dmem p) x) :
    Eventually (step1 Host.exe) (Goal S p n m0) st1 := by
  obtain ⟨h2, h3, h4⟩ := (h.mono fun _ hq ↦ hq.elim).done hE hm h1 hx hpc
  have h5 := word_written hm (r := 1) (o := 0) (n := 8) (b := reg m0 .rdi + BitVec.ofNat 64 16) (sz := 8) (hE.at_ rfl)
    (by decide) hw (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  rw [hv, show reg m0 .rdi + BitVec.ofNat 64 16 + BitVec.ofNat 64 0 = reg m0 .rdi + BitVec.ofNat 64 16 from
    BitVec.add_zero _] at h5
  exact .done _ (.inl ⟨h2, h3, h4, x, h5, hl⟩)

/-- The regions of a walk that writes the length and reads `Rs` of the path. -/
theorem walk_len (hp : NativeRustcX64.Placed code k) (hP : Pre S p n m0) (hS : 176 ≤ S) {st : MachineState}
    (h : In S 176 NoG rs kp m0 st.data) (Rs : List (BitVec 64 × Nat))
    (hRs : ∀ r ∈ Rs, (Off S m0 r.1 r.2 ∧ 0 < r.2) ∧ Apart (reg m0 .rdi + BitVec.ofNat 64 16) 8 r.1 r.2)
    {sizes ro cuts : List Nat} {i : Nat} {regs : List (Reg64 × Sym)} {als : List (Sym × Nat × Int)} {lv : List Leaf}
    (hw : run code jumpTargets cuts i (cutS sizes ro regs als) = some lv) (j : Nat)
    (hchk : lv.all (leafOk j [(0, 0, 136), (1, 0, 8)] kp) = true)
    (hsz : RegionsOk sizes (regsOf 176 m0 [(reg m0 .rdi + BitVec.ofNat 64 16, 8)] Rs))
    (hro : ro = List.range' 2 Rs.length) (hpc : st.pc = Host.addrOf (k + i))
    (hr : ∀ E, EnvOf E st.data (regsOf 176 m0 [(reg m0 .rdi + BitVec.ofNat 64 16, 8)] Rs) →
      AllOf (fun p ↦ st.data.regs.get64 p.1 = p.2.eval E) regs)
    (hal : ∀ E, EnvOf E st.data (regsOf 176 m0 [(reg m0 .rdi + BitVec.ofNat 64 16, 8)] Rs) →
      AllOf (fun p ↦ p.1.eval E = E.base p.2.1 + BitVec.ofInt 64 p.2.2) als) {Q : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ E st', EnvOf E st.data (regsOf 176 m0 [(reg m0 .rdi + BitVec.ofNat 64 16, 8)] Rs) →
      lf.Holds E k st' → In S 176 (G m0) rs kp m0 st'.data → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  refine (h.mono fun _ hq ↦ hq.elim).walk hp (fnG hP hS) [(reg m0 .rdi + BitVec.ofNat 64 16, 8)] Rs (fun r hr ↦ ?_)
    (List.pairwise_singleton _ _)
    (fun w hw r hr ↦ ?_) hw j [(1, 0, 8)] hchk hsz hro hpc hr hal (fun _ _ _ hw ↦ nomatch hw) (fun E hE q hq ↦ ?_)
    fun lf hlf E st' hE hh h1 _ ↦ cont lf hlf E st' hE hh h1
  · simp only [List.cons_append, List.nil_append, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact ⟨len_off hP, Nat.succ_pos _⟩
    · exact (hRs r hr).1
  · rw [List.mem_singleton] at hw
    subst hw
    exact (hRs r hr).2
  · have h2 := hE.lim (r := 1) rfl hq
    exact (Sym.inRange_iff (len_off hP).2.1).mpr (by omega)

/-- **After `slow_path`**: the cut, or the stop. -/
theorem at51 (hp : NativeRustcX64.Placed code k) (hP : Pre S p n m0) (hS : 176 ≤ S) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 51)) (h : Bs S m0 st.data) (h14 : (reg st.data .r14).toNat = x)
    (hl : Len n (bts m0.dmem p) x) : Eventually (step1 Host.exe) (Goal S p n m0) st := by
  refine walk_len hp hP hS h.i [] (fun _ hr ↦ nomatch hr) w51 72 (by decide) ⟨rfl, rfl, trivial⟩ rfl hpc
    (fun E hE ↦ ?_) (fun _ _ ↦ trivial) fun lf hlf E st1 hE ⟨hm, hc, hpc1⟩ h1 ↦ ?_
  · obtain ⟨g1, g2, -⟩ := h.regs hE
    exact ⟨g1, g2, h.rbx.trans (vec_ptr hE).symm, trivial⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · exact .done _ (.inr ⟨"_RNvNtCskADBYZwJmSU_4core9panicking9panic_fmt", by simp [topoStops], hpc1.1⟩)
  · exact ret_len h.i hE hm h1 (by decide) hpc1 (v := .reg .r14) (hE.regN h14) (by decide) hl

/-- **The call of `slow_path`.** -/
theorem slow_call (hp : NativeRustcX64.Placed code k) (hL : SlowPathSpec S0) (hP : Pre S p n m0) (hS : 176 + S0 ≤ S)
    {st : MachineState} {E : Env} (h : In S 176 NoG rs kp m0 st.data) (hsp : reg st.data .rsp = fr 176 m0)
    (hbp : reg st.data .rbp = fr 176 m0 + 168#64) (hbx : reg st.data .rbx = reg m0 .rdi) (hdi : reg st.data .rdi = p)
    (hsi : (reg st.data .rsi).toNat = n) (hdx : (reg st.data .rdx).toNat = x) (h14 : (reg st.data .r14).toNat = x)
    (hl : Len n (bts m0.dmem p) x) (hpc : Stop.Ok E k st (.call slowPathLabel 51)) :
    Eventually (step1 Host.exe) (Goal S p n m0) st := by
  have hS' : 176 ≤ S := Nat.le_trans (Nat.le_add_right 176 S0) hS
  have F := fn hP.stk hS'
  refine Eventually.bind (Spec.apply (hL p n x) hpc.1 ⟨h.stack F hsp hS, h.df, h.off F hsp hS hP.path, hdi, hsi, hdx,
    h.table F hsp hS hP.table fun _ _ ↦ not_false⟩) fun st' ⟨h1, h2, h3⟩ ↦ ?_
  exact at51 hp hP hS' (h1.trans hpc.2)
    ⟨h.call F hsp hS h3 (fun _ hq ↦ hq.elim) (by decide), h2.trans (congrArg (· + 8#64) hsp),
      (h3.saved.1 .rbp rfl).trans hbp, (h3.saved.1 .rbx rfl).trans hbx⟩
    ((congrArg BitVec.toNat (h3.saved.1 .r14 rfl)).trans h14) hl

/-- **The bytes around the cut.** -/
theorem at42 (hp : NativeRustcX64.Placed code k) (hL : SlowPathSpec S0) (hP : Pre S p n m0) (hS : 176 + S0 ≤ S) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 42)) (h : Bs S m0 st.data) (h14 : reg st.data .r14 = p)
    (h15 : (reg st.data .r15).toNat = n) (hdx : (reg st.data .rdx).toNat = x) (h0 : 0 < x) (hx : x < n)
    (hl : Len n (bts m0.dmem p) x) : Eventually (step1 Host.exe) (Goal S p n m0) st := by
  have hS' : 176 ≤ S := Nat.le_trans (Nat.le_add_right 176 S0) hS
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  refine walk_len hp hP hS' h.i [(p + BitVec.ofNat 64 y, 2)] (fun r hr ↦ ?_) w42 51 (by decide)
    ⟨rfl, rfl, rfl, trivial⟩ rfl hpc (fun E hE ↦ ?_) (fun E hE ↦ ⟨?_, ?_, trivial⟩)
    fun lf hlf E st1 hE ⟨hm, hc, hpc1⟩ h1 ↦ ?_
  · rw [List.mem_singleton] at hr
    subst hr
    have h2 := hP.path.part (o := y) (k := 2) (by omega) (by decide)
    refine ⟨⟨h2, Nat.two_pos⟩, apart_of_off (by decide) Nat.two_pos (len_off hP).2.1 h2.2.1 fun i hi hin ↦ ?_⟩
    obtain ⟨j, hj, he⟩ := inRange_off hin
    rw [addr_add p] at he
    exact path_out hP _ (by omega) (he ▸ Hrk.inRange_at (len_off hP).2.1 hi)
  · obtain ⟨g1, g2, -⟩ := h.regs hE
    exact ⟨g1, g2, h.rbx.trans (vec_ptr hE).symm, trivial⟩
  · show (Sym.bin .add .W64 (.bin .add .W64 (.reg .r14) (.reg .rdx)) (.lit 18446744073709551615)).eval E =
      E.base 2 + BitVec.ofInt 64 0
    rw [hE.base (r := 2) rfl, add64, add64, hE.regv, hE.regv, show st.data.regs.get64 .r14 = p from h14,
      show (Sym.lit 18446744073709551615).eval E = -1#64 from ofNat_ones (by decide), before p hdx]
    exact (BitVec.add_zero _).symm
  · show (Sym.bin .add .W64 (.reg .r14) (.reg .rdx)).eval E = E.base 2 + BitVec.ofInt 64 1
    rw [hE.base (r := 2) rfl, add64, hE.regv, hE.regv, show st.data.regs.get64 .r14 = p from h14,
      show st.data.regs.get64 .rdx = _ from eq_ofNat hdx]
    exact (addr_add p y 1).symm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl
  · exact ret_len h.i hE hm h1 (by decide) hpc1 (v := .reg .rdx) (hE.regN hdx) (by decide) hl
  · exact ret_len h.i hE hm h1 (by decide) hpc1 (v := .reg .rdx) (hE.regN hdx) (by decide) hl
  · refine slow_call hp hL hP hS (h.i.quiet (fn hP.stk hS') hE hm (by decide) h1.df) (hE.ptrR hm (r := 0) rfl rfl)
      ((hm.regs .rbp _ rfl).trans (hE.ptr (r := 0) (o := 168) rfl rfl)) ((hm.regs .rbx _ rfl).trans (vec_ptr hE))
      (((hm.regs .rdi _ rfl).trans (hE.regv .r14)).trans h14) ?_ (hE.keepN hm rfl hdx) ?_ hl hpc1
    · rw [show reg st1.data .rsi = _ from hm.regs .rsi _ rfl]
      exact hE.regN h15
    · rw [show reg st1.data .r14 = _ from hm.regs .r14 _ rfl]
      exact hE.regN hdx

/-- **After `as_path`**: the new length `x` is in RDX. -/
theorem at34 (hp : NativeRustcX64.Placed code k) (hL : SlowPathSpec S0) (hP : Pre S p n m0) (hS : 176 + S0 ≤ S) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 34)) (h : Bs S m0 st.data) (h14 : reg st.data .r14 = p)
    (h15 : (reg st.data .r15).toNat = n) (hdx : (reg st.data .rdx).toNat = x) (hx : x < n)
    (hl : Len n (bts m0.dmem p) x) : Eventually (step1 Host.exe) (Goal S p n m0) st := by
  have hS' : 176 ≤ S := Nat.le_trans (Nat.le_add_right 176 S0) hS
  refine walk_len hp hP hS' h.i [] (fun _ hr ↦ nomatch hr) w34 51 (by decide) ⟨rfl, rfl, trivial⟩ rfl hpc
    (fun E hE ↦ ?_) (fun _ _ ↦ trivial) fun lf hlf E st1 hE ⟨hm, hc, hpc1⟩ h1 ↦ ?_
  · obtain ⟨g1, g2, -⟩ := h.regs hE
    exact ⟨g1, g2, h.rbx.trans (vec_ptr hE).symm, trivial⟩
  have vd : ((Sym.reg .rdx).eval E).toNat = x := hE.regN hdx
  have v15 : ((Sym.reg .r15).eval E).toNat = n := hE.regN h15
  have e0 := above_val (env := E) (w := .W64) (w64 vd) (w64 v15)
  have e1 := eq_val (env := E) (w := .W64) (b := .lit 0) (w64 (and_self_toNat vd)) (w64 (lit_toNat (by decide)))
  have e3 : (SBool.not (.cmp .ult .W64 (.reg .rdx) (.reg .r15))).eval E = !decide (x < n) :=
    congrArg (!·) (ult_val (w := .W64) (w64 vd) (w64 v15))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl | rfl | rfl
  · have h2 := of_decide_eq_true (e0.symm.trans hc.1)
    omega
  · exact ret_len h.i hE hm h1 (by decide) hpc1 (v := .reg .rdx) vd (by decide) hl
  · exact ret_len h.i hE hm h1 (by decide) hpc1 (v := .reg .rdx) vd (by decide) hl
  · have h2 := e3.symm.trans hc.1
    rw [decide_eq_true hx] at h2
    exact absurd h2 (by decide)
  · have h2 := of_decide_eq_false (e1.symm.trans hc.2.2.1)
    exact at42 hp hL hP hS hpc1
      ⟨h.i.quiet (fn hP.stk hS') hE hm (by decide) h1.df, (hm.regs .rsp _ rfl).trans (hE.ptr (r := 0) (o := 8) rfl rfl),
        (hm.regs .rbp _ rfl).trans (hE.ptr (r := 0) (o := 168) rfl rfl), (hm.regs .rbx _ rfl).trans (vec_ptr hE)⟩
      ((hE.keepR hm rfl).trans h14) (hE.keepN hm rfl h15) (hE.keepN hm rfl hdx) (Nat.pos_of_ne_zero h2) hx hl

omit [Host] in
/-- `add $-7, %al; cmp $-8, %al`: the tags `7` to `254`. -/
theorem tag_test {t : Nat} (ht : t < 256) : (249 + t) % 256 < 248 ↔ 7 ≤ t ∧ t < 255 := by omega

/-- **After `next_back`**: the function returns, or takes what is left of the path. -/
theorem at28 (hp : NativeRustcX64.Placed code k) (hA : AsPathMem S0) (hL : SlowPathSpec S0) (hP : Pre S p n m0) (hS : 176 + S0 ≤ S)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 28)) (h : Bs S m0 st.data) (h14 : reg st.data .r14 = p)
    (h15 : (reg st.data .r15).toNat = n) {n' t : Nat} (hR : R ≤ 1) (hq : NextPost n (bts m0.dmem p) n' t)
    (hc : CompsAt st.data.dmem (fr 176 m0 + BitVec.ofNat 64 72) p n' 1 R)
    (ht : WordAt st.data.dmem (fr 176 m0 + BitVec.ofNat 64 16) 1 t) :
    Eventually (step1 Host.exe) (Goal S p n m0) st := by
  have hS' : 176 ≤ S := Nat.le_trans (Nat.le_add_right 176 S0) hS
  have F := fn hP.stk hS'
  have ht' : t < 256 := by rw [← ht.2]; exact wordOf_lt_pow _ _ 1
  refine h.i.walk hp F [] [] (fun _ hr ↦ nomatch hr) .nil (fun _ hr ↦ nomatch hr) w28 34 [] (by decide)
    ⟨rfl, trivial⟩ rfl hpc (fun E hE ↦ h.regs hE) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
    (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st1 hE ⟨hm, hcs, hpc1⟩ h1 hs ↦ ?_
  have vt := zext_val (hE.loadN (r := 0) rfl ht (Nat.lt_trans ht' (by decide))) ht'
  have e0 : (SBool.not (.cmp .ult .W8 (.bin .merge .W8 (.un (.zext .W8) .W32 (.load 0 16 1)) (.bin .add .W8
      (.lit 18446744073709551609) (.un (.zext .W8) .W32 (.load 0 16 1)))) (.lit 18446744073709551608))).eval E =
      !decide ((249 + t) % 256 < 248) :=
    congrArg (!·) (ult_val (w := .W8) (merge_mod (add8_mod (lit8 (x := 249) (by decide) (by decide)) (w8 vt ht')))
      (lit8 (x := 248) (by decide) (by decide)))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · -- The root or none: the vector stays.
    have h2 := e0.symm.trans hcs.1
    have h3 : ¬ (249 + t) % 256 < 248 := fun h3 ↦ by rw [decide_eq_true h3] at h2; exact absurd h2 (by decide)
    rw [tag_test ht'] at h3
    have h4 : t = 255 ∨ t = 6 := by have := hq.some; omega
    obtain ⟨h5, h6, h7⟩ := h.i.done (Os := []) (Rs := []) hE hm h1 (by decide) hpc1
    refine .done _ (.inl ⟨h5, h6, h7.mono fun _ hq ↦ hq.elim, n,
      h1.word F (len_off hP) (fun _ _ ↦ not_false) hP.len, Nat.le_refl n, fun _ ↦ hq.none (by omega),
      fun s h8 h9 h10 h11 ↦ ?_, fun h8 h9 ↦ ?_⟩)
    · have := (hq.name s h8 h9 h10 h11).1
      omega
    · have := (hq.one h8 h9).2
      omega
  · -- What is left of the path.
    have h2 := e0.symm.trans hcs.1
    have h3 : (249 + t) % 256 < 248 := by
      refine Classical.byContradiction fun h3 ↦ ?_
      rw [decide_eq_false h3] at h2
      exact absurd h2 (by decide)
    rw [tag_test ht'] at h3
    have h4 := hq.some
    have hn' : n' < n := by omega
    have hsp : reg st1.data .rsp = fr 176 m0 := hE.ptrR hm (r := 0) rfl rfl
    have hdi : reg st1.data .rdi = fr 176 m0 + BitVec.ofNat 64 72 :=
      (hm.regs .rdi _ rfl).trans (hE.ptr (r := 0) (o := 72) rfl rfl)
    have hc1 : CompsAt st1.data.dmem (fr 176 m0 + BitVec.ofNat 64 72) p n' 1 R := by
      obtain ⟨g1, g2, g3, g4⟩ := hc
      have e : ∀ o, fr 176 m0 + BitVec.ofNat 64 72 + BitVec.ofNat 64 o = fr 176 m0 + BitVec.ofNat 64 (72 + o) :=
        fun o ↦ addr_add _ _ _
      refine ⟨hE.wordKeep hm (r := 0) rfl (by decide) (by decide) g1, ?_, ?_, ?_⟩
      · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, e] at g2 ⊢
        exact hE.wordKeep hm (r := 0) rfl (by decide) (by decide) g2
      · rw [show (56#64 : BitVec 64) = BitVec.ofNat 64 56 from rfl, e] at g3 ⊢
        exact hE.wordKeep hm (r := 0) rfl (by decide) (by decide) g3
      · rw [show (58#64 : BitVec 64) = BitVec.ofNat 64 58 from rfl, e] at g4 ⊢
        exact hE.wordKeep hm (r := 0) rfl (by decide) (by decide) g4
    have hpath : Off S0 st1.data p n' :=
      ⟨fun i hi ↦ h1.kept _ (hP.path.1 i (by omega)), Nat.le_trans (Nat.add_le_add_left hq.le _) hP.path.2.1,
        fun i hi ↦ (h1.off F hsp hS hP.path).2.2 i (by omega)⟩
    refine Eventually.bind (Spec.apply (hA p n' 1 R) hpc1.1 ⟨h1.stack F hsp hS, h1.df,
      by rw [hdi]; exact h1.frameOff F hsp hS (by decide) (by decide) (by decide), hpath, by rw [hdi]; exact hc1, hR⟩)
      fun st2 ⟨h5, h6, h7, i, j, h8, h9, _, h10⟩ ↦ ?_
    refine at34 hp hL hP hS (h5.trans hpc1.2)
      ⟨h1.call F hsp hS h7 (fun _ hq ↦ hq.elim) (by decide), h6.trans (congrArg (· + 8#64) hsp),
        (h7.saved.1 .rbp rfl).trans ((hm.regs .rbp _ rfl).trans (hE.ptr (r := 0) (o := 168) rfl rfl)),
        (h7.saved.1 .rbx rfl).trans ((hE.keepR hm rfl).trans h.rbx)⟩
      ((h7.saved.1 .r14 rfl).trans ((hE.keepR hm rfl).trans h14))
      ((congrArg BitVec.toNat (h7.saved.1 .r15 rfl)).trans (hE.keepN hm rfl h15)) h10 (by omega)
      ⟨by omega, fun h11 ↦ by omega, fun s h11 h12 h13 h14 ↦ ?_, fun h11 h12 ↦ ?_⟩
    · have := (hq.name s h11 h12 h13 h14).2
      omega
    · have := (hq.one h11 h12).1
      omega

/-- **The call of `next_back`.** -/
theorem next_call (hp : NativeRustcX64.Placed code k) (hN : NextBackSpec S0) (hA : AsPathMem S0) (hL : SlowPathSpec S0)
    (hP : Pre S p n m0) (hS : 176 + S0 ≤ S) {st : MachineState} {E : Env} (h : Cn S p n R m0 st.data)
    (hpc : Stop.Ok E k st (.call nextBackLabel 28)) : Eventually (step1 Host.exe) (Goal S p n m0) st := by
  have hS' : 176 ≤ S := Nat.le_trans (Nat.le_add_right 176 S0) hS
  have F := fn hP.stk hS'
  have h1 := hP.stk.1
  have h2 := hP.stk.2.1
  have hsp := h.rsp
  have n16 := F.at_ (o := 16) (by decide)
  have n72 := F.at_ (o := 72) (by decide)
  have hout := h.i.frameOff F hsp hS (o := 16) (n := 56) (by decide) (by decide) (by decide)
  have hself := h.i.frameOff F hsp hS (o := 72) (n := 59) (by decide) (by decide) (by decide)
  have hbyte : ∀ i < n, bts st.data.dmem p i = bts m0.dmem p i := fun i hi ↦ by
    unfold bts bt
    rw [h.i.get F hP.path hi not_false]
  -- Bytes of this frame are apart from the path.
  have sep : ∀ {o N : Nat}, 0 < N → o + N ≤ 176 → NoWrap (fr 176 m0 + BitVec.ofNat 64 o) N → 0 < n →
      Apart (fr 176 m0 + BitVec.ofNat 64 o) N p n := fun {o N} hN ho hw h0 ↦ by
    refine apart_of_off hN h0 hw hP.path.2.1 fun j hj hin ↦ ?_
    obtain ⟨j', hj', he⟩ := inRange_off hin
    refine hP.path.2.2 j' hj' (he ▸ ?_)
    rw [addr_add, scratchRet_iff h1 h2, F.at_ (by omega)]
    omega
  have e : ∀ o, fr 176 m0 + BitVec.ofNat 64 72 + BitVec.ofNat 64 o = fr 176 m0 + BitVec.ofNat 64 (72 + o) :=
    fun o ↦ addr_add _ _ _
  have hpre : NextPre S0 p n R st.data := by
    refine ⟨h.i.stack F hsp hS, h.i.df, by rw [h.rdi]; exact hout, by rw [h.rsi]; exact hself,
      h.i.off F hsp hS hP.path, ?_, ?_, ?_, ?_, ?_, h.r1, fun h3 ↦ ?_⟩
    · rw [h.rdi, h.rsi]
      unfold Apart
      omega
    · rw [h.rdi]
      exact sep (by decide) (by decide) hout.2.1
    · rw [h.rsi]
      exact sep (by decide) (by decide) hself.2.1
    · rw [h.rsi]
      exact ⟨h.ptr, (e 8).symm ▸ h.len, (e 56).symm ▸ h.front, (e 58).symm ▸ h.root⟩
    · rw [h.rsi]
      exact (e 57).symm ▸ h.back
    · obtain ⟨h4, h5⟩ := h.slash h3
      exact ⟨h4, (hbyte 0 h4).trans h5⟩
  refine Eventually.bind (Spec.apply (hN p n R) hpc.1 hpre) fun st' ⟨h3, h4, h5, n', t, h6, h7, h8⟩ ↦ ?_
  have hG : ∀ v, NextG st.data v → (rspOf m0).toNat - 176 + 16 ≤ v.toNat ∧ v.toNat < (rspOf m0).toNat - 176 + 131 :=
    fun v hv ↦ by
      unfold NextG at hv
      rw [h.rdi, h.rsi, Sym.inRange_iff hout.2.1, Sym.inRange_iff hself.2.1, n16, n72] at hv
      omega
  have hrs : (rspOf st.data).toNat = (rspOf m0).toNat - 176 := (congrArg BitVec.toNat hsp).trans F.fr_toNat
  rw [h.rsi] at h7
  rw [h.rdi] at h8
  refine at28 hp hA hL hP hS (h3.trans hpc.2)
    ⟨h.i.call F hsp hS h5 (fun v hv ↦ .inl ?_) (by decide), h4.trans (congrArg (· + 8#64) hsp),
      (h5.saved.1 .rbp rfl).trans h.rbp, (h5.saved.1 .rbx rfl).trans h.rbx⟩ ((h5.saved.1 .r14 rfl).trans h.r14)
    ((congrArg BitVec.toNat (h5.saved.1 .r15 rfl)).trans h.r15) h.r1 (h6.congr hbyte) h7 h8
  · have := hG v hv
    unfold Low
    omega

/-- **The state at the call of `next_back`**, from a leaf that made the `Components`. -/
theorem Cn.of {st st1 : MachineState} {E : Env} {Os Rs : List (BitVec 64 × Nat)}
    (hE : EnvOf E st.data (regsOf 176 m0 Os Rs)) {L : SState} (hm : Match E L st1.data)
    (h1 : In S 176 NoG rs kp m0 st1.data) {vp vn vr : Sym} (hvp : vp.eval E = p) (hvn : (vn.eval E).toNat = n)
    (hvr : (vr.eval E).toNat = R) (hR : R ≤ 1) (hs : R = 1 → 0 < n ∧ bts m0.dmem p 0 = 47)
    (hbx : reg st1.data .rbx = reg m0 .rdi) (h14 : reg st1.data .r14 = p) (h15 : (reg st1.data .r15).toNat = n)
    (q1 : L.reg .rsp = some (.ptr 0 0)) (q2 : L.reg .rbp = some (.ptr 0 168)) (q3 : L.reg .rdi = some (.ptr 0 16))
    (q4 : L.reg .rsi = some (.ptr 0 72)) (w1 : ∀ i < 8, findWrite 0 (72 + i) L.mem = some (vp, i))
    (w2 : ∀ i < 8, findWrite 0 (80 + i) L.mem = some (vn, i)) (w3 : findWrite 0 128 L.mem = some (.lit 513, 0))
    (w4 : findWrite 0 129 L.mem = some (.lit 513, 1)) (w5 : ∀ i < 1, findWrite 0 (130 + i) L.mem = some (vr, i)) :
    Cn S p n R m0 st1.data := by
  have f1 := word_written hm (r := 0) (o := 72) (n := 8) (b := fr 176 m0) (sz := 184) (hE.at_ rfl) (by decide) w1
    (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have f2 := word_written hm (r := 0) (o := 80) (n := 8) (b := fr 176 m0) (sz := 184) (hE.at_ rfl) (by decide) w2
    (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have f3 := wordAt_get (byte_written hm (r := 0) (o := 128) (sz := 184) (b := fr 176 m0) (hE.at_ rfl) (by decide) w3)
  have f4 := wordAt_get (byte_written hm (r := 0) (o := 129) (sz := 184) (b := fr 176 m0) (hE.at_ rfl) (by decide) w4)
  have f5 := word_written hm (r := 0) (o := 130) (n := 1) (b := fr 176 m0) (sz := 184) (hE.at_ rfl) (by decide) w5
    (by rw [hvr]; exact Nat.lt_of_le_of_lt hR (by decide))
  rw [show (byteOf ((Sym.lit 513).eval E) 0).toNat = 1 from
    show (byteOf (BitVec.ofNat 64 513) 0).toNat = 1 by decide] at f3
  rw [show (byteOf ((Sym.lit 513).eval E) 1).toNat = 2 from
    show (byteOf (BitVec.ofNat 64 513) 1).toNat = 2 by decide] at f4
  rw [hvp] at f1
  rw [hvn] at f2
  rw [hvr] at f5
  exact
    { i := h1
      rsp := hE.ptrR hm (r := 0) rfl q1
      rbp := (hm.regs .rbp _ q2).trans (hE.ptr (r := 0) (o := 168) rfl rfl)
      rbx := hbx
      r14 := h14
      r15 := h15
      rdi := (hm.regs .rdi _ q3).trans (hE.ptr (r := 0) (o := 16) rfl rfl)
      rsi := (hm.regs .rsi _ q4).trans (hE.ptr (r := 0) (o := 72) rfl rfl)
      ptr := f1
      len := f2
      front := f3
      back := f4
      root := f5
      r1 := hR
      slash := hs }

/-- **A path that is not empty**: its first byte says whether it has a root. -/
theorem at13 (hp : NativeRustcX64.Placed code k) (hN : NextBackSpec S0) (hA : AsPathMem S0) (hL : SlowPathSpec S0)
    (hP : Pre S p n m0) (hS : 176 + S0 ≤ S) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 13))
    (h : Bs S m0 st.data) (h14 : reg st.data .r14 = p) (h15 : (reg st.data .r15).toNat = n) (h0 : 0 < n) :
    Eventually (step1 Host.exe) (Goal S p n m0) st := by
  have hS' : 176 ≤ S := Nat.le_trans (Nat.le_add_right 176 S0) hS
  have F := fn hP.stk hS'
  have hp0 : p + BitVec.ofNat 64 0 = p := BitVec.add_zero _
  refine h.i.walk hp F [] [(p, 1)] (fun r hr ↦ ?_) .nil (fun _ hr ↦ nomatch hr) w13 28 [] (by decide)
    ⟨rfl, rfl, trivial⟩ rfl hpc (fun E hE ↦ ?_) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
    (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st1 hE ⟨hm, hc, hpc1⟩ h1 hs ↦ ?_
  · rw [List.nil_append, List.mem_singleton] at hr
    subst hr
    have h2 := hP.path.part (o := 0) (k := 1) (by omega) (by decide)
    rw [hp0] at h2
    exact ⟨h2, Nat.one_pos⟩
  · obtain ⟨g1, g2, -⟩ := h.regs hE
    exact ⟨g1, g2, h14.trans (hE.ptr0 (r := 1) rfl).symm, trivial⟩
  rw [List.mem_singleton] at hlf
  subst hlf
  have b0 := h.i.pathByte F hP.path (fun _ _ ↦ not_false) hE (r := 1) (i := 0) (o := 0) (sz := 1) (by rw [hp0]; rfl)
    (by omega)
  have hr : ((Sym.un .trunc .W8 (.bin .merge .W8 (.reg .rax) (.ite (.cmp .eq .W8 (.load 1 0 1) (.lit 47)) (.lit 1)
      (.lit 0)))).eval E).toNat = if bts m0.dmem p 0 = 47 then 1 else 0 := by
    refine trunc_val (merge_mod ?_)
    show (if (SBool.cmp .eq .W8 (.load 1 0 1) (.lit 47)).eval E = true then BitVec.ofNat 64 1
      else BitVec.ofNat 64 0).toNat % 256 = _
    rw [eq_val (y := 47) (w8 b0 (bt_lt _ _)) (w8 (lit_toNat (by decide)) (by decide))]
    by_cases h2 : bts m0.dmem p 0 = 47
    · rw [ite_eq_left (decide_eq_true h2), ite_eq_left h2]
      rfl
    · rw [ite_eq_right (by rw [decide_eq_false h2]; decide), ite_eq_right h2]
      rfl
  refine next_call hp hN hA hL hP hS (Cn.of hE hm h1 (vp := .ptr 1 0) (vn := .reg .r15) (hE.ptr0 (r := 1) rfl)
    (hE.regN h15) hr (by split <;> decide) (fun h2 ↦ ⟨h0, ?_⟩) ((hE.keepR hm rfl).trans h.rbx)
    (hE.ptrR hm (r := 1) rfl rfl) (hE.keepN hm rfl h15) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide)) hpc1
  refine Classical.byContradiction fun h3 ↦ ?_
  rw [ite_eq_right h3] at h2
  exact absurd h2 (by decide)

/-- **The run from the entry.** -/
theorem run_ok (hp : NativeRustcX64.Placed code k) (hN : NextBackSpec S0) (hA : AsPathMem S0) (hL : SlowPathSpec S0)
    (hP : Pre S p n m0) (hS : 176 + S0 ≤ S) :
    Eventually (step1 Host.exe) (Goal S p n m0) ⟨m0, Host.addrOf (k + 0)⟩ := by
  have hS' : 176 ≤ S := Nat.le_trans (Nat.le_add_right 176 S0) hS
  have F := fn0 hP.stk hS'
  have h16 := hP.vec.part (o := 0) (k := 16) (by decide) (by decide)
  have hd0 : reg m0 .rdi + BitVec.ofNat 64 0 = reg m0 .rdi := BitVec.add_zero _
  rw [hd0] at h16
  refine (In.start (kp := kp) F hP.df).walk hp F (st := ⟨m0, Host.addrOf (k + 0)⟩)
    [(reg m0 .rdi + BitVec.ofNat 64 16, 8)]
    [(reg m0 .rdi, 16)] (fun r hr ↦ ?_) (List.pairwise_singleton _ _) (fun w hw r hr ↦ ?_) wEntry 28 [] (by decide)
    ⟨rfl, rfl, rfl, trivial⟩ rfl rfl (fun E hE ↦ ⟨?_, (hE.ptr0 (r := 2) rfl).symm, trivial⟩)
    (fun E hE ↦ ⟨?_, trivial⟩) (fun _ _ _ hw ↦ nomatch hw) (fun _ _ _ hq ↦ absurd hq inLim_nil)
    fun lf hlf E st1 hE ⟨hm, hc, hpc1⟩ h1 hs ↦ ?_
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨len_off hP, Nat.succ_pos _⟩
    · exact ⟨h16, Nat.succ_pos _⟩
  · rw [List.mem_singleton] at hw hr
    subst hw hr
    have h2 := hP.vec.2.1
    unfold NoWrap at h2
    unfold Apart
    show _ ∨ (reg m0 .rdi).toNat + 16 ≤ (reg m0 .rdi + BitVec.ofNat 64 16).toNat
    rw [toNat_add_of_lt (by omega)]
    omega
  · exact fr_top.symm.trans (hE.ptr (r := 0) (o := 176) rfl rfl).symm
  · show (Sym.ptr 2 16).eval E = E.base 1 + BitVec.ofInt 64 0
    refine (hE.ptr (r := 2) (o := 16) rfl rfl).trans ?_
    rw [hE.base (r := 1) rfl]
    exact (BitVec.add_zero _).symm
  have vp : (Sym.load 2 8 8).eval E = p := by
    rw [hE.load (r := 2) rfl hP.ptr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hn : n < 2 ^ 64 := by
    rw [← hP.len.2]
    exact Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)
  have vn : ((Sym.load 1 0 8).eval E).toNat = n :=
    hE.loadN (r := 1) rfl ((BitVec.add_zero (reg m0 .rdi + BitVec.ofNat 64 16)).symm ▸ hP.len) hn
  have e0 := eq_val (env := E) (w := .W64) (b := .lit 0) (w64 (and_self_toNat vn)) (w64 (lit_toNat (by decide)))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · refine next_call hp hN hA hL hP hS (Cn.of (R := 0) hE hm (h1.save (saves_written hE hm (by decide) (by decide)))
      (vp := .load 2 8 8) (vn := .load 1 0 8) (vr := .lit 0) vp vn (lit_toNat (by decide)) (by decide)
      (fun h2 ↦ absurd h2 (by decide)) (hE.ptrR hm (r := 2) rfl rfl) ((hm.regs .r14 _ rfl).trans vp) ?_ rfl rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)) hpc1
    rw [show reg st1.data .r15 = _ from hm.regs .r15 _ rfl]
    exact vn
  · have h2 := of_decide_eq_false (e0.symm.trans hc.1)
    refine at13 hp hN hA hL hP hS hpc1 ⟨h1.save (saves_written hE hm (by decide) (by decide)),
      (hm.regs .rsp _ rfl).trans (hE.ptr (r := 0) (o := 8) rfl rfl),
      (hm.regs .rbp _ rfl).trans (hE.ptr (r := 0) (o := 168) rfl rfl), hE.ptrR hm (r := 2) rfl rfl⟩
      ((hm.regs .r14 _ rfl).trans vp) ?_ (Nat.pos_of_ne_zero h2)
    rw [show reg st1.data .r15 = _ from hm.regs .r15 _ rfl]
    exact vn

end

/-- **`PathBuf::pop` meets its contract.** -/
theorem pop_spec [Host] {rt : Runtime} {k S S0 : Nat} (hp : NativeRustcX64.Placed code k) (hN : NextBackSpec S0) (hA : AsPathMem S0)
    (hL : SlowPathSpec S0) (hS : 176 + S0 ≤ S) : PopSpec rt S := by
  intro σ p cap n m0 ⟨h0, h1, h2, h3, h4, h5⟩
  rw [show Kraken.label! popLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  have hvec : Off S m0 (reg m0 .rdi) 24 := ⟨h1.1.1, h1.1.2.1, fun i hi ↦ (h1.1.2.2 i hi).2⟩
  -- The bytes written are the vector's.
  have hin : ∀ q, G m0 q → ∃ i < 24, q = reg m0 .rdi + BitVec.ofNat 64 i := fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := inRange_off hq
    exact ⟨16 + j, by omega, addr_add _ _ _⟩
  have hP : Pre S p n m0 :=
    { stk := h0.1.1.1
      df := h0.1.2.1
      vec := hvec
      path := ⟨h3.1, h3.2.1, fun i hi ↦ (h3.2.2 i hi).2⟩
      ptr := h2.2.1
      len := h2.2.2.1
      sep := h4
      table := h5 }
  have hd0 : reg m0 .rdi + BitVec.ofNat 64 0 = reg m0 .rdi := BitVec.add_zero _
  -- The vector's capacity and address stay.
  have word0 : ∀ {m1 : MachineData} {o v : Nat}, o + 8 ≤ 16 → WordAt m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 v →
      MemEff S (G m0) m0 m1 → WordAt m1.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 v := fun {m1 o v} ho hw h9 ↦
    hw.of_agree fun i hi ↦ h9.same _ fun hv ↦ by
      rw [addr_add] at hv
      rcases hv with hv | hv
      · exact hvec.2.2 (o + i) (by omega) (scr_ret h0.1.1.1 hv)
      · have h6 := hvec.2.1
        have h7 := (Sym.inRange_iff (len_off hP).2.1).mp hv
        unfold NoWrap at h6
        rw [toNat_add_of_lt (by omega), toNat_add_of_lt (by omega)] at h7
        omega
  refine Eventually.mono (run_ok hp hN hA hL hP hS) fun st h6 ↦ h6.imp_left fun ⟨h7, h8, h9, n', h10, h11⟩ ↦
    ⟨h7, h8, n', h9.eff h0 (fun q hq ↦ ?_) (fun l hl i hi hq ↦ ?_), ⟨?_, ?_, h10, ?_⟩, h11.le, fun h12
      ⟨i, hi, h13, h14⟩ ↦
      (h11.eq h12 i hi).elim h13 h14, h11.name, h11.one⟩
  · obtain ⟨i, hi, rfl⟩ := hin q hq
    exact ⟨h1.1.1 i hi, (h1.1.2.2 i hi).1⟩
  · obtain ⟨j, hj, he⟩ := hin _ hq
    exact h1.2 l hl i hi (he ▸ Hrk.inRange_at hvec.2.1 hj)
  · have h12 := h2.1
    rw [← hd0] at h12 ⊢
    exact word0 (by decide) h12 h9
  · exact word0 (o := 8) (by decide) h2.2.1 h9
  · exact Nat.le_trans h11.le h2.2.2.2

end

end ProverAsm.Runtime.Topo.PathBack.Pop
