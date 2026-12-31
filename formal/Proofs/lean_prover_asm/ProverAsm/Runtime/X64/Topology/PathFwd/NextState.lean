module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.PathFwd.Kit
public import ProverAsm.Runtime.X64.Topology.PathFwd.Contract
public import ProverAsm.Runtime.X64.Topology.PathFwd.NextWalks

/-!
# `<Components as Iterator>::next`: the state between two walks

`Loc m0 m f s`: a state of the body with `s` bytes taken off the path so far, and `front` at `f`. `nwalk`: a walk from
such a state, one goal per leaf. `Loc.keep` and `Loc.move`: the state at a leaf that leaves the `Components`, or takes
bytes off the path. `ret`: the return.
-/

namespace ProverAsm.Runtime.Topo.PathNext

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverAsm.Runtime.Topo.PathBack hiding NextPre NextG
open ProverAsm.Runtime.Topo.PathFwd
open ProverX64V3Clmul.Runtime.PathNext (code jumpTargets)

@[expose] public section

/-- The caller's registers that the function saves, by their place in the frame. -/
def rs : List (Nat × Reg64) := [(16, .rbx), (24, .rbp)]

/-- The callee-saved registers it never uses. -/
def kp : List Reg64 := [.r12, .r13, .r14, .r15]

/-- What it writes for its caller. -/
def Os (m0 : MachineData) : List (BitVec 64 × Nat) := [(reg m0 .rdi, 24), (reg m0 .rsi, 59)]

/-- The same, in the walks' regions. -/
def lims : List (Nat × Nat × Nat) := [(1, 0, 24), (2, 0, 16), (2, 56, 57)]

/-- What the function's run reaches. -/
def Goal [Host] (S : Nat) (p : BitVec 64) (n : Nat) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ MemEff S (NextG m0) m0 st.data ∧
    NextRes m0.dmem st.data.dmem (reg m0 .rdi) (reg m0 .rsi) p n) ∨ TopoStop st

/-- **A state of the body**: `s` bytes off the path, `front` at `f`. -/
structure Loc (S : Nat) (p : BitVec 64) (n : Nat) (m0 m : MachineData) (f s : Nat) : Prop where
  in_ : In S 32 (NextG m0) rs kp m0 m
  rsp : reg m .rsp = fr 32 m0 + BitVec.ofNat 64 8
  rbp : reg m .rbp = fr 32 m0 + BitVec.ofNat 64 24
  rdi : reg m .rdi = reg m0 .rdi
  rsi : reg m .rsi = reg m0 .rsi
  ptr : WordAt m.dmem (reg m0 .rsi) 8 (p + BitVec.ofNat 64 s).toNat
  len : WordAt m.dmem (reg m0 .rsi + 8#64) 8 (n - s)
  front : WordAt m.dmem (reg m0 .rsi + 56#64) 1 f
  le : s ≤ n
  ord : PathOrd m0.dmem p n → PathOrd m0.dmem (p + BitVec.ofNat 64 s) (n - s)

/-- The body's registers at a leaf. -/
def bodyChk (L : SState) : Bool :=
  L.reg .rsp == some (.ptr 0 8) && L.reg .rbp == some (.ptr 0 24) && L.reg .rdi == some (.ptr 1 0) &&
    L.reg .rsi == some (.ptr 2 0)

/-- A leaf that did not write the `Components`. -/
def keepChk (L : SState) : Bool :=
  bodyChk L && decide (firstOverlap 2 0 8 L.mem = none) && decide (firstOverlap 2 8 8 L.mem = none) &&
    decide (firstOverlap 2 56 1 L.mem = none)

/-- A window of the path. -/
def Win (p : BitVec 64) (n : Nat) (Rs : List (BitVec 64 × Nat)) : Prop :=
  ∀ r ∈ Rs, ∃ o, r.1 = p + BitVec.ofNat 64 o ∧ 0 < r.2 ∧ o + r.2 ≤ n

end

public section

section
variable {S : Nat} {p : BitVec 64} {n f0 h0 : Nat} {m0 m m1 : MachineData} {f s : Nat}

/-! ## The entry's facts -/

/-- What the function writes for its caller, as bytes of its two objects. -/
theorem g_off {q : BitVec 64} (hq : NextG m0 q) :
    (∃ i < 24, q = reg m0 .rdi + BitVec.ofNat 64 i) ∨ ∃ i < 59, q = reg m0 .rsi + BitVec.ofNat 64 i := by
  rcases hq with hq | hq | hq
  · exact .inl (inRange_off hq)
  · obtain ⟨i, hi, he⟩ := inRange_off hq
    exact .inr ⟨i, by omega, he⟩
  · obtain ⟨i, hi, he⟩ := inRange_off hq
    exact .inr ⟨56 + i, by omega, he.trans (addr_add _ 56 i)⟩

/-- The function's frame. -/
theorem fn (h : NextPre S p n f0 h0 m0) : Fn S 32 16 (NextG m0) rs m0 where
  stk := h.stk
  le := h.le
  lo_le := by decide
  off := by decide
  out := fun q hq ↦ by
    rcases g_off hq with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact h.out.2.2 i hi
    · exact h.self.2.2 i hi

/-- The path is not written. -/
theorem path_off (h : NextPre S p n f0 h0 m0) {i : Nat} (hi : i < n) : ¬ NextG m0 (p + BitVec.ofNat 64 i) := fun hq ↦ by
  rcases g_off hq with ⟨j, hj, he⟩ | ⟨j, hj, he⟩
  · exact h.sepOut i hi (he ▸ Hrk.inRange_at h.out.2.1 hj)
  · exact h.sepSelf i hi (he ▸ Hrk.inRange_at h.self.2.1 hj)

/-- The path's bytes are the entry's. -/
theorem path_byte (h : NextPre S p n f0 h0 m0) (hI : In S 32 (NextG m0) rs kp m0 m) {i : Nat} (hi : i < n) :
    m.dmem.get? (p + BitVec.ofNat 64 i) = m0.dmem.get? (p + BitVec.ofNat 64 i) :=
  hI.get (fn h) h.path hi (path_off h hi)

theorem n_lt (h : NextPre S p n f0 h0 m0) : n < 2 ^ 64 := word_lt h.comps.len

/-- The regions of a walk. -/
theorem win_ok (h : NextPre S p n f0 h0 m0) {Rs : List (BitVec 64 × Nat)} (hw : Win p n Rs) :
    (∀ r ∈ Os m0 ++ Rs, Off S m0 r.1 r.2 ∧ 0 < r.2) ∧ (Os m0).Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) ∧
      ∀ w ∈ Os m0, ∀ r ∈ Rs, Apart w.1 w.2 r.1 r.2 := by
  refine ⟨fun r hr ↦ ?_, ?_, fun w hw' r hr ↦ ?_⟩
  · rcases List.mem_append.mp hr with hr | hr
    · simp only [Os, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨h.out, Nat.succ_pos _⟩
      · exact ⟨h.self, Nat.succ_pos _⟩
    · obtain ⟨o, h1, h2, h3⟩ := hw r hr
      rw [h1]
      exact ⟨h.path.part h3 h2, h2⟩
  · refine .cons (fun q hq ↦ ?_) (List.pairwise_singleton _ _)
    rw [List.mem_singleton] at hq
    subst hq
    exact h.sep
  · obtain ⟨o, h1, h2, h3⟩ := hw r hr
    have h4 := (h.path.part h3 h2).2.1
    rw [← h1] at h4
    simp only [Os, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · refine Or.symm (apart_of_off h2 (Nat.succ_pos _) h4 h.out.2.1 fun i hi ↦ ?_)
      rw [h1, addr_add]
      exact h.sepOut _ (by omega)
    · refine Or.symm (apart_of_off h2 (Nat.succ_pos _) h4 h.self.2.1 fun i hi ↦ ?_)
      rw [h1, addr_add]
      exact h.sepSelf _ (by omega)

/-- What a walk writes besides the frame is the caller's. -/
theorem lims_ok (h : NextPre S p n f0 h0 m0) {Rs : List (BitVec 64 × Nat)} {E : Env}
    (hE : EnvOf E m (regsOf 32 m0 (Os m0) Rs)) {q : BitVec 64} (hq : InLim E lims q) : NextG m0 q := by
  have h1 := h.out.2.1
  have h2 := h.self.2.1
  unfold NoWrap at h1 h2
  rcases inLim_cons.mp hq with hq | hq
  · have := hE.lim (r := 1) rfl hq
    refine .inl ?_
    rw [Sym.inRange_iff h1]
    omega
  rcases inLim_cons.mp hq with hq | hq
  · have := hE.lim (r := 2) rfl hq
    refine .inr (.inl ?_)
    rw [Sym.inRange_iff (by omega)]
    omega
  rcases inLim_cons.mp hq with hq | hq
  · have := hE.lim (r := 2) rfl hq
    have h3 : (reg m0 .rsi + 56#64).toNat = (reg m0 .rsi).toNat + 56 := toNat_add_of_lt (by omega)
    refine .inr (.inr ?_)
    rw [Sym.inRange_iff (by omega), h3]
    omega
  · exact absurd hq inLim_nil

end

/-! ## Walks -/

section
variable [Host] {S k : Nat} {p : BitVec 64} {n f0 h0 : Nat} {m0 m m1 : MachineData} {f s : Nat} {st : MachineState}

/-- **A walk of the body**, one goal per leaf: the environment, the leaf's state, its conditions, its stop. -/
theorem nwalk (hp : NativeRustcX64.Placed code k) (h : NextPre S p n f0 h0 m0) (hI : In S 32 (NextG m0) rs kp m0 st.data)
    {Rs : List (BitVec 64 × Nat)} (hRs : Win p n Rs) {sizes ro : List Nat} {regs : List (Reg64 × Sym)}
    {als : List (Sym × Nat × Int)} {kn : List Write} {lv : List Leaf} {i : Nat}
    (hw : run code jumpTargets cuts i (cutS sizes ro regs als kn) = some lv) (j : Nat)
    (hchk : lv.all (leafOk j ((0, 0, 16) :: lims) kp) = true) (hsz : RegionsOk sizes (regsOf 32 m0 (Os m0) Rs))
    (hro : ro = List.range' (1 + (Os m0).length) Rs.length) (hpc : st.pc = Host.addrOf (k + i))
    (hr : ∀ E, EnvOf E st.data (regsOf 32 m0 (Os m0) Rs) →
      AllOf (fun q ↦ st.data.regs.get64 q.1 = q.2.eval E) regs)
    (hal : ∀ E, EnvOf E st.data (regsOf 32 m0 (Os m0) Rs) →
      AllOf (fun q ↦ q.1.eval E = E.base q.2.1 + BitVec.ofInt 64 q.2.2) als)
    (hkn : ∀ E, EnvOf E st.data (regsOf 32 m0 (Os m0) Rs) → ∀ w ∈ kn, ∀ i < w.n,
      E.mem0.get? (E.base w.r + BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval E) i))
    {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ E st', EnvOf E st.data (regsOf 32 m0 (Os m0) Rs) → Match E lf.S st'.data →
      CondsOk E lf.conds → lf.stop.Ok E k st' → In S 32 (NextG m0) rs kp m0 st'.data →
      Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st := by
  obtain ⟨h1, h2, h3⟩ := win_ok h hRs
  exact In.walk hp (fn h) hI (Os m0) Rs h1 h2 h3 hw j lims hchk hsz hro hpc hr hal hkn
    (fun E hE q hq ↦ lims_ok h hE hq) fun lf hlf E st' hE hh hI' _ ↦
      mem_of_allOf cont hlf E st' hE hh.1 hh.2.1 hh.2.2 hI'

omit [Host] in
/-- The body's registers in a walk's environment. -/
theorem body_ok [Kraken.Labels] (hL : Loc S p n m0 m f s) {Rs : List (BitVec 64 × Nat)} {E : Env}
    (hE : EnvOf E m (regsOf 32 m0 (Os m0) Rs)) : AllOf (fun q ↦ m.regs.get64 q.1 = q.2.eval E) body :=
  ⟨hL.rsp.trans (hE.ptr (r := 0) rfl rfl).symm, hL.rbp.trans (hE.ptr (r := 0) rfl rfl).symm,
    hL.rdi.trans (hE.ptr0 (r := 1) rfl).symm, hL.rsi.trans (hE.ptr0 (r := 2) rfl).symm, trivial⟩

omit [Host] in
/-- The known bytes of the `Components`. -/
theorem known_byte {Rs : List (BitVec 64 × Nat)} {E : Env} (hE : EnvOf E m (regsOf 32 m0 (Os m0) Rs)) {o v : Nat}
    (hv : v < 2 ^ 8) (hw : WordAt m.dmem (reg m0 .rsi + BitVec.ofNat 64 o) 1 v) :
    ∀ i < 1, E.mem0.get? (E.base 2 + BitVec.ofNat 64 (o + i)) = some (byteOf (BitVec.ofNat 64 v) i) := by
  rw [hE.base (r := 2) rfl, hE.mem]
  refine WordAt.bytes ?_
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hv (by decide))]
  exact hw

section
variable [Kraken.Labels] {Rs : List (BitVec 64 × Nat)} {E : Env} {L : SState}

omit [Host] in
/-- **The body's state at a leaf**, from the words of the `Components` there. -/
theorem Loc.at_ (hE : EnvOf E m (regsOf 32 m0 (Os m0) Rs)) (hm : Match E L m1)
    (hI : In S 32 (NextG m0) rs kp m0 m1) (hc : bodyChk L = true) {f' s' : Nat}
    (h1 : WordAt m1.dmem (reg m0 .rsi) 8 (p + BitVec.ofNat 64 s').toNat)
    (h2 : WordAt m1.dmem (reg m0 .rsi + 8#64) 8 (n - s')) (h3 : WordAt m1.dmem (reg m0 .rsi + 56#64) 1 f')
    (h4 : s' ≤ n) (h5 : PathOrd m0.dmem p n → PathOrd m0.dmem (p + BitVec.ofNat 64 s') (n - s')) :
    Loc S p n m0 m1 f' s' := by
  simp only [bodyChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
  exact ⟨hI, (hm.regs _ _ c1).trans (hE.ptr (r := 0) rfl rfl), (hm.regs _ _ c2).trans (hE.ptr (r := 0) rfl rfl),
    (hm.regs _ _ c3).trans (hE.ptr0 (r := 1) rfl), (hm.regs _ _ c4).trans (hE.ptr0 (r := 2) rfl), h1, h2, h3, h4, h5⟩

omit [Host] in
/-- **A leaf that leaves the `Components`.** -/
theorem Loc.keep (hL : Loc S p n m0 m f s) (hE : EnvOf E m (regsOf 32 m0 (Os m0) Rs)) (hm : Match E L m1)
    (hI : In S 32 (NextG m0) rs kp m0 m1) (hc : keepChk L = true) : Loc S p n m0 m1 f s := by
  simp only [keepChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
  exact .at_ hE hm hI c1 (leaf_word0 hm (hE.at_ (r := 2) rfl) (by decide) c2 (by rw [hE.mem]; exact hL.ptr))
    (leaf_word hm (hE.at_ (r := 2) rfl) (o := 8) (by decide) c3 (by rw [hE.mem]; exact hL.len))
    (leaf_word hm (hE.at_ (r := 2) rfl) (o := 56) (by decide) c4 (by rw [hE.mem]; exact hL.front)) hL.le hL.ord

end

/-! ## The ends -/

/-- A stop entry. -/
theorem stop {l : Label} (hl : l ∈ topoStops) (h : st.pc = Kraken.label! l) :
    Eventually (step1 Host.exe) (Goal S p n m0) st := .done _ (.inr ⟨l, hl, h⟩)

/-- **The return**, from a leaf that popped the caller's registers. -/
theorem ret (hI : In S 32 (NextG m0) rs kp m0 m) {Rs : List (BitVec 64 × Nat)} {E : Env} {L : SState}
    (hE : EnvOf E m (regsOf 32 m0 (Os m0) Rs)) (hm : Match E L st.data) (h1 : In S 32 (NextG m0) rs kp m0 st.data)
    (hx : exitChk L 32 rs kp = true) (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 32 8).eval E))
    (hres : NextRes m0.dmem st.data.dmem (reg m0 .rdi) (reg m0 .rsi) p n) :
    Eventually (step1 Host.exe) (Goal S p n m0) st :=
  let ⟨a, b, c⟩ := hI.done hE hm h1 hx hpc
  .done _ (.inl ⟨a, b, c, hres⟩)

end

end

end ProverAsm.Runtime.Topo.PathNext
