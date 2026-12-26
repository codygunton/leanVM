module

public import ProverAsm.Runtime.X64.Topology.Str.SplitWalks
public import ProverAsm.Runtime.X64.Topology.Str.Swar
import all Kraken.X64.Semantics
-- The walks' states, whose registers and writes the proofs read.
import all ProverAsm.Runtime.X64.Topology.Str.SplitWalks

/-!
# The search of `SplitInternal::next_back`

From `51`, over the `L` bytes at `q`, from the back. `Off j` says that no byte from `j` on is the separator. At most 15
bytes (`from74`), then 16 at a time down to the offset in R9 (`from92`, the word test of `Str/Swar.lean`), then the rest
(`from112`). `scan`: it ends at the last separator, or without one.
-/

namespace ProverAsm.Runtime.Topo.SplitBack

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.Runtime.SplitNextBack (code jumpTargets)

@[expose] public section

/-- **What the search works on**: RSP `b`, the split `v`, the text `p` of `n` bytes, of which `L` from `a` on are
searched for `x`, in the memory `d`. -/
structure In where
  b : BitVec 64
  v : BitVec 64
  p : BitVec 64
  a : Nat
  L : Nat
  n : Nat
  x : UInt8
  d : DataMem
  df : Bool

/-- The address `i` bytes into what is searched. -/
abbrev In.q (I : In) (i : Nat) : BitVec 64 := I.p + BitVec.ofNat 64 I.a + BitVec.ofNat 64 i

/-- Its facts: the memory it reads, and the slots that the entry wrote. -/
structure In.Ok [Kraken.Labels] (I : In) : Prop where
  stk : Mapped I.d I.b 128 ∧ NoWrap I.b 128
  self : Mapped I.d I.v 72 ∧ NoWrap I.v 72
  pool : Mapped I.d (Kraken.label! splitPool).toBitVec 16 ∧ NoWrap (Kraken.label! splitPool).toBitVec 16
  txt : Mapped I.d I.p I.n ∧ NoWrap I.p I.n
  le : I.a + I.L ≤ I.n
  lt : I.n < 2 ^ 64
  sep : I.d.get? (I.v + BitVec.ofNat 64 48) = some I.x
  s0 : WordAt I.d (I.b + BitVec.ofNat 64 0) 8 (I.p + BitVec.ofNat 64 18446744073709551615).toNat
  s40 : WordAt I.d (I.b + BitVec.ofNat 64 40) 8 (I.v + BitVec.ofNat 64 48).toNat
  s48 : WordAt I.d (I.b + BitVec.ofNat 64 48) 8 (BitVec.ofNat 64 I.a).toNat
  s56 : WordAt I.d (I.b + BitVec.ofNat 64 56) 8 (BitVec.ofNat 64 I.n).toNat

/-- **What holds at every cut of the search.** -/
structure At (I : In) (m : MachineData) : Prop where
  mem : m.dmem = I.d
  rsp : reg m .rsp = I.b
  rbp : reg m .rbp = I.b + 112#64
  rdi : reg m .rdi = I.v
  r15 : reg m .r15 = 0#64
  rax : reg m .rax = I.p
  rbx : reg m .rbx = I.q 0 + 7#64
  r13 : reg m .r13 = swarM
  k0 : lane64 (m.zmms.get512 .mm3) 0 = swarK
  k1 : lane64 (m.zmms.get512 .mm3) 1 = swarK
  df : m.df = I.df

/-- After `51`: the separator in RCX, the length in RDX. -/
structure Go (I : In) (m : MachineData) : Prop extends At I m where
  rcx : reg m .rcx = BitVec.ofNat 64 I.x.toNat
  rdx : reg m .rdx = BitVec.ofNat 64 I.L

/-- No byte from `j` on is the separator. -/
def Off (I : In) (j : Nat) : Prop := ∀ i, j ≤ i → i < I.L → I.d.get? (I.q i) ≠ some I.x

/-- **The search's end**: at the last separator, or there is none. -/
def Out [Host] (I : In) (k : Nat) (st : MachineState) : Prop :=
  At I st.data ∧ reg st.data .r10 = BitVec.ofNat 64 I.a ∧ reg st.data .r11 = BitVec.ofNat 64 I.n ∧
    ((st.pc = Host.addrOf (k + 119) ∧ ∃ i < I.L, reg st.data .r12 = BitVec.ofNat 64 i ∧ I.d.get? (I.q i) = some I.x ∧
        Off I (i + 1)) ∨
      (st.pc = Host.addrOf (k + 165) ∧ Off I 0))

/-- A leaf of the search keeps what holds at its cuts. -/
def keepB (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && S.reg .rbp == some (.ptr 0 112) && S.reg .rdi == some (.ptr 1 0) &&
    S.reg .r15 == some (.lit 0) && S.reg .rax == some (.reg .rax) && S.reg .rbx == some (.reg .rbx) &&
    S.reg .r13 == some (.reg .r13) &&
    (vlookup .mm3 S.vregs).map (fun ls ↦ vlaneAt ls 0) == some (.vreg .mm3 0) &&
    (vlookup .mm3 S.vregs).map (fun ls ↦ vlaneAt ls 1) == some (.vreg .mm3 1)

/-- The regions of a walk that reads the `w` bytes at `u`. -/
def rg [Kraken.Labels] (I : In) (w : Nat) (u : BitVec 64) : List (BitVec 64 × Nat) :=
  (I.b, 128) :: (I.v, 72) :: ((Kraken.label! splitPool).toBitVec, 16) :: if w = 0 then [] else [(u, w)]

/-- The environment of such a walk. -/
abbrev E [Kraken.Labels] (I : In) (m : MachineData) (w : Nat) (u : BitVec 64) : Env := roEnv m (rg I w u)

/-- How many bytes the first loop reads, as the code computes it. -/
def tailS : Sym :=
  .bin .and .W32 (.bin .sub .W32 (.un .trunc .W32 (.bin .sub .W64 (.reg .r12) (.reg .r10))) (.reg .r14)) (.lit 15)

end

public section

/-! ## Numbers -/

theorem dec_val (j : Nat) :
    BitVec.ofNat 64 (j + 1) + BitVec.ofNat 64 18446744073709551615 = BitVec.ofNat 64 j := by
  rw [BitVec.ofNat_add, BitVec.add_assoc,
    show BitVec.ofNat 64 1 + BitVec.ofNat 64 18446744073709551615 = 0#64 by decide, BitVec.add_zero]

theorem dec16_val (j : Nat) :
    BitVec.ofNat 64 (j + 16) + BitVec.ofNat 64 18446744073709551600 = BitVec.ofNat 64 j := by
  rw [BitVec.ofNat_add, BitVec.add_assoc,
    show BitVec.ofNat 64 16 + BitVec.ofNat 64 18446744073709551600 = 0#64 by decide, BitVec.add_zero]

theorem sub_val {r L : Nat} (h : r ≤ L) : BitVec.ofNat 64 L - BitVec.ofNat 64 r = BitVec.ofNat 64 (L - r) := by
  obtain ⟨j, rfl⟩ := Nat.le.dest h
  rw [Nat.add_sub_cancel_left, BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]

theorem num {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

section
variable [Kraken.Labels] {env : Env} {r : Reg64}

/-- `test r, r`. -/
theorem zero_val : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg r) (.reg r)) (.lit 0)).eval env =
    decide (env.regs r = 0#64) := by
  rw [eq64, and64]
  rfl

/-- `a ≤ b`, as its value. -/
theorem ule_val {a b : Sym} : (SBool.or (.cmp .ult .W64 a b) (.cmp .eq .W64 a b)).eval env =
    decide ((a.eval env).toNat ≤ (b.eval env).toNat) := by
  rw [show (SBool.or (.cmp .ult .W64 a b) (.cmp .eq .W64 a b)).eval env =
    ((SBool.cmp .ult .W64 a b).eval env || (SBool.cmp .eq .W64 a b).eval env) from rfl, ult64, eq64, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq, ← BitVec.toNat_inj]
  omega

theorem tail_val {L t : Nat} (h : (Sym.bin .sub .W64 (.reg .r12) (.reg .r10)).eval env = BitVec.ofNat 64 L)
    (hL : L < 2 ^ 64) (ht : (env.regs .r14).toNat = t) (hle : t ≤ L) :
    tailS.eval env = BitVec.ofNat 64 ((L - t) % 16) := by
  have e : tailS.eval env = BinOp.apply .and .W32 (BinOp.apply .sub .W32 (UnOp.apply .trunc .W32
      ((Sym.bin .sub .W64 (.reg .r12) (.reg .r10)).eval env)) (env.regs .r14)) (BitVec.ofNat 64 15) := rfl
  rw [e, h]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.toNat_sub, BitVec.toNat_ofNat, ht]
  rw [show 15 % 2 ^ 64 % 2 ^ 32 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

end

/-! ## The walks -/

theorem At.step [Kraken.Labels] {I : In} {m m' : MachineData} (h : At I m) {w : Nat} {u : BitVec 64} {S : SState}
    (hm : Match (E I m w u) S m') (hd : m'.dmem = m.dmem) (hk : keepB S = true := by decide +kernel) : At I m' := by
  simp only [keepB, Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hk
  exact ⟨hd.trans h.mem, (hm.regs .rsp _ h1).trans (BitVec.add_zero _), hm.regs .rbp _ h2,
    (hm.regs .rdi _ h3).trans (BitVec.add_zero _), hm.regs .r15 _ h4, (hm.regs .rax _ h5).trans h.rax,
    (hm.regs .rbx _ h6).trans h.rbx, (hm.regs .r13 _ h7).trans h.r13, (lane_of hm (by decide) h8).trans h.k0,
    (lane_of hm (by decide) h9).trans h.k1, hm.df.trans h.df⟩

section
variable [Host] {I : In} {k : Nat} {R : MachineState → Prop}

omit [Host] in
/-- Bytes of what is searched. -/
theorem In.Ok.win [Kraken.Labels] (hO : I.Ok) {i w : Nat} (hw : 0 < w) (h : i + w ≤ I.L) :
    Mapped I.d (I.q i) w ∧ NoWrap (I.q i) w := by
  have h1 := hO.le
  have h2 : I.q i = I.p + BitVec.ofNat 64 (I.a + i) := addr_add _ _ _
  rw [h2]
  exact ⟨hO.txt.1.shift (by omega), hO.txt.2.shift (by omega) hw⟩

theorem rg_ok (hO : I.Ok) {m : MachineData} (h : At I m) {w : Nat} {u : BitVec 64}
    (hu : w = 0 ∨ (Mapped I.d u w ∧ NoWrap u w)) : ∀ r ∈ rg I w u, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 := by
  rw [h.mem]
  intro r hr
  simp only [rg, List.mem_cons] at hr
  rcases hr with rfl | rfl | rfl | hr
  · exact hO.stk
  · exact hO.self
  · exact hO.pool
  · split at hr
    · exact nomatch hr
    · rename_i hw
      rw [List.mem_singleton] at hr
      subst hr
      exact hu.resolve_left hw

theorem look_match {m : MachineData} (h : At I m) {w : Nat} {u : BitVec 64} {al : List (Sym × Nat × Int)}
    (ha : AllOf (fun p ↦ p.1.eval (E I m w u) = (E I m w u).base p.2.1 + BitVec.ofInt 64 p.2.2) al) :
    Match (E I m w u) (look w al) m := by
  refine ro_match ?_ ⟨h.rsp.trans (BitVec.add_zero _).symm, h.rbp, h.rdi.trans (BitVec.add_zero _).symm, h.r15, trivial⟩
    trivial trivial ha fun p hp ↦ ?_
  · by_cases hw : w = 0 <;> simp [rg, hw]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact lanes_ok _ _

/-- **A walk of the search.** -/
theorem walk (hp : NativeRustcX64.Placed code k) (hO : I.Ok) {st : MachineState} (h : At I st.data) (w : Nat) (u : BitVec 64)
    (hu : w = 0 ∨ (Mapped I.d u w ∧ NoWrap u w)) {i : Nat} {al : List (Sym × Nat × Int)} {lv : List Leaf}
    (hw : run code jumpTargets cuts i (look w al) = some lv) (hpc : st.pc = Host.addrOf (k + i))
    (ha : AllOf (fun p ↦ p.1.eval (E I st.data w u) = (E I st.data w u).base p.2.1 + BitVec.ofInt 64 p.2.2) al)
    (hq : lv.all quiet = true)
    (cont : AllOf (fun lf ↦ ∀ st', Match (E I st.data w u) lf.S st'.data → CondsOk (E I st.data w u) lf.conds →
      lf.stop.Ok (E I st.data w u) k st' → st'.data.dmem = st.data.dmem → Eventually (step1 Host.exe) R st') lv) :
    Eventually (step1 Host.exe) R st :=
  ro_walk hp hw (rg_ok hO h hu) (look_match h ha) hpc hq cont

/-- The test of the byte read. -/
theorem sep_val {m : MachineData} (h : Go I m) {u : BitVec 64} {b : UInt8} (hb : I.d.get? u = some b) :
    (SBool.cmp .eq .W8 (.load 3 0 1) (.reg .rcx)).eval (E I m 1 u) = decide (b = I.x) := by
  have h1 : (E I m 1 u).load 3 0 1 = BitVec.ofNat 64 b.toNat := by
    rw [load1]
    show BitVec.ofNat 64 ((m.dmem.get? (u + BitVec.ofNat 64 0)).getD 0).toNat = _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h.mem, hb]
    rfl
  have h2 : (SBool.cmp .eq .W8 (.load 3 0 1) (.reg .rcx)).eval (E I m 1 u) =
      (((E I m 1 u).load 3 0 1).setWidth 8 == (reg m .rcx).setWidth 8) := rfl
  rw [h2, h1, h.rcx, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, ← UInt8.toNat_inj,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have := b.toNat_lt
  have := I.x.toNat_lt
  omega

omit [Host] in
/-- One more byte is not the separator. -/
theorem Off.pred {j : Nat} {b : UInt8} (h : Off I (j + 1)) (hb : I.d.get? (I.q j) = some b) (hne : b ≠ I.x) :
    Off I j := fun i h1 h2 ↦ by
  by_cases hi : i = j
  · subst hi
    rw [hb]
    exact fun h ↦ hne (Option.some.inj h)
  · exact h i (by omega) h2

/-! ## The loops, from the last -/

/-- **From `112`**: `s` bytes are left. -/
theorem from112 (hp : NativeRustcX64.Placed code k) (hO : I.Ok) : ∀ (s : Nat) {st : MachineState}, Go I st.data →
    st.pc = Host.addrOf (k + 112) → reg st.data .r10 = BitVec.ofNat 64 I.a → reg st.data .r11 = BitVec.ofNat 64 I.n →
    reg st.data .rsi = BitVec.ofNat 64 s → s ≤ I.L → Off I s → Eventually (step1 Host.exe) (Out I k) st := by
  intro s
  induction s with
  | zero =>
    intro st h hpc h10 h11 hsi _ hoff
    refine walk hp hO h.toAt 0 0 (.inl rfl) w112e hpc trivial (by decide +kernel)
      ⟨fun st' hm hc hs hd ↦ ?_, fun st' hm hc hs hd ↦ ?_, trivial⟩
    · exact .done _ ⟨h.toAt.step hm hd, (regK hm .r10).trans h10, (regK hm .r11).trans h11, .inr ⟨hs, hoff⟩⟩
    · exact absurd hsi (of_decide_eq_false (zero_val.symm.trans hc.1))
  | succ j ih =>
    intro st h hpc h10 h11 hsi hj hoff
    have hlt := hO.lt
    have hle := hO.le
    have hw := hO.win (i := j) (w := 1) (by decide) hj
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (show (I.d.get? (I.q j)).isSome by
      have := hw.1 0 (by decide)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this)
    refine walk hp hO h.toAt 1 (I.q j) (.inr hw) w112 hpc ⟨?_, trivial⟩ (by decide +kernel)
      ⟨fun st' hm hc hs hd ↦ ?_, fun st' hm hc hs hd ↦ ?_, fun st' hm hc hs hd ↦ ?_, trivial⟩
    · refine add64.trans ?_
      show reg st.data .rbx + reg st.data .rsi = I.q j + BitVec.ofInt 64 8
      rw [h.rbx, hsi, BitVec.ofNat_add, show BitVec.ofInt 64 8 = 8#64 from rfl]
      show I.p + BitVec.ofNat 64 I.a + 0#64 + 7#64 + _ = I.p + BitVec.ofNat 64 I.a + _ + 8#64
      generalize I.p + BitVec.ofNat 64 I.a = y
      generalize BitVec.ofNat 64 j = z
      bv_omega
    · have h0 : reg st.data .rsi = 0#64 := of_decide_eq_true (zero_val.symm.trans hc.1)
      have h1 := congrArg BitVec.toNat (hsi.symm.trans h0)
      rw [num (by omega)] at h1
      exact absurd h1 (Nat.succ_ne_zero j)
    · refine ih ⟨h.toAt.step hm hd, (regK hm .rcx).trans h.rcx, (regK hm .rdx).trans h.rdx⟩ hs
        ((regK hm .r10).trans h10) ((regK hm .r11).trans h11) ?_ (by omega)
        (hoff.pred hb (of_decide_eq_false ((sep_val h hb).symm.trans (of_not_t hc.1))))
      refine (regV hm .rsi (.bin .add .W64 (.reg .rsi) (.lit 18446744073709551615))).trans (add64.trans ?_)
      exact (congrArg (· + BitVec.ofNat 64 18446744073709551615) hsi).trans (dec_val j)
    · refine .done _ ⟨h.toAt.step hm hd, (regK hm .r10).trans h10, (regK hm .r11).trans h11, .inl ⟨hs, j, hj, ?_, ?_,
        hoff⟩⟩
      · refine (regV hm .r12 (.bin .add .W64 (.reg .rsi) (.lit 18446744073709551615))).trans (add64.trans ?_)
        exact (congrArg (· + BitVec.ofNat 64 18446744073709551615) hsi).trans (dec_val j)
      · rw [hb, of_decide_eq_true ((sep_val h hb).symm.trans (of_not_f hc.1))]

/-- **From `106`.** -/
theorem from106 (hp : NativeRustcX64.Placed code k) (hO : I.Ok) {s : Nat} {st : MachineState} (h : Go I st.data)
    (hpc : st.pc = Host.addrOf (k + 106)) (hsi : reg st.data .rsi = BitVec.ofNat 64 s) (hs : s ≤ I.L)
    (hoff : Off I s) : Eventually (step1 Host.exe) (Out I k) st := by
  have hlt := hO.lt
  have hle := hO.le
  have m48 := hO.s48
  have m56 := hO.s56
  rw [← h.mem] at m48 m56
  refine walk hp hO h.toAt 0 0 (.inl rfl) w106 hpc trivial (by decide +kernel)
    ⟨fun st' hm hc hs' hd ↦ ?_, fun st' hm hc hs' hd ↦ ?_, trivial⟩
  · have h1 : (reg st.data .rdx).toNat < (reg st.data .rsi).toNat := of_decide_eq_true (above64.symm.trans hc.1)
    rw [h.rdx, hsi, num (by omega), num (by omega)] at h1
    omega
  · refine from112 hp hO s ⟨h.toAt.step hm hd, (regK hm .rcx).trans h.rcx, (regK hm .rdx).trans h.rdx⟩ hs' ?_ ?_
      ((regK hm .rsi).trans hsi) hs hoff
    · exact (regV hm .r10 (.load 0 48 8)).trans ((load_word rfl m48).trans (ofNat_self _))
    · exact (regV hm .r11 (.load 0 56 8)).trans ((load_word rfl m56).trans (ofNat_self _))

/-- **From `92`**: `c` blocks of 16 bytes above the offset `t`. -/
theorem from92 (hp : NativeRustcX64.Placed code k) (hO : I.Ok) {t : Nat} : ∀ (c : Nat) {st : MachineState}, Go I st.data →
    st.pc = Host.addrOf (k + 92) → reg st.data .r8 = BitVec.ofNat 64 (t + 16 * c) →
    reg st.data .r9 = BitVec.ofNat 64 t → lane64 (st.data.zmms.get512 .mm0) 0 = splat I.x.toNat →
    lane64 (st.data.zmms.get512 .mm0) 1 = splat I.x.toNat → t + 16 * c ≤ I.L → Off I (t + 16 * c) →
    Eventually (step1 Host.exe) (Out I k) st := by
  intro c
  have hlt := hO.lt
  have hle := hO.le
  induction c with
  | zero =>
    intro st h hpc h8 h9 _ _ ht hoff
    refine walk hp hO h.toAt 0 0 (.inl rfl) w92e hpc trivial (by decide +kernel)
      ⟨fun st' hm hc hs hd ↦ ?_, fun st' hm hc hs hd ↦ ?_, trivial⟩
    · exact from106 hp hO ⟨h.toAt.step hm hd, (regK hm .rcx).trans h.rcx, (regK hm .rdx).trans h.rdx⟩ hs
        ((regV hm .rsi (.reg .r8)).trans h8) ht hoff
    · have h1 : ¬ (reg st.data .r8).toNat ≤ (reg st.data .r9).toNat := of_decide_eq_false (ule_val.symm.trans hc.1)
      rw [h8, h9] at h1
      exact absurd (Nat.le_refl _) h1
  | succ c ih =>
    intro st h hpc h8 h9 b0 b1 ht hoff
    have e16 : t + 16 * (c + 1) = t + 16 * c + 16 := by omega
    have hw := hO.win (i := t + 16 * c) (w := 16) (by decide) (by omega)
    refine walk hp hO h.toAt 16 (I.q (t + 16 * c)) (.inr hw) w92 hpc ⟨?_, trivial⟩ (by decide +kernel)
      ⟨fun st' hm hc hs hd ↦ ?_, fun st' hm hc hs hd ↦ ?_, fun st' hm hc hs hd ↦ ?_, trivial⟩
    · refine add64.trans ?_
      show reg st.data .rbx + reg st.data .r8 = I.q (t + 16 * c) + BitVec.ofInt 64 23
      rw [h.rbx, h8, e16, BitVec.ofNat_add (t + 16 * c) 16, show BitVec.ofInt 64 23 = 23#64 from rfl]
      show I.p + BitVec.ofNat 64 I.a + 0#64 + 7#64 + _ = I.p + BitVec.ofNat 64 I.a + _ + 23#64
      generalize I.p + BitVec.ofNat 64 I.a = y
      generalize BitVec.ofNat 64 (t + 16 * c) = z
      bv_omega
    · have h1 : (reg st.data .r8).toNat ≤ (reg st.data .r9).toNat := of_decide_eq_true (ule_val.symm.trans hc.1)
      rw [h8, h9, num (by omega), num (by omega)] at h1
      omega
    · refine ih ⟨h.toAt.step hm hd, (regK hm .rcx).trans h.rcx, (regK hm .rdx).trans h.rdx⟩ hs ?_
        ((regK hm .r9).trans h9) ((lane_of hm (v := .vreg .mm0 0) (by decide) (by decide +kernel)).trans b0)
        ((lane_of hm (v := .vreg .mm0 1) (by decide) (by decide +kernel)).trans b1) (by omega) ?_
      · refine (regV hm .r8 (.bin .add .W64 (.reg .r8) (.lit 18446744073709551600))).trans (add64.trans ?_)
        refine (congrArg (· + BitVec.ofNat 64 18446744073709551600) h8).trans ?_
        rw [e16]
        exact dec16_val _
      · -- The block has no separator.
        have h1 := of_eq hc.1
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at h1
        simp only [show (E I st.data 16 (I.q (t + 16 * c))).zmms = st.data.zmms.get512 from rfl,
          show (E I st.data 16 (I.q (t + 16 * c))).regs .r13 = reg st.data .r13 from rfl, b0, b1, h.k0, h.k1,
          h.r13] at h1
        intro i hi hiL hx
        by_cases hi' : t + 16 * (c + 1) ≤ i
        · exact hoff i hi' hiL hx
        · refine block_free I.x.toNat_lt h1 (j := i - (t + 16 * c)) (by omega) ?_
          have h3 : (E I st.data 16 (I.q (t + 16 * c))).mem0.get? ((E I st.data 16 (I.q (t + 16 * c))).base 3 +
              BitVec.ofNat 64 (i - (t + 16 * c))) = some I.x := by
            show st.data.dmem.get? (I.q (t + 16 * c) + _) = _
            rw [h.mem, addr_add, show t + 16 * c + (i - (t + 16 * c)) = i by omega]
            exact hx
          rw [h3]
          rfl
    · exact from106 hp hO ⟨h.toAt.step hm hd, (regK hm .rcx).trans h.rcx, (regK hm .rdx).trans h.rdx⟩ hs
        ((regV hm .rsi (.reg .r8)).trans h8) ht hoff

/-- **From `85`**: the separator in every place. -/
theorem from85 (hp : NativeRustcX64.Placed code k) (hO : I.Ok) {t c : Nat} {st : MachineState} (h : Go I st.data)
    (hpc : st.pc = Host.addrOf (k + 85)) (h8 : reg st.data .r8 = BitVec.ofNat 64 (t + 16 * c))
    (h9 : reg st.data .r9 = BitVec.ofNat 64 t) (ht : t + 16 * c ≤ I.L) (hoff : Off I (t + 16 * c)) :
    Eventually (step1 Host.exe) (Out I k) st := by
  refine walk hp hO h.toAt 0 0 (.inl rfl) w85 hpc trivial (by decide +kernel) ⟨fun st' hm _ hs hd ↦ ?_, trivial⟩
  have e : (Sym.bin .mul .W64 (.reg .rcx) (.lit 72340172838076673)).eval (E I st.data 0 0) = splat I.x.toNat := by
    have e' : (Sym.bin .mul .W64 (.reg .rcx) (.lit 72340172838076673)).eval (E I st.data 0 0) =
        BinOp.apply .mul .W64 (reg st.data .rcx) (BitVec.ofNat 64 72340172838076673) := rfl
    rw [e', h.rcx]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.mul_comm _ _
  exact from92 hp hO c ⟨h.toAt.step hm hd, (regK hm .rcx).trans h.rcx, (regK hm .rdx).trans h.rdx⟩ hs
    ((regK hm .r8).trans h8) ((regK hm .r9).trans h9)
    ((lane_of hm (v := .bin .mul .W64 (.reg .rcx) (.lit 72340172838076673)) (by decide) (by decide +kernel)).trans e)
    ((lane_of hm (v := .bin .mul .W64 (.reg .rcx) (.lit 72340172838076673)) (by decide) (by decide +kernel)).trans e)
    ht hoff

/-- **From `74`**: `s` bytes above the offset in R8. -/
theorem from74 (hp : NativeRustcX64.Placed code k) (hO : I.Ok) {t c : Nat} : ∀ (s : Nat) {st : MachineState}, Go I st.data →
    st.pc = Host.addrOf (k + 74) → reg st.data .r10 = BitVec.ofNat 64 I.a → reg st.data .r11 = BitVec.ofNat 64 I.n →
    reg st.data .r8 = BitVec.ofNat 64 (t + 16 * c) → reg st.data .r9 = BitVec.ofNat 64 t →
    reg st.data .rsi = BitVec.ofNat 64 s → t + 16 * c + s ≤ I.L → reg st.data .r12 + 1#64 = I.q (t + 16 * c + s) →
    Off I (t + 16 * c + s) → Eventually (step1 Host.exe) (Out I k) st := by
  intro s
  have hlt := hO.lt
  have hle := hO.le
  induction s with
  | zero =>
    intro st h hpc _ _ h8 h9 hsi hs _ hoff
    refine walk hp hO h.toAt 0 0 (.inl rfl) w74e hpc trivial (by decide +kernel)
      ⟨fun st' hm hc hs' hd ↦ ?_, fun st' hm hc hs' hd ↦ ?_, trivial⟩
    · exact from85 hp hO ⟨h.toAt.step hm hd, (regK hm .rcx).trans h.rcx, (regK hm .rdx).trans h.rdx⟩ hs'
        ((regK hm .r8).trans h8) ((regK hm .r9).trans h9) hs hoff
    · exact absurd hsi (of_decide_eq_false (zero_val.symm.trans hc.1))
  | succ j ih =>
    intro st h hpc h10 h11 h8 h9 hsi hs h12 hoff
    generalize hr : t + 16 * c = r at h8 hs h12 hoff ih
    have hw := hO.win (i := r + j) (w := 1) (by decide) hs
    have h12' : reg st.data .r12 = I.q (r + j) := by
      have e : I.q (r + (j + 1)) = I.q (r + j) + 1#64 := (addr_add _ (r + j) 1).symm
      rw [e] at h12
      generalize I.q (r + j) = y at h12
      generalize reg st.data .r12 = z at h12
      bv_omega
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (show (I.d.get? (I.q (r + j))).isSome by
      have := hw.1 0 (by decide)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this)
    have hsi' : (Sym.bin .sub .W64 (.reg .rsi) (.lit 1)).eval (E I st.data 1 (I.q (r + j))) = BitVec.ofNat 64 j := by
      refine sub64.trans ?_
      show reg st.data .rsi - BitVec.ofNat 64 1 = _
      rw [hsi]
      exact sub_val (Nat.succ_le_succ (Nat.zero_le j))
    refine walk hp hO h.toAt 1 (I.q (r + j)) (.inr hw) w74 hpc
      ⟨h12'.trans (BitVec.add_zero _).symm, trivial⟩ (by decide +kernel)
      ⟨fun st' hm hc hs' hd ↦ ?_, fun st' hm hc hs' hd ↦ ?_, fun st' hm hc hs' hd ↦ ?_, trivial⟩
    · have h0 : reg st.data .rsi = 0#64 := of_decide_eq_true (zero_val.symm.trans hc.1)
      have h1 := congrArg BitVec.toNat (hsi.symm.trans h0)
      rw [num (by omega)] at h1
      exact absurd h1 (Nat.succ_ne_zero j)
    · refine ih ⟨h.toAt.step hm hd, (regK hm .rcx).trans h.rcx, (regK hm .rdx).trans h.rdx⟩ hs'
        ((regK hm .r10).trans h10) ((regK hm .r11).trans h11) ((regK hm .r8).trans h8) ((regK hm .r9).trans h9)
        ((regV hm .rsi (.bin .sub .W64 (.reg .rsi) (.lit 1))).trans hsi') (by omega) ?_
        (hoff.pred hb (of_decide_eq_false ((sep_val h hb).symm.trans (of_not_t hc.1))))
      rw [show reg st'.data .r12 = I.q (r + j) + BitVec.ofNat 64 18446744073709551615 from
        ((regV hm .r12 (.bin .add .W64 (.reg .r12) (.lit 18446744073709551615))).trans add64).trans
          (congrArg (· + BitVec.ofNat 64 18446744073709551615) h12'), BitVec.add_assoc,
        show BitVec.ofNat 64 18446744073709551615 + 1#64 = 0#64 by decide, BitVec.add_zero]
    · refine .done _ ⟨h.toAt.step hm hd, (regK hm .r10).trans h10, (regK hm .r11).trans h11,
        .inl ⟨hs', r + j, hs, ?_, ?_, hoff⟩⟩
      · refine (regV hm .r12 (.bin .add .W64 (.reg .r8) (.bin .sub .W64 (.reg .rsi) (.lit 1)))).trans
          (add64.trans ?_)
        rw [hsi']
        exact (congrArg (· + BitVec.ofNat 64 j) h8).trans (BitVec.ofNat_add _ _).symm
      · rw [hb, of_decide_eq_true ((sep_val h hb).symm.trans (of_not_f hc.1))]

/-- **From `69`.** -/
theorem from69 (hp : NativeRustcX64.Placed code k) (hO : I.Ok) {t c : Nat} {st : MachineState} (h : Go I st.data)
    (hpc : st.pc = Host.addrOf (k + 69)) (h10 : reg st.data .r10 = BitVec.ofNat 64 I.a)
    (h11 : reg st.data .r11 = BitVec.ofNat 64 I.n) (h12 : reg st.data .r12 = BitVec.ofNat 64 (I.a + I.L))
    (h8 : reg st.data .r8 = BitVec.ofNat 64 (t + 16 * c)) (h9 : reg st.data .r9 = BitVec.ofNat 64 t)
    (ht : t + 16 * c ≤ I.L) : Eventually (step1 Host.exe) (Out I k) st := by
  have m0 := hO.s0
  rw [← h.mem] at m0
  refine walk hp hO h.toAt 0 0 (.inl rfl) w69 hpc trivial (by decide +kernel) ⟨fun st' hm _ hs hd ↦ ?_, trivial⟩
  have e : t + 16 * c + (I.L - (t + 16 * c)) = I.L := by omega
  refine from74 hp hO (t := t) (c := c) (I.L - (t + 16 * c))
    ⟨h.toAt.step hm hd, (regK hm .rcx).trans h.rcx, (regK hm .rdx).trans h.rdx⟩ hs ((regK hm .r10).trans h10)
    ((regK hm .r11).trans h11) ((regK hm .r8).trans h8) ((regK hm .r9).trans h9) ?_ (Nat.le_of_eq e) ?_ ?_
  · refine (regV hm .rsi (.bin .sub .W64 (.reg .rdx) (.reg .r8))).trans (sub64.trans ?_)
    show reg st.data .rdx - reg st.data .r8 = _
    rw [h.rdx, h8]
    exact sub_val ht
  · have e1 : reg st'.data .r12 = I.p + BitVec.ofNat 64 18446744073709551615 + BitVec.ofNat 64 (I.a + I.L) := by
      refine (regV hm .r12 (.bin .add .W64 (.load 0 0 8) (.reg .r12))).trans (add64.trans ?_)
      rw [show (Sym.load 0 0 8).eval (E I st.data 0 0) = _ from (load_word rfl m0).trans (ofNat_self _)]
      exact congrArg (_ + ·) h12
    have e2 : ∀ p c y : BitVec 64, p + c + y + 1#64 = p + y + (c + 1#64) := fun p c y ↦ by ac_rfl
    rw [e1, e, e2, show BitVec.ofNat 64 18446744073709551615 + 1#64 = 0#64 by decide, BitVec.add_zero]
    exact (addr_add I.p I.a I.L).symm
  · rw [e]
    exact fun i h1 h2 ↦ absurd h1 (Nat.not_le.mpr h2)

/-- **The search**, from `51`. -/
theorem scan (hp : NativeRustcX64.Placed code k) (hO : I.Ok) {st : MachineState} (h : At I st.data)
    (hpc : st.pc = Host.addrOf (k + 51)) (h10 : reg st.data .r10 = BitVec.ofNat 64 I.a)
    (h11 : reg st.data .r11 = BitVec.ofNat 64 I.n) (h12 : reg st.data .r12 = BitVec.ofNat 64 (I.a + I.L)) :
    Eventually (step1 Host.exe) (Out I k) st := by
  have hlt := hO.lt
  have hle := hO.le
  have m40 := hO.s40
  rw [← h.mem] at m40
  have al : (Sym.load 0 40 8).eval (E I st.data 0 0) = I.v + BitVec.ofInt 64 48 :=
    (load_word rfl m40).trans (ofNat_self _)
  have hL : (Sym.bin .sub .W64 (.reg .r12) (.reg .r10)).eval (E I st.data 0 0) = BitVec.ofNat 64 I.L := by
    refine sub64.trans ?_
    show reg st.data .r12 - reg st.data .r10 = _
    rw [h12, h10, sub_val (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hx : (Sym.un (.zext .W8) .W32 (.load 1 48 1)).eval (E I st.data 0 0) = BitVec.ofNat 64 I.x.toNat := by
    have t : ∀ n < 256, UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by decide +kernel
    have e : (Sym.un (.zext .W8) .W32 (.load 1 48 1)).eval (E I st.data 0 0) =
        UnOp.apply (.zext .W8) .W32 ((E I st.data 0 0).load 1 48 1) := rfl
    rw [e, load1]
    show UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 ((st.data.dmem.get? (I.v + BitVec.ofNat 64 48)).getD 0).toNat) = _
    rw [h.mem, hO.sep]
    exact t _ I.x.toNat_lt
  refine walk hp hO h 0 0 (.inl rfl) w51 hpc ⟨al, trivial⟩ (by decide +kernel)
    ⟨fun st' hm hc hs hd ↦ ?_, fun st' hm hc hs hd ↦ ?_, fun st' hm hc hs hd ↦ ?_, fun st' hm hc hs hd ↦ ?_, trivial⟩
  · have h1 : (reg st.data .r11).toNat < (reg st.data .r12).toNat := of_decide_eq_true (above64.symm.trans hc.1)
    rw [h11, h12, num (by omega), num (by omega)] at h1
    omega
  · -- Fewer bytes than up to the next multiple of 8.
    refine from69 hp hO (t := I.L) (c := 0)
      ⟨h.step hm hd, (regV hm .rcx (.un (.zext .W8) .W32 (.load 1 48 1))).trans hx,
      (regV hm .rdx (.bin .sub .W64 (.reg .r12) (.reg .r10))).trans hL⟩ hs ((regK hm .r10).trans h10)
      ((regK hm .r11).trans h11) ((regK hm .r12).trans h12)
      ((regV hm .r8 (.bin .sub .W64 (.reg .r12) (.reg .r10))).trans hL)
      ((regV hm .r9 (.bin .sub .W64 (.reg .r12) (.reg .r10))).trans hL) (Nat.le_refl _)
  · have h1 := of_decide_eq_false (ult64.symm.trans hc.2.1)
    rw [hL, num (by omega)] at h1
    have h1 : (reg st.data .r14).toNat ≤ I.L := Nat.not_lt.mp h1
    have h2 : (SBool.cmp .ult .W64 (.bin .sub .W64 (.reg .r12) (.reg .r10)) tailS).eval (E I st.data 0 0) = true := hc.1
    have h3 := of_decide_eq_true (ult64.symm.trans h2)
    rw [hL, tail_val hL (by omega) rfl h1, num (by omega), num (by omega)] at h3
    omega
  · have h1 := of_decide_eq_false (ult64.symm.trans hc.2.1)
    rw [hL, num (by omega)] at h1
    have h1 : (reg st.data .r14).toNat ≤ I.L := Nat.not_lt.mp h1
    have ht : tailS.eval (E I st.data 0 0) = BitVec.ofNat 64 ((I.L - (reg st.data .r14).toNat) % 16) :=
      tail_val hL (by omega) rfl h1
    generalize hT : (reg st.data .r14).toNat = t at h1 ht
    have e : I.L - (I.L - t) % 16 = t + 16 * ((I.L - t) / 16) := by omega
    refine from69 hp hO (t := t) (c := (I.L - t) / 16)
      ⟨h.step hm hd, (regV hm .rcx (.un (.zext .W8) .W32 (.load 1 48 1))).trans hx,
        (regV hm .rdx (.bin .sub .W64 (.reg .r12) (.reg .r10))).trans hL⟩ hs ((regK hm .r10).trans h10)
      ((regK hm .r11).trans h11) ((regK hm .r12).trans h12) ?_ ?_ (by omega)
    · refine (regV hm .r8 (.bin .sub .W64 (.bin .sub .W64 (.reg .r12) (.reg .r10)) tailS)).trans (sub64.trans ?_)
      rw [hL, ht, sub_val (by omega), e]
    · refine (regV hm .r9 (.reg .r14)).trans ?_
      rw [← hT, ofNat_self]
      rfl

end

end

end ProverAsm.Runtime.Topo.SplitBack
