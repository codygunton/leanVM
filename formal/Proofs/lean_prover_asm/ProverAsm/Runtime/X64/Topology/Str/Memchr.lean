module

public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public import ProverAsm.Runtime.X64.Topology.Str.MemchrWalks
public import ProverAsm.Runtime.X64.Topology.Str.Swar
import all Kraken.X64.Semantics
-- The walks' states, whose registers and writes the proofs read.
import all ProverAsm.Runtime.X64.Topology.Str.MemchrWalks

/-!
# `memchr_aligned` meets its contract

It writes nothing and calls nothing. What is proved: it reads only the `n` bytes and its constant, it ends, and an
offset it returns is below `n`, holds the byte, and is the first that does; if there is none, it says so. `Free i` says
that the first `i` bytes were tested. The word test is `Str/Swar.lean`.

From the end to the start: `from63` a byte found; `from53`, `from42` the last bytes; `from16` the pairs of words, `RAX`
being `n - 16`; `from33` the at most 7 bytes before the first aligned one.
-/

namespace ProverAsm.Runtime.Topo.Memchr

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt)
open ProverX64V3Clmul.Runtime.MemchrAligned (code jumpTargets)

@[expose] public section

/-- The registers the function does not write. -/
def rgs : List Reg64 := [.rdi, .rbx, .rbp, .r12, .r13, .r14, .r15]

/-- The entry: the return address, the constant, the `n ≥ 16` bytes. -/
structure Entry [Kraken.Labels] (m0 : MachineData) : Prop where
  stk : Mapped m0.dmem (rspOf m0) 8 ∧ NoWrap (rspOf m0) 8
  ret : WordAt m0.dmem (rspOf m0) 8 (retOf m0).toBitVec.toNat
  pool : Mapped m0.dmem (Kraken.label! memchrPool).toBitVec 16 ∧ NoWrap (Kraken.label! memchrPool).toBitVec 16
  al : (Kraken.label! memchrPool).toBitVec.toNat % 16 = 0
  k0 : WordAt m0.dmem (Kraken.label! memchrPool).toBitVec 8 72340172838076672
  k8 : WordAt m0.dmem ((Kraken.label! memchrPool).toBitVec + 8#64) 8 72340172838076672
  src : Mapped m0.dmem (reg m0 .rsi) (reg m0 .rdx).toNat ∧ NoWrap (reg m0 .rsi) (reg m0 .rdx).toNat
  len : 16 ≤ (reg m0 .rdx).toNat

/-- What the function's run keeps. -/
abbrev St (m0 m : MachineData) : Prop := Same (rspOf m0) rgs m0.dmem m0 m

/-- The byte at `p + x` is the one looked for. -/
def Hit (m0 : MachineData) (x : BitVec 64) : Prop :=
  x.toNat < (reg m0 .rdx).toNat ∧ ∃ b : UInt8,
    m0.dmem.get? (reg m0 .rsi + x) = some b ∧ b.toNat = (reg m0 .rdi).toNat % 256

/-- The first `i` bytes are not the one looked for. -/
abbrev Free (m0 : MachineData) (i : Nat) : Prop := NoByte m0.dmem (reg m0 .rsi) ((reg m0 .rdi).toNat % 256) i

/-- The byte looked for. -/
abbrev byte (m0 : MachineData) : Nat := (reg m0 .rdi).toNat % 256

/-- The word test's constants, in their registers. -/
structure Const (m0 m : MachineData) : Prop where
  rcx : reg m .rcx = swarM
  b0 : lane64 (m.zmms.get512 .mm0) 0 = splat (byte m0)
  b1 : lane64 (m.zmms.get512 .mm0) 1 = splat (byte m0)
  k0 : lane64 (m.zmms.get512 .mm1) 0 = swarK
  k1 : lane64 (m.zmms.get512 .mm1) 1 = swarK

/-- The return. -/
def Goal (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ st.data.dmem = m0.dmem ∧ st.data.df = m0.df ∧
    (∀ r ∈ rgs, reg st.data r = reg m0 r) ∧
    ((reg st.data .rax = 0#64 ∧ Free m0 (reg m0 .rdx).toNat) ∨
      (reg st.data .rax = 1#64 ∧ Hit m0 (reg st.data .rdx) ∧ Free m0 (reg st.data .rdx).toNat))

/-- The regions of a walk that reads `w` bytes at `a`. -/
def regs [Kraken.Labels] (m0 : MachineData) (w : Nat) (a : BitVec 64) : List (BitVec 64 × Nat) :=
  (rspOf m0, 8) :: ((Kraken.label! memchrPool).toBitVec, 16) :: if w = 0 then [] else [(a, w)]

end

public section

section
variable [Host] {m0 : MachineData} {k : Nat}

theorem regs_ok (he : Entry m0) {m : MachineData} (h : St m0 m) {w : Nat} {a : BitVec 64}
    (ha : w = 0 ∨ (Mapped m0.dmem a w ∧ NoWrap a w)) :
    ∀ r ∈ regs m0 w a, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 := by
  rw [h.mem]
  intro r hr
  simp only [regs, List.mem_cons] at hr
  rcases hr with rfl | rfl | hr
  · exact he.stk
  · exact he.pool
  · split at hr
    · exact nomatch hr
    · rename_i hw
      rw [List.mem_singleton] at hr
      subst hr
      exact ha.resolve_left hw

/-- **A walk's state**: the third region at `RSI + x`. -/
theorem cut_match (he : Entry m0) {m : MachineData} (h : St m0 m) (w : Nat) (x : Reg64) :
    Match (roEnv m (regs m0 w (reg m .rsi + reg m x))) (cut w x) m := by
  have hal : ((alignFact 1 16).1.eval (roEnv m (regs m0 w (reg m .rsi + reg m x)))).toNat < 1 := by
    show (BinOp.apply .and .W64 ((Kraken.label! memchrPool).toBitVec + BitVec.ofInt 64 0)
      (BitVec.ofNat 64 15)).toNat < 1
    simp only [BinOp.apply, low_W64, ext_W64, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
      BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show (15 : Nat) % 2 ^ 64 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have := he.al
    omega
  have hv : ∀ p ∈ [(RegMm.mm0, mkLanes 8 (Sym.vreg .mm0)), (.mm1, mkLanes 8 (Sym.vreg .mm1))],
      VecOk (roEnv m (regs m0 w (reg m .rsi + reg m x))) p.2 (m.zmms.get512 p.1) := fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact lanes_ok _ _
  by_cases hw : w = 0
  · subst hw
    exact ro_match rfl ⟨h.rsp0, trivial⟩ ⟨rfl, trivial⟩ ⟨hal, trivial⟩ trivial hv
  · have e1 : regs m0 w (reg m .rsi + reg m x) = [(rspOf m0, 8), ((Kraken.label! memchrPool).toBitVec, 16),
        (reg m .rsi + reg m x, w)] := by simp [regs, hw]
    have e2 : cut w x = roCut [8, 16, w] [(.rsp, .ptr 0 0)] [(memchrPool, 1)] [alignFact 1 16]
        [(.bin .add .W64 (.reg .rsi) (.reg x), 2, 0)]
        [(.mm0, mkLanes 8 (Sym.vreg .mm0)), (.mm1, mkLanes 8 (Sym.vreg .mm1))] := by simp [cut, hw]
    rw [e1] at hal hv ⊢
    rw [e2]
    exact ro_match rfl ⟨h.rsp0, trivial⟩ ⟨rfl, trivial⟩ ⟨hal, trivial⟩
      ⟨add64.trans (BitVec.add_zero _).symm, trivial⟩ hv

/-- A return leaf. -/
theorem leave (he : Entry m0) {m : MachineData} (h : St m0 m) {Rs : List (BitVec 64 × Nat)} {S : SState}
    {st : MachineState} (hm : Match (roEnv m ((rspOf m0, 8) :: Rs)) S st.data) (hd : st.data.dmem = m.dmem)
    (hpc : (Stop.ret (.load 0 0 8)).Ok (roEnv m ((rspOf m0, 8) :: Rs)) k st)
    (hsp : S.reg .rsp = some (.ptr 0 8)) (hk : (rgs.all fun r ↦ S.reg r == some (.reg r)) = true)
    (hr : (reg st.data .rax = 0#64 ∧ Free m0 (reg m0 .rdx).toNat) ∨
      (reg st.data .rax = 1#64 ∧ Hit m0 (reg st.data .rdx) ∧ Free m0 (reg st.data .rdx).toNat)) :
    Eventually (step1 Host.exe) (Goal m0) st := by
  have hret : WordAt m.dmem (rspOf m0 + BitVec.ofNat 64 0) 8 (retOf m0).toBitVec.toNat := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h.mem]
    exact he.ret
  refine .done _ ⟨ret_pc hret hpc, hm.regs .rsp _ hsp, hd.trans h.mem, hm.df.trans h.df, fun r hr' ↦ ?_, hr⟩
  have := List.all_eq_true.mp hk r hr'
  exact (hm.regs r (.reg r) (by simpa using this)).trans (h.regs r hr')

/-- The byte test: whether the byte at `RSI + x` is `DIL`. -/
theorem test_val {m : MachineData} (h : St m0 m) {a : BitVec 64} {b : UInt8} (hb : m0.dmem.get? a = some b) :
    (SBool.cmp .eq .W8 (.load 2 0 1) (.reg .rdi)).eval (roEnv m (regs m0 1 a)) = decide (b.toNat = byte m0) := by
  have h1 : (roEnv m (regs m0 1 a)).load 2 0 1 = BitVec.ofNat 64 b.toNat := by
    rw [load1]
    show BitVec.ofNat 64 ((m.dmem.get? (a + BitVec.ofNat 64 0)).getD 0).toNat = _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h.mem, hb]
    rfl
  have h2 : (SBool.cmp .eq .W8 (.load 2 0 1) (.reg .rdi)).eval (roEnv m (regs m0 1 a)) =
      (((roEnv m (regs m0 1 a)).load 2 0 1).setWidth 8 == (reg m .rdi).setWidth 8) := rfl
  rw [h2, h1, h.regs .rdi (by simp [rgs]), Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have := b.toNat_lt
  unfold byte
  omega

/-- The byte is not the one looked for: one more is tested. -/
theorem free_next {m : MachineData} (h : St m0 m) {a x : BitVec 64} (ha : a = reg m0 .rsi + x)
    (hf : Free m0 x.toNat)
    (hc : (SBool.cmp .eq .W8 (.load 2 0 1) (.reg .rdi)).eval (roEnv m (regs m0 1 a)) = false) :
    Free m0 (x.toNat + 1) := fun i hi b hb ↦ by
  by_cases hi' : i < x.toNat
  · exact hf i hi' b hb
  · obtain rfl : i = x.toNat := by omega
    rw [ofNat_self, ← ha] at hb
    exact of_decide_eq_false ((test_val h hb).symm.trans hc)

/-- The byte is the one looked for. -/
theorem hit_of (he : Entry m0) {m : MachineData} (h : St m0 m) {a x : BitVec 64} (ha : a = reg m0 .rsi + x)
    (hx : x.toNat < (reg m0 .rdx).toNat)
    (hc : (SBool.cmp .eq .W8 (.load 2 0 1) (.reg .rdi)).eval (roEnv m (regs m0 1 a)) = true) : Hit m0 x := by
  have hmap := he.src.1 x.toNat hx
  rw [ofNat_self] at hmap
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hmap
  exact ⟨hx, b, hb, of_decide_eq_true ((test_val h (ha ▸ hb)).symm.trans hc)⟩

/-- **A byte found** at the offset in RCX. -/
theorem from63 (hp : NativeRustcX64.Placed code k) (he : Entry m0) {st : MachineState} (h : St m0 st.data)
    (hpc : st.pc = Host.addrOf (k + 63)) (hx : Hit m0 (reg st.data .rcx))
    (hf : Free m0 (reg st.data .rcx).toNat) :
    Eventually (step1 Host.exe) (Goal m0) st := by
  refine ro_walk hp w63 (regs_ok he h (.inl rfl)) (cut_match he h 0 .rcx) hpc (by decide +kernel)
    ⟨fun st' hm _ hs hd ↦ ?_, trivial⟩
  exact leave he h hm hd hs (by decide +kernel) (by decide +kernel) (.inr ⟨regV hm .rax (.lit 1), by
    rw [show reg st'.data .rdx = reg st.data .rcx from regV hm .rdx (.reg .rcx)]
    exact ⟨hx, hf⟩⟩)

omit [Host] in
/-- One more than an offset below `n`. -/
theorem succ_toNat {x : BitVec 64} {n : Nat} (h : x.toNat < n) (hn : n < 2 ^ 64) : (x + 1#64).toNat = x.toNat + 1 :=
  toNat_add_of_lt (i := 1) (Nat.lt_of_le_of_lt h hn)

/-- **The last bytes**: RSI at the offset `o`, RDX of them left, RCX the one tested. -/
theorem from53 (hp : NativeRustcX64.Placed code k) (he : Entry m0) (o : Nat) : ∀ (d : Nat) {st : MachineState},
    St m0 st.data → st.pc = Host.addrOf (k + 53) → reg st.data .rsi = reg m0 .rsi + BitVec.ofNat 64 o →
    reg st.data .r8 = BitVec.ofNat 64 o → o + (reg st.data .rdx).toNat = (reg m0 .rdx).toNat →
    (reg st.data .rcx).toNat < (reg st.data .rdx).toNat → reg st.data .rax = 0#64 →
    Free m0 (o + (reg st.data .rcx).toNat) →
    (reg st.data .rdx).toNat - (reg st.data .rcx).toNat = d → Eventually (step1 Host.exe) (Goal m0) st := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro st h hpc hsi h8 hdx hcx hax hf hd0
    have hlt := (reg m0 .rdx).isLt
    have ho : (BitVec.ofNat 64 o + reg st.data .rcx).toNat = o + (reg st.data .rcx).toNat := by
      rw [BitVec.add_comm, toNat_add_of_lt (by omega)]
      omega
    have ha : reg st.data .rsi + reg st.data .rcx = reg m0 .rsi + (BitVec.ofNat 64 o + reg st.data .rcx) := by
      rw [hsi, BitVec.add_assoc]
    have hw := part he.src (x := BitVec.ofNat 64 o + reg st.data .rcx) (w := 1) (by decide) (by omega)
    refine ro_walk hp w53 (regs_ok he h (w := 1) (.inr (ha ▸ hw))) (cut_match he h 1 .rcx) hpc (by decide +kernel)
      ⟨fun st' hm hc hs hd ↦ ?_, fun st' hm hc hs hd ↦ ?_, fun st' hm hc hs hd ↦ ?_, trivial⟩
    · -- the byte
      have hcx' : reg st'.data .rcx = BitVec.ofNat 64 o + reg st.data .rcx :=
        (regV hm .rcx (.bin .add .W64 (.reg .r8) (.reg .rcx))).trans (add64.trans (congrArg (· + reg st.data .rcx) h8))
      refine from63 hp he (h.step hm hd) hs ?_ ?_ <;> rw [hcx']
      · exact hit_of he h ha (by omega) hc.1
      · rw [ho]
        exact hf
    · -- the next
      have hcx' : reg st'.data .rcx = reg st.data .rcx + 1#64 :=
        (regV hm .rcx (.bin .add .W64 (.reg .rcx) (.lit 1))).trans add64
      have hne : reg st.data .rdx ≠ reg st.data .rcx + 1#64 := fun e ↦ by
        have h1 := of_ne (of_not_t hc.1)
        rw [add64] at h1
        exact h1 e
      have hs1 := succ_toNat hcx (reg st.data .rdx).isLt
      have hlt1 : (reg st.data .rcx).toNat + 1 < (reg st.data .rdx).toNat := by
        refine Nat.lt_of_le_of_ne hcx fun e ↦ hne (BitVec.eq_of_toNat_eq ?_)
        rw [hs1, e]
      have hdx' : reg st'.data .rdx = reg st.data .rdx := regK hm .rdx
      refine ih ((reg st'.data .rdx).toNat - (reg st'.data .rcx).toNat) ?_ (h.step hm hd) hs
        ((regK hm .rsi).trans hsi) ((regK hm .r8).trans h8) ?_ ?_ ((regK hm .rax).trans hax) ?_ rfl
      · rw [hdx', hcx', hs1]
        omega
      · rw [hdx']
        exact hdx
      · rw [hdx', hcx', hs1]
        exact hlt1
      · rw [hcx', hs1, ← Nat.add_assoc, ← ho]
        exact free_next h ha (by rw [ho]; exact hf) hc.2.1
    · -- none
      have he' : reg st.data .rdx = reg st.data .rcx + 1#64 := (of_eq (of_not_f hc.1)).trans add64
      have hs1 := succ_toNat hcx (reg st.data .rdx).isLt
      rw [← he'] at hs1
      refine leave he h hm hd hs (by decide +kernel) (by decide +kernel) (.inl ⟨(regK hm .rax).trans hax, ?_⟩)
      rw [← hdx, hs1, ← Nat.add_assoc, ← ho]
      exact free_next h ha (by rw [ho]; exact hf) hc.2.1

/-- **The bytes from the offset in R8**, at most `n`. -/
theorem from42 (hp : NativeRustcX64.Placed code k) (he : Entry m0) {st : MachineState} (h : St m0 st.data)
    (hpc : st.pc = Host.addrOf (k + 42)) (hsi : reg st.data .rsi = reg m0 .rsi) (hdx : reg st.data .rdx = reg m0 .rdx)
    (h8 : (reg st.data .r8).toNat ≤ (reg m0 .rdx).toNat) (hf : Free m0 (reg st.data .r8).toNat) :
    Eventually (step1 Host.exe) (Goal m0) st := by
  refine ro_walk hp w42 (regs_ok he h (.inl rfl)) (cut_match he h 0 .rcx) hpc (by decide +kernel)
    ⟨fun st' hm hc hs hd ↦ ?_, fun st' hm hc hs hd ↦ ?_, trivial⟩
  · have hne : reg st.data .rdx ≠ reg st.data .r8 := of_ne (of_not_t hc.1)
    have hne' : (reg st.data .r8).toNat ≠ (reg m0 .rdx).toNat := fun e ↦
      hne (hdx.trans (BitVec.eq_of_toNat_eq e.symm))
    have hdx' : (reg st'.data .rdx).toNat = (reg m0 .rdx).toNat - (reg st.data .r8).toNat := by
      rw [show reg st'.data .rdx = reg st.data .rdx - reg st.data .r8 from
          (regV hm .rdx (.bin .sub .W64 (.reg .rdx) (.reg .r8))).trans sub64, hdx]
      exact NativeRustcX64.Sym.toNat_sub_of_le _ _ h8
    have hcx' : reg st'.data .rcx = 0#64 := regV hm .rcx (.lit 0)
    refine from53 hp he (reg st.data .r8).toNat _ (h.step hm hd) hs ?_ ?_ (by omega) ?_ (regV hm .rax (.lit 0)) ?_ rfl
    · rw [show reg st'.data .rsi = reg st.data .r8 + reg st.data .rsi from
        (regV hm .rsi (.bin .add .W64 (.reg .r8) (.reg .rsi))).trans add64, hsi,
        ofNat_self, BitVec.add_comm]
    · rw [ofNat_self]
      exact regK hm .r8
    · rw [hcx', hdx']
      exact Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne h8 hne')
    · rw [hcx']
      exact hf
  · refine leave he h hm hd hs (by decide +kernel) (by decide +kernel) (.inl ⟨regV hm .rax (.lit 0), ?_⟩)
    rw [← hdx, show reg st.data .rdx = reg st.data .r8 from of_eq (of_not_f hc.1)]
    exact hf

omit [Host] in
/-- `n - 16`, as the code computes it. -/
theorem sub16 {x : BitVec 64} (h : 16 ≤ x.toNat) : (x + BitVec.ofNat 64 18446744073709551600).toNat = x.toNat - 16 := by
  have e : BitVec.ofNat 64 18446744073709551600 = -(16#64) := by decide
  rw [e, ← BitVec.sub_eq_add_neg]
  exact toNat_sub_of_le (S := 16) h

/-- The byte in every place, as the code computes it. -/
theorem splat_val {m : MachineData} (h : St m0 m) {rs : List (BitVec 64 × Nat)} :
    (Sym.bin .mul .W64 (.lit 72340172838076673) (.un (.zext .W8) .W32 (.reg .rdi))).eval (roEnv m rs) =
      splat (byte m0) := by
  have e : (Sym.un (.zext .W8) .W32 (.reg .rdi)).eval (roEnv m rs) = BitVec.ofNat 64 (byte m0) := by
    show (((reg m .rdi).setWidth 8).setWidth 32).setWidth 64 = _
    rw [h.regs .rdi (by simp [rgs])]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, byte]
    omega
  have e' : (Sym.bin .mul .W64 (.lit 72340172838076673) (.un (.zext .W8) .W32 (.reg .rdi))).eval (roEnv m rs) =
      BinOp.apply .mul .W64 (BitVec.ofNat 64 72340172838076673)
        ((Sym.un (.zext .W8) .W32 (.reg .rdi)).eval (roEnv m rs)) := rfl
  rw [e', e]
  simp only [BinOp.apply, low_W64, ext_W64]
  rfl

/-- **The constants**, as the leaves that go to `16` load them. -/
theorem const_of (he : Entry m0) {m m1 : MachineData} (h : St m0 m) {w : Nat} {a : BitVec 64} {S1 : SState}
    (hm : Match (roEnv m (regs m0 w a)) S1 m1) (h0 : S1.reg .rcx = some (.lit 9259542123273814144))
    (h1 : ([0, 1].all fun j ↦ (vlookup .mm0 S1.vregs).map (fun ls ↦ vlaneAt ls j) ==
      some (.bin .mul .W64 (.lit 72340172838076673) (.un (.zext .W8) .W32 (.reg .rdi)))) = true)
    (h2 : ([0, 1].all fun j ↦ (vlookup .mm1 S1.vregs).map (fun ls ↦ vlaneAt ls j) == some (.load 1 (8 * j) 8)) =
      true) : Const m0 m1 := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h1 h2
  have l0 : (Sym.load 1 0 8).eval (roEnv m (regs m0 w a)) = swarK :=
    load_word (a := (Kraken.label! memchrPool).toBitVec) (BitVec.add_zero _)
      (show WordAt m.dmem _ 8 _ by rw [h.mem]; exact he.k0)
  have l8 : (Sym.load 1 8 8).eval (roEnv m (regs m0 w a)) = swarK :=
    load_word (a := (Kraken.label! memchrPool).toBitVec + 8#64) rfl
      (show WordAt m.dmem _ 8 _ by rw [h.mem]; exact he.k8)
  exact ⟨hm.regs .rcx _ h0, (lane_of hm (by decide) h1.1).trans (splat_val h),
    (lane_of hm (by decide) h1.2).trans (splat_val h), (lane_of hm (by decide) h2.1).trans l0,
    (lane_of hm (by decide) h2.2).trans l8⟩

/-- **The pairs of words**: 16 bytes at the offset in R8, RAX `n - 16`. -/
theorem from16 (hp : NativeRustcX64.Placed code k) (he : Entry m0) : ∀ (d : Nat) {st : MachineState},
    St m0 st.data → st.pc = Host.addrOf (k + 16) → reg st.data .rsi = reg m0 .rsi → reg st.data .rdx = reg m0 .rdx →
    (reg st.data .rax).toNat = (reg m0 .rdx).toNat - 16 → (reg st.data .r8).toNat + 16 ≤ (reg m0 .rdx).toNat →
    Const m0 st.data → Free m0 (reg st.data .r8).toNat →
    (reg m0 .rdx).toNat - (reg st.data .r8).toNat = d → Eventually (step1 Host.exe) (Goal m0) st := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro st h hpc hsi hdx hax h8 hK hf hd0
    have hlt := (reg m0 .rdx).isLt
    have hw := part he.src (x := reg st.data .r8) (w := 16) (by decide) h8
    have h16 : ((16#64 : BitVec 64) + reg st.data .r8).toNat = (reg st.data .r8).toNat + 16 := by
      rw [BitVec.add_comm]
      exact toNat_add_of_lt (i := 16) (by omega)
    -- Two words that pass the test have no such byte.
    have hf16 : ∀ {c : SBool}, c = .cmp .eq .W64 (.bin .and .W64 (.bin .or .W64 (.bin .sub .W64 (.vreg .mm1 1)
        (.bin .xor .W64 (.vreg .mm0 1) (.load 2 8 8))) (.bin .xor .W64 (.vreg .mm0 1) (.load 2 8 8)))
        (.bin .and .W64 (.bin .or .W64 (.bin .sub .W64 (.vreg .mm1 0) (.bin .xor .W64 (.vreg .mm0 0) (.load 2 0 8)))
          (.bin .xor .W64 (.vreg .mm0 0) (.load 2 0 8))) (.reg .rcx))) (.reg .rcx) →
        c.eval (roEnv st.data (regs m0 16 (reg st.data .rsi + reg st.data .r8))) = true →
        Free m0 ((reg st.data .r8).toNat + 16) := fun hc ht ↦ by
      subst hc
      have h1 := of_eq ht
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at h1
      simp only [show (roEnv st.data (regs m0 16 (reg st.data .rsi + reg st.data .r8))).zmms = st.data.zmms.get512 from
        rfl, show (roEnv st.data (regs m0 16 (reg st.data .rsi + reg st.data .r8))).regs .rcx = reg st.data .rcx from
        rfl, hK.b0, hK.b1, hK.k0, hK.k1, hK.rcx] at h1
      intro i hi b hb
      by_cases hi' : i < (reg st.data .r8).toNat
      · exact hf i hi' b hb
      · have h2 := block_free (Nat.mod_lt _ (by decide)) h1 (j := i - (reg st.data .r8).toNat) (by omega)
        have h3 : (roEnv st.data (regs m0 16 (reg st.data .rsi + reg st.data .r8))).mem0.get?
            ((roEnv st.data (regs m0 16 (reg st.data .rsi + reg st.data .r8))).base 2 +
              BitVec.ofNat 64 (i - (reg st.data .r8).toNat)) = some b := by
          show st.data.dmem.get? (reg st.data .rsi + reg st.data .r8 + _) = _
          rw [h.mem, hsi, ← ofNat_self (reg st.data .r8), addr_add, ofNat_self,
            show (reg st.data .r8).toNat + (i - (reg st.data .r8).toNat) = i by omega]
          exact hb
        rw [h3] at h2
        exact h2
    refine ro_walk hp w16 (regs_ok he h (w := 16) (.inr (hsi ▸ hw))) (cut_match he h 16 .r8) hpc (by decide +kernel)
      ⟨fun st' hm hc hs hd ↦ ?_, fun st' hm hc hs hd ↦ ?_, fun st' hm hc hs hd ↦ ?_, trivial⟩
    · refine from42 hp he (h.step hm hd) hs ((regK hm .rsi).trans hsi) ((regK hm .rdx).trans hdx) ?_ ?_ <;>
        rw [show reg st'.data .r8 = reg st.data .r8 from regK hm .r8]
      · omega
      · exact hf
    · have h8' : (reg st'.data .r8).toNat = (reg st.data .r8).toNat + 16 := by
        rw [show reg st'.data .r8 = 16#64 + reg st.data .r8 from
            (regV hm .r8 (.bin .add .W64 (.lit 16) (.reg .r8))).trans add64, h16]
      have hle : ((16#64 : BitVec 64) + reg st.data .r8).toNat ≤ (reg st.data .rax).toNat := by
        have := of_ule hc.1
        rw [add64] at this
        exact this
      refine ih ((reg m0 .rdx).toNat - (reg st'.data .r8).toNat) (by omega) (h.step hm hd) hs
        ((regK hm .rsi).trans hsi) ((regK hm .rdx).trans hdx) ?_ (by omega) ?_ ?_ rfl
      · rw [show reg st'.data .rax = reg st.data .rax from regK hm .rax]
        exact hax
      · exact ⟨(regK hm .rcx).trans hK.rcx,
          (lane_of hm (v := .vreg .mm0 0) (by decide) (by decide +kernel)).trans hK.b0,
          (lane_of hm (v := .vreg .mm0 1) (by decide) (by decide +kernel)).trans hK.b1,
          (lane_of hm (v := .vreg .mm1 0) (by decide) (by decide +kernel)).trans hK.k0,
          (lane_of hm (v := .vreg .mm1 1) (by decide) (by decide +kernel)).trans hK.k1⟩
      · rw [h8']
        exact hf16 rfl (of_not_f hc.2.1)
    · refine from42 hp he (h.step hm hd) hs ((regK hm .rsi).trans hsi) ((regK hm .rdx).trans hdx) ?_ ?_ <;>
        rw [show reg st'.data .r8 = 16#64 + reg st.data .r8 from
            (regV hm .r8 (.bin .add .W64 (.lit 16) (.reg .r8))).trans add64, h16]
      · exact h8
      · exact hf16 rfl (of_not_f hc.2.1)

/-- **The bytes before the first aligned one**: R8 of them, at most 7, RCX the one tested. -/
theorem from33 (hp : NativeRustcX64.Placed code k) (he : Entry m0) : ∀ (d : Nat) {st : MachineState},
    St m0 st.data → st.pc = Host.addrOf (k + 33) → reg st.data .rsi = reg m0 .rsi → reg st.data .rdx = reg m0 .rdx →
    (reg st.data .r8).toNat ≤ 7 → (reg st.data .rcx).toNat < (reg st.data .r8).toNat →
    Free m0 (reg st.data .rcx).toNat → (reg st.data .r8).toNat - (reg st.data .rcx).toNat = d →
    Eventually (step1 Host.exe) (Goal m0) st := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro st h hpc hsi hdx h8 hcx hf hd0
    have hn := he.len
    have hw := part he.src (x := reg st.data .rcx) (w := 1) (by decide) (by omega)
    have hs1 := succ_toNat hcx (reg st.data .r8).isLt
    have hnext := free_next h (a := reg st.data .rsi + reg st.data .rcx) (x := reg st.data .rcx) (by rw [hsi])
      hf
    have hlast : (SBool.not (.cmp .eq .W64 (.reg .r8) (.bin .add .W64 (.reg .rcx) (.lit 1)))).eval
        (roEnv st.data (regs m0 1 (reg st.data .rsi + reg st.data .rcx))) = false →
        (reg st.data .r8).toNat = (reg st.data .rcx).toNat + 1 := fun hc ↦ by
      rw [← hs1]
      exact congrArg BitVec.toNat ((of_eq (of_not_f hc)).trans add64)
    refine ro_walk hp w33 (regs_ok he h (w := 1) (.inr (hsi ▸ hw))) (cut_match he h 1 .rcx) hpc (by decide +kernel)
      ⟨fun st' hm hc hs hd ↦ ?_, fun st' hm hc hs hd ↦ ?_, fun st' hm hc hs hd ↦ ?_, fun st' hm hc hs hd ↦ ?_, trivial⟩
    · refine from63 hp he (h.step hm hd) hs ?_ ?_ <;>
        rw [show reg st'.data .rcx = reg st.data .rcx from regK hm .rcx]
      · exact hit_of he h (by rw [hsi]) (by omega) hc.1
      · exact hf
    · have hcx' : reg st'.data .rcx = reg st.data .rcx + 1#64 :=
      (regV hm .rcx (.bin .add .W64 (.reg .rcx) (.lit 1))).trans add64
      have h8' : reg st'.data .r8 = reg st.data .r8 := regK hm .r8
      have hlt1 : (reg st.data .rcx).toNat + 1 < (reg st.data .r8).toNat := by
        refine Nat.lt_of_le_of_ne hcx fun e ↦ ?_
        have h1 := of_ne (of_not_t hc.1)
        rw [add64] at h1
        exact h1 (BitVec.eq_of_toNat_eq (by rw [hs1, e]) : reg st.data .r8 = reg st.data .rcx + 1#64)
      refine ih ((reg st'.data .r8).toNat - (reg st'.data .rcx).toNat) ?_ (h.step hm hd) hs
        ((regK hm .rsi).trans hsi) ((regK hm .rdx).trans hdx) (by rw [h8']; exact h8) ?_ ?_ rfl
      · rw [h8', hcx', hs1]
        omega
      · rw [h8', hcx', hs1]
        exact hlt1
      · rw [hcx', hs1]
        exact hnext hc.2.1
    · have hle := of_ule hc.1
      rw [add64] at hle
      have hle' : (reg st.data .r8).toNat ≤ (reg m0 .rdx).toNat - 16 := by
        rw [← sub16 hn, ← hdx]
        exact hle
      refine from16 hp he _ (h.step hm hd) hs ((regK hm .rsi).trans hsi) ((regK hm .rdx).trans hdx)
        ?_ ?_ (const_of he h hm (by decide +kernel) (by decide +kernel) (by decide +kernel)) ?_ rfl
      · rw [show reg st'.data .rax = reg st.data .rdx + BitVec.ofNat 64 18446744073709551600 from
          (regV hm .rax (.bin .add .W64 (.reg .rdx) (.lit 18446744073709551600))).trans add64, hdx, sub16 hn]
      · rw [show reg st'.data .r8 = reg st.data .r8 from regK hm .r8]
        omega
      · rw [show reg st'.data .r8 = reg st.data .r8 from regK hm .r8, hlast hc.2.1]
        exact hnext hc.2.2.1
    · refine from42 hp he (h.step hm hd) hs ((regK hm .rsi).trans hsi) ((regK hm .rdx).trans hdx) ?_ ?_ <;>
        rw [show reg st'.data .r8 = reg st.data .r8 from regK hm .r8]
      · omega
      · rw [hlast hc.2.1]
        exact hnext hc.2.2.1

/-- The bytes to the next multiple of 8, as the code computes them. -/
def toAl : Sym :=
  .bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.reg .rsi) (.lit 7)) (.lit 18446744073709551608)) (.reg .rsi)

omit [Host] in
/-- Clearing the low three bits takes `y % 8` off. -/
theorem and_mask8 (y : BitVec 64) :
    y &&& BitVec.ofNat 64 18446744073709551608 = y - BitVec.ofNat 64 (y.toNat % 8) := by
  have hM : ∀ i < 64, (BitVec.ofNat 64 18446744073709551608).getLsbD i = decide (3 ≤ i) := by decide +kernel
  have h : y &&& BitVec.ofNat 64 18446744073709551608 = (y >>> 3) <<< 3 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, hM i hi, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h3 : i < 3
    · simp [h3, show ¬ 3 ≤ i by omega]
    · rw [show 3 + (i - 3) = i by omega]
      simp [h3, hi, show 3 ≤ i by omega]
  rw [h]
  have hy := y.isLt
  apply BitVec.eq_of_toNat_eq
  rw [toNat_sub_of_le (S := y.toNat % 8) (Nat.mod_le _ _), BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
  · omega
  · exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) hy

omit [Host] in
/-- **The bytes to the next address that is a multiple of 8**: at most 7. -/
theorem to_aligned (x : BitVec 64) :
    ((x + 7#64) &&& BitVec.ofNat 64 18446744073709551608) - x = BitVec.ofNat 64 (7 - (x + 7#64).toNat % 8) := by
  rw [and_mask8]
  have h : (x + 7#64).toNat % 8 ≤ 7 := by omega
  generalize (x + 7#64).toNat % 8 = r at h
  rw [show BitVec.ofNat 64 (7 - r) = 7#64 - BitVec.ofNat 64 r from by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_sub_of_le (r := 7#64) (S := r) h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl]
  generalize BitVec.ofNat 64 r = z
  bv_omega

/-- **The entry.** -/
theorem from0 (hp : NativeRustcX64.Placed code k) (he : Entry m0) :
    Eventually (step1 Host.exe) (Goal m0) ⟨m0, Host.addrOf (k + 0)⟩ := by
  have h : St m0 m0 := ⟨rfl, rfl, fun _ _ ↦ rfl, rfl⟩
  refine ro_walk (st := ⟨m0, Host.addrOf (k + 0)⟩) hp wEntry (regs_ok he h (.inl rfl)) (cut_match he h 0 .rcx) rfl
    (by decide +kernel)
    ⟨fun st' hm hc hs hd ↦ ?_, fun st' hm hc hs hd ↦ ?_, trivial⟩
  · have h8 : reg st'.data .r8 = BitVec.ofNat 64 (7 - (reg m0 .rsi + 7#64).toNat % 8) := by
      refine (regV hm .r8 toAl).trans ?_
      rw [toAl, sub64, ev_and, add64]
      exact to_aligned _
    have h8n : (reg st'.data .r8).toNat = 7 - (reg m0 .rsi + 7#64).toNat % 8 := by
      rw [h8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hne : reg st'.data .r8 ≠ 0#64 := fun e ↦ by
      have h1 := of_ne (of_not_t hc.1)
      rw [ev_and, add64] at h1
      refine h1 ?_
      have h2 := (regV hm .r8 toAl).symm.trans e
      rw [toAl, sub64, ev_and, add64] at h2
      exact (BitVec.sub_eq_iff_eq_add.mp h2).trans (BitVec.zero_add _)
    have hcx : reg st'.data .rcx = 0#64 := regV hm .rcx (.lit 0)
    refine from33 hp he _ (h.step hm hd) hs (regK hm .rsi) (regK hm .rdx) (by omega) ?_ ?_ rfl <;> rw [hcx]
    · exact Nat.pos_of_ne_zero fun e ↦ hne (BitVec.eq_of_toNat_eq e)
    · exact fun i hi ↦ absurd hi (Nat.not_lt_zero i)
  · have h8 : reg st'.data .r8 = 0#64 := regV hm .r8 (.lit 0)
    refine from16 hp he _ (h.step hm hd) hs (regK hm .rsi) (regK hm .rdx) ?_ ?_
      (const_of he h hm (by decide +kernel) (by decide +kernel) (by decide +kernel)) ?_ rfl
    · rw [show reg st'.data .rax = reg m0 .rdx + BitVec.ofNat 64 18446744073709551600 from
        (regV hm .rax (.bin .add .W64 (.reg .rdx) (.lit 18446744073709551600))).trans add64, sub16 he.len]
    · rw [h8]
      exact (Nat.zero_add _).symm ▸ he.len
    · rw [h8]
      exact fun i hi ↦ absurd hi (Nat.not_lt_zero i)

end

/-- **`memchr_aligned` meets its contract.** -/
theorem memchr_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {rt : Runtime} {S : Nat} : MemchrSpec rt S := by
  intro σ m0 ⟨h0, hs, hn, ⟨hpool, hal⟩, hk0, hk8⟩
  rw [show Kraken.label! memchrLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  obtain ⟨hr1, hr2⟩ := ret_word h0.1.1.1
  have he : Entry m0 := ⟨⟨hr1, h0.1.1.1.2.1⟩, hr2, ⟨hpool.1, hpool.2.1⟩, hal, hk0, hk8,
    ⟨hs.1, hs.2.1⟩, hn⟩
  refine (from0 hp he).mono fun st ⟨h1, h2, h3, h4, h5, h6⟩ ↦
    .inl ⟨h1, h2, ?_, h6.imp id fun ⟨a, ⟨b, c⟩, d⟩ ↦ ⟨a, b, c, d⟩⟩
  refine Eff.of_scratch h0 (by rw [h3]; exact fun _ h ↦ h) (by rw [h3]; exact fun _ _ ↦ rfl) (fun r hr ↦ ?_)
    (h4.trans h0.1.2.1)
  refine h5 r ?_
  cases r <;> first
    | (cases hr; done)
    | simp [rgs]

#guard_axioms memchr_spec

end

end ProverAsm.Runtime.Topo.Memchr
