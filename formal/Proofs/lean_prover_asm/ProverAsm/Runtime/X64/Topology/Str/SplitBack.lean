module

public import ProverAsm.Runtime.X64.BcmpDf
public import ProverAsm.Runtime.X64.Topology.KeptOff
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public import Elf.X64.Frame
public import Elf.X64.Sym.ReplaceLow
public import ProverAsm.Runtime.X64.Topology.HashSet.Kit
public import ProverAsm.Runtime.X64.Topology.Str.SplitScan
public import ProverAsm.Runtime.X64.CallRule
import all Kraken.X64.Semantics
-- The walks' states, whose registers and writes the proofs read.
import all ProverAsm.Runtime.X64.Topology.Str.SplitWalks
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `SplitInternal::<char>::next_back` meets its contracts

`split_done_spec`: a finished split. `split_back_spec`: the entry (`from0`), the search (`Str/SplitScan.lean`), then the
call of `bcmp` on the byte found (`from119`), which says yes since the character is that byte, and the return with the
part after it (`from138`); or the return with all that was left (`from165`).

`Mid` is the state between the walks: the frame, and the memory off the function's stack as at the entry.
-/

namespace ProverAsm.Runtime.Topo.SplitBack

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverAsm.Runtime.Topo.HashSet
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverX64V3Clmul.Runtime.SplitNextBack (code jumpTargets)

@[expose] public section

/-- The range the function writes: the split. -/
def Ws (m0 : MachineData) : List Blk := [(reg m0 .rdi, 72)]

/-- The ranges it only reads. -/
def Rs [Kraken.Labels] : List Blk := [((Kraken.label! splitPool).toBitVec, 16), (gotAddr "bcmp", 8)]

/-- The pushed registers. -/
def pu : List (Reg64 × Nat) := [(.rbx, 80), (.r12, 88), (.r13, 96), (.r14, 104), (.r15, 112), (.rbp, 120)]

/-- **The entry**: the contract's precondition. -/
structure Entry [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (p : BitVec 64) (n a e : Nat) (x : UInt8)
    (m0 : MachineData) : Prop where
  ok : CallOk rt S σ [] m0
  out : OutOk σ S m0 (reg m0 .rdi) 72
  txt : CallerBytes σ S m0 p n
  ae : a ≤ e
  en : e ≤ n
  off : ∀ i < n, ¬ InRange (reg m0 .rdi) 72 (p + BitVec.ofNat 64 i)
  split : SplitAt m0.dmem (reg m0 .rdi) p n a e x
  pool : SwarPool σ S m0 splitPool
  apart : Apart (reg m0 .rdi) 72 (Kraken.label! splitPool).toBitVec 16

/-- The frame's words that stay: the separator's address, its size, the split's start and the text's length. -/
def exs (m0 : MachineData) (n a : Nat) : List (Nat × BitVec 64) :=
  [(48, reg m0 .rdi + BitVec.ofNat 64 48), (72, 1#64), (56, BitVec.ofNat 64 a), (64, BitVec.ofNat 64 n)]

/-- **The state between the walks.** -/
structure Mid (S : Nat) (m0 : MachineData) (d : Nat) (ex : List (Nat × BitVec 64)) (m : MachineData) : Prop where
  kept : Kept m0.dmem m.dmem
  same : ∀ q, ¬ scratchRet m0 S q → m.dmem.get? q = m0.dmem.get? q
  frame : Fr 128 d ex pu [] m0 m
  rbp : reg m .rbp = fr 128 m0 + 120#64

/-- A walk's environment. -/
abbrev envS [Host] (k j : Nat) (m0 m : MachineData) : Env := wenv 128 m0 (Ws m0) Rs m (Host.addrOf (k + j)).toBitVec

/-- What the function's run reaches: the contract's return. -/
def Goal [Host] (rt : Runtime) (S : Nat) (σ : RtState) (p : BitVec 64) (n a e : Nat) (x : UInt8) (m0 : MachineData)
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Eff rt S σ σ (InRange (reg m0 .rdi) 72) [] [] m0 st.data ∧
    ((∃ i, a ≤ i ∧ i < e ∧ m0.dmem.get? (p + BitVec.ofNat 64 i) = some x ∧ NoSep m0.dmem p x (i + 1) e ∧
        reg st.data .rax = p + BitVec.ofNat 64 (i + 1) ∧ reg st.data .rdx = BitVec.ofNat 64 (e - (i + 1)) ∧
        SplitAt st.data.dmem (reg m0 .rdi) p n a i x) ∨
      (NoSep m0.dmem p x a e ∧ reg st.data .rax = p + BitVec.ofNat 64 a ∧
        reg st.data .rdx = BitVec.ofNat 64 (e - a) ∧
        st.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 65) = some 1))

/-- The search's input, after the entry. -/
def inp (m0 : MachineData) (p : BitVec 64) (n a e : Nat) (x : UInt8) (d : DataMem) : In where
  b := fr 128 m0 + 8#64
  v := reg m0 .rdi
  p := p
  a := a
  L := e - a
  n := n
  x := x
  d := d
  df := false

/-- `r10 + r12`: the separator's place in the text. -/
def posS : Sym := .bin .add .W64 (.reg .r10) (.reg .r12)

/-- The flags the code joins before the call: the character's end is past the text's, or it overflows. -/
def pastS : SBool :=
  .and (.not (.cmp .ult .W64 (.bin .add .W64 (.lit 1) posS) (.reg .r11)))
    (.not (.cmp .eq .W64 (.bin .add .W64 (.lit 1) posS) (.reg .r11)))

@[inherit_doc pastS]
def overS : SBool := .cmp .addC .W64 (.lit 1) posS

@[inherit_doc pastS]
def badS : SBool :=
  .cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.reg .rdx) (.ite pastS (.lit 1) (.lit 0)))
    (.bin .merge .W8 (.reg .rcx) (.ite overS (.lit 1) (.lit 0)))) (.lit 0)

end

public section

section
variable [Kraken.Labels] {env : Env}

/-- Neither flag: the code goes on. -/
theorem bad_val (h1 : pastS.eval env = false) (h2 : overS.eval env = false) : badS.eval env = true := by
  have e : badS.eval env = (low .W8 (BinOp.apply .or .W8
      (BinOp.apply .merge .W8 (env.regs .rdx) (if pastS.eval env then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
      (BinOp.apply .merge .W8 (env.regs .rcx) (if overS.eval env then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) ==
      low .W8 (BitVec.ofNat 64 0)) := rfl
  have hm : ∀ v : BitVec 64, low .W8 (BinOp.apply .merge .W8 v (BitVec.ofNat 64 0)) = low .W8 (BitVec.ofNat 64 0) :=
    fun v ↦ setWidth_replaceLow v (low .W8 (BitVec.ofNat 64 0))
  have ho : ∀ u v : BitVec 64, BinOp.apply .or .W8 u v = ext .W8 (low .W8 u ||| low .W8 v) := fun _ _ ↦ rfl
  rw [e, h1, h2, ho]
  simp only [Bool.false_eq_true, ↓reduceIte, hm]
  decide +kernel

/-- `bcmp`'s result, tested on 32 bits. -/
theorem eq_val (h : (env.regs .rax).setWidth 32 = 0) :
    (SBool.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.reg .rax)) (.un .trunc .W32 (.reg .rax)))
      (.lit 0)).eval env = true := by
  have e : (SBool.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.reg .rax)) (.un .trunc .W32 (.reg .rax)))
      (.lit 0)).eval env = (low .W32 (BinOp.apply .and .W32 (ext .W32 (low .W32 (env.regs .rax)))
        (ext .W32 (low .W32 (env.regs .rax)))) == low .W32 (BitVec.ofNat 64 0)) := rfl
  rw [e, show low .W32 (env.regs .rax) = 0 from h]
  decide +kernel

/-- An aligned region. -/
theorem al_bound {r : Nat} {A : BitVec 64} (hb : env.base r = A) (h : A.toNat % 16 = 0) :
    ((alignFact r 16).1.eval env).toNat < (alignFact r 16).2 := by
  show (BinOp.apply .and .W64 (env.base r + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
  rw [hb]
  simp only [BinOp.apply, low_W64, ext_W64, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_and,
    BitVec.toNat_ofNat]
  rw [show 15 % 2 ^ 64 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

end

/-- A byte as a word of one byte. -/
theorem byte1 {d : DataMem} {b : BitVec 64} {o : Nat} (h : d.get? (b + BitVec.ofNat 64 o) = some 1) :
    ∀ i < 1, d.get? (b + BitVec.ofNat 64 (o + i)) = some (byteOf (BitVec.ofNat 64 1) i) := fun i hi ↦ by
  obtain rfl : i = 0 := by omega
  rw [Nat.add_zero, h]
  rfl

theorem saved_all (r : Reg64) (h : calleeSaved r = true) : r ∈ ([] : List Reg64) ∨ r ∈ pu.map (·.1) := by
  cases r <;> first
    | (cases h; done)
    | simp [pu]

section
variable [Host] {rt : Runtime} {S S0 k : Nat} {σ : RtState} {p : BitVec 64} {n a e : Nat} {x : UInt8}
  {m0 m m1 : MachineData}

theorem Entry.pre (he : Entry rt S σ p n a e x m0) : RtPre rt S σ m0 := he.ok.1.1

theorem Entry.lt (he : Entry rt S σ p n a e x m0) : n < 2 ^ 64 :=
  he.split.len.2 ▸ Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)

theorem ws_win (he : Entry rt S σ p n a e x m0) (hk : Kept m0.dmem m.dmem) : ∀ w ∈ Ws m0, Win S m0 m w := fun w hw ↦ by
  rw [Ws, List.mem_singleton] at hw
  subst hw
  exact caller_all hk he.out.1 (Nat.succ_pos 71)

theorem env_wf (he : Entry rt S σ p n a e x m0) (hS : 128 ≤ S) (hk : Kept m0.dmem m.dmem) {j : Nat} :
    (envS k j m0 m).WFRo := by
  have hb : "bcmp" ∈ runtimeSyms := by simp [runtimeSyms]
  refine wenv_wf he.pre.1 hS (stackAt_of_kept he.pre.1 hk) (fun r hr ↦ ?_) (List.pairwise_singleton _ _) fun w hw r hr ↦ ?_
  · rcases List.mem_append.mp hr with hr | hr
    · exact ws_win he hk r hr
    · simp only [Rs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact caller_all hk he.pool.1.1 (Nat.succ_pos 15)
      · exact slot_all hk he.pre hb
  · rw [Ws, List.mem_singleton] at hw
    subst hw
    simp only [Rs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact he.apart
    · exact slot_apart he.pre he.out (Nat.succ_pos 71) hb

omit [Host] in
/-- The bytes the caller gave, off the function's stack. -/
theorem same_word (hs : ∀ q, ¬ scratchRet m0 S q → m.dmem.get? q = m0.dmem.get? q) {b : BitVec 64} {N : Nat}
    (hc : CallerBytes σ S m0 b N) {o w v : Nat} (ho : o + w ≤ N) (h : WordAt m0.dmem (b + BitVec.ofNat 64 o) w v) :
    WordAt m.dmem (b + BitVec.ofNat 64 o) w v := h.of_agree fun i hi ↦ hs _ (by
  rw [addr_add]
  exact (hc.2.2 (o + i) (by omega)).2)

omit [Host] in
/-- One such byte. -/
theorem same_byte (hs : ∀ q, ¬ scratchRet m0 S q → m.dmem.get? q = m0.dmem.get? q) {b : BitVec 64} {N : Nat}
    (hc : CallerBytes σ S m0 b N) {o : Nat} (ho : o < N) :
    m.dmem.get? (b + BitVec.ofNat 64 o) = m0.dmem.get? (b + BitVec.ofNat 64 o) := hs _ (hc.2.2 o ho).2

/-- **A walk of the function**, with the known bytes `kn`. -/
theorem walkS (hp : NativeRustcX64.Placed code k) (he : Entry rt S σ p n a e x m0) (hS : 128 ≤ S) {st : MachineState}
    (hk0 : Kept m0.dmem st.data.dmem) (hs0 : ∀ q, ¬ scratchRet m0 S q → st.data.dmem.get? q = m0.dmem.get? q)
    {i : Nat} (j : Nat) {kn : List Write} {regs : List (Reg64 × Sym)} {lv : List Leaf}
    (hw : run code jumpTargets cuts i (cut (base ++ kn) regs) = some lv) (hpc : st.pc = Host.addrOf (k + i))
    (hj : retsTo j lv = true) (hr : AllOf (fun p ↦ st.data.regs.get64 p.1 = p.2.eval (envS k j m0 st.data)) regs)
    (hkn : ∀ w ∈ kn, ∀ i < w.n, st.data.dmem.get? ((envS k j m0 st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (envS k j m0 st.data)) i))
    (lim : List (Nat × Nat × Nat)) (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true)
    {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st' : MachineState, lf.Holds (envS k j m0 st.data) k st' →
      Kept st.data.dmem st'.data.dmem → SameOutside st.data.dmem st'.data.dmem (InLim (envS k j m0 st.data) lim) →
      Eventually (step1 Host.exe) Q st') lv) : Eventually (step1 Host.exe) Q st := by
  refine wstep hp hw (env_wf he hS hk0) hpc hj rfl ⟨rfl, rfl, rfl, rfl, trivial⟩ hr ⟨rfl, rfl, trivial⟩ (fun w hw ↦ ?_)
    trivial ⟨al_bound rfl he.pool.1.2, trivial⟩ lim hlim fun lf hlf ↦ mem_of_allOf cont hlf
  rcases List.mem_append.mp hw with hw | hw
  · simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · have hb : "bcmp" ∈ runtimeSyms := by simp [runtimeSyms]
      obtain ⟨h1, -, -⟩ := he.pre.2.2.2.2.1.1 "bcmp" hb
      have h2 := (h1.of_agree fun i hi ↦ hs0 _ (he.pre.2.2.2.2.2 "bcmp" hb i hi) :
        WordAt st.data.dmem (gotAddr "bcmp") 8 _)
      refine WordAt.bytes ?_
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact h2
    · exact byte1 ((same_byte hs0 he.out.1 (by decide)).trans he.split.size)
    · exact byte1 ((same_byte hs0 he.out.1 (by decide)).trans he.split.trail)
  · exact hkn w hw

/-- A leaf that writes only the frame leaves the memory off the stack alone. -/
theorem off_same (he : Entry rt S σ p n a e x m0) (hS : 128 ≤ S) (hk0 : Kept m0.dmem m.dmem) {j : Nat} {S1 : SState}
    (hm : Match (envS k j m0 m) S1 m1) (hw : writesWithin S1 [(0, 0, 128)] = true)
    (h : ∀ q, ¬ scratchRet m0 S q → m.dmem.get? q = m0.dmem.get? q) :
    ∀ q, ¬ scratchRet m0 S q → m1.dmem.get? q = m0.dmem.get? q := fun q hq ↦ by
  refine (hm.sameOutside_within (env_wf he hS hk0) hw q fun ⟨y, hy, b, sz, hb, h1, h2⟩ ↦ hq ?_).trans (h q hq)
  rw [List.mem_singleton] at hy
  subst hy
  have hb : some (fr 128 m0, 136) = some (b, sz) := hb
  cases hb
  have h3 := he.pre.1.1
  simp only at h1 h2
  rw [fr_toNat he.pre.1 hS] at h1 h2
  rw [scratchRet_iff h3 he.pre.1.2.1]
  omega

/-- A word that a walk writes to the frame. -/
theorem frame_word {j : Nat} {S1 : SState} (hm : Match (envS k j m0 m) S1 m1) (o : Nat) (v : Sym) {y : BitVec 64}
    (ho : o + 8 ≤ 136) (hw : ((List.range 8).all fun i ↦ findWrite 0 (o + i) S1.mem == some (v, i)) = true)
    (hv : v.eval (envS k j m0 m) = y) : WordAt m1.dmem (fr 128 m0 + BitVec.ofNat 64 o) 8 y.toNat := by
  have := word_written hm (r := 0) (b := fr 128 m0) (sz := 136) rfl ho (v := v)
    (fun i hi ↦ beq_iff_eq.mp (List.all_eq_true.mp hw i (List.mem_range.mpr hi)))
    (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  rwa [hv] at this

/-- A word that a walk writes to the split. -/
theorem split_word {j : Nat} {S1 : SState} (hm : Match (envS k j m0 m) S1 m1) (o : Nat) (v : Sym) {y : Nat}
    (ho : o + 8 ≤ 72) (hw : ((List.range 8).all fun i ↦ findWrite 1 (o + i) S1.mem == some (v, i)) = true)
    (hv : (v.eval (envS k j m0 m)).toNat = y) : WordAt m1.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 y := by
  have := word_written hm (r := 1) (b := reg m0 .rdi) (sz := 72) rfl ho (v := v)
    (fun i hi ↦ beq_iff_eq.mp (List.all_eq_true.mp hw i (List.mem_range.mpr hi)))
    (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  rwa [hv] at this

/-- A field of the split, as a walk loads it. -/
theorem split_load (hM : ∀ q, ¬ scratchRet m0 S q → m.dmem.get? q = m0.dmem.get? q)
    (he : Entry rt S σ p n a e x m0) {j o v : Nat} (ho : o + 8 ≤ 72)
    (h : WordAt m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 v) :
    (Sym.load 1 o 8).eval (envS k j m0 m) = BitVec.ofNat 64 v :=
  load_word (env := envS k j m0 m) (a := reg m0 .rdi + BitVec.ofNat 64 o) rfl (same_word hM he.out.1 ho h)

/-- The known slots of the frame. -/
theorem slots_known {d : Nat} {ex : List (Nat × BitVec 64)} (hM : Mid S m0 d ex m)
    (h1 : (48, reg m0 .rdi + BitVec.ofNat 64 48) ∈ ex) (h2 : (72, 1#64) ∈ ex) {j : Nat} :
    ∀ w ∈ slots, ∀ i < w.n,
      m.dmem.get? ((envS k j m0 m).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (envS k j m0 m)) i) := fun w hw ↦ by
  simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact (hM.frame.saved _ (List.mem_append_left _ h1)).bytes
  · exact (hM.frame.saved _ (List.mem_append_left _ h2)).bytes

/-- **The function's effect**, from its writes: the frame, then the split. -/
theorem eff_of (he : Entry rt S σ p n a e x m0) {d : Nat} {ex : List (Nat × BitVec 64)}
    (hM : Mid S m0 d ex m) {j : Nat} {lim : List (Nat × Nat × Nat)} (hk : Kept m.dmem m1.dmem)
    (hsm : ∀ q, ¬ scratch m0 S q → scratchRet m0 S q → m.dmem.get? q = m0.dmem.get? q)
    (hs : SameOutside m.dmem m1.dmem (InLim (envS k j m0 m) lim)) (hl : limOk 0 [72] lim = true)
    (hr : ∀ r, calleeSaved r = true → m1.regs.get64 r = m0.regs.get64 r) (hd : m1.df = false) :
    Eff rt S σ σ (InRange (reg m0 .rdi) 72) [] [] m0 m1 := by
  have hW : WrOk σ [] m0 fun q ↦ scratch m0 S q ∨ InRange (reg m0 .rdi) 72 q :=
    WrOk.of he.ok he.out fun _ _ ↦ not_inBlks_nil
  have hl0 : σ.live.Perm ([] ++ σ.live) := List.Perm.refl _
  refine ((Body.start (W := fun q ↦ scratch m0 S q ∨ InRange (reg m0 .rdi) 72 q) he.pre hl0).write (m' := m1)
    (V := fun q ↦ scratch m0 S q ∨ InRange (reg m0 .rdi) 72 q) hW (fun q hq ↦ hk q (hM.kept q hq)) (fun q hq ↦ ?_)
    fun q hq ↦ .inl hq).eff hl0 (List.Perm.refl _) (fun _ h ↦ h) hr hd
  have h1 : m.dmem.get? q = m0.dmem.get? q := by
    by_cases h : scratchRet m0 S q
    · exact hsm q (fun h ↦ hq (.inl h)) h
    · exact hM.same q h
  refine (hs q fun hin ↦ hq (.inr ?_)).trans h1
  rcases inLim (Ws := Ws m0) hl hin with h | ⟨w, hw, h⟩
  · omega
  · rw [Ws, List.mem_singleton] at hw
    subst hw
    exact (Sym.inRange_iff he.out.1.2.1).mpr h

/-- The return address stays. -/
theorem ra_same (he : Entry rt S σ p n a e x m0) {d : Nat} {ex : List (Nat × BitVec 64)} (hM : Mid S m0 d ex m) :
    ∀ q, ¬ scratch m0 S q → scratchRet m0 S q → m.dmem.get? q = m0.dmem.get? q := fun q h1 h2 ↦ by
  have h3 := he.pre.1.1
  have h4 := he.pre.1.2.1
  rw [scratch_iff h3] at h1
  rw [scratchRet_iff h3 h4] at h2
  have e1 : fr 128 m0 + BitVec.ofNat 64 128 = rspOf m0 := BitVec.sub_add_cancel _ _
  have w1 : WordAt m.dmem (rspOf m0) 8 (retOf m0).toBitVec.toNat := by
    have := hM.frame.saved _ mem_ra
    rwa [e1] at this
  have w0 := (ret_word he.pre.1).2
  have hq : q = rspOf m0 + BitVec.ofNat 64 (q.toNat - (rspOf m0).toNat) :=
    BitVec.eq_of_toNat_eq (by rw [toNat_add_of_lt (by omega)]; omega)
  rw [hq, w1.byte (by omega), w0.byte (by omega)]

/-! ## The returns -/

/-- **From `165`**: there is no separator. -/
theorem from165 (hp : NativeRustcX64.Placed code k) (he : Entry rt S σ p n a e x m0) (hS : 128 ≤ S) {st : MachineState}
    (hM : Mid S m0 8 (exs m0 n a) st.data) (hdi : reg st.data .rdi = reg m0 .rdi) (h15 : reg st.data .r15 = 0#64)
    (hax : reg st.data .rax = p) (hno : NoSep m0.dmem p x a e) (hpc : st.pc = Host.addrOf (k + 165)) :
    Eventually (step1 Host.exe) (Goal rt S σ p n a e x m0) st := by
  refine walkS hp he hS hM.kept hM.same 0 w165 hpc rfl
    ⟨hM.frame.rsp, hM.rbp, hdi.trans (BitVec.add_zero _).symm, h15, trivial⟩
    (slots_known hM (by simp [exs]) (by simp [exs])) [(1, 40, 48), (1, 65, 66)] (by decide +kernel)
    ⟨fun st1 h hk hs ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc1⟩ := h
  obtain ⟨g1, g2, g3, g4⟩ := hM.frame.back hm (by decide +kernel) (by decide +kernel) rfl saved_all hpc1
  have ls := split_load (k := k) (j := 0) hM.same he (by decide) he.split.start
  have lt := split_load (k := k) (j := 0) hM.same he (by decide) he.split.stop
  refine .done _ ⟨g1, g2, eff_of he hM hk (ra_same he hM) hs rfl g3 g4, .inr ⟨hno, ?_, ?_, ?_⟩⟩
  · refine (regV hm .rax (.bin .add .W64 (.load 1 0 8) (.reg .rax))).trans (add64.trans ?_)
    rw [ls, BitVec.add_comm]
    exact congrArg (· + BitVec.ofNat 64 a) hax
  · refine (regV hm .rdx (.bin .sub .W64 (.load 1 8 8) (.load 1 0 8))).trans (sub64.trans ?_)
    rw [ls, lt]
    exact sub_val he.ae
  · have := word_written hm (r := 1) (o := 65) (n := 1) (b := reg m0 .rdi) (sz := 72) rfl (by decide) (v := .lit 1)
      (by decide +kernel) (show (1#64).toNat < 256 ^ 1 by decide)
    have := this.byte (i := 0) (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact this.trans (show some (UInt8.ofNat ((1#64).toNat / 256 ^ 0)) = some 1 by decide)

/-- **From `138`**, `bcmp`'s return: the character is there. -/
theorem from138 (hp : NativeRustcX64.Placed code k) (he : Entry rt S σ p n a e x m0) (hS : 128 ≤ S) {st : MachineState}
    (hM : Mid S m0 8 ((32, reg m0 .rdi) :: (40, p) :: exs m0 n a) st.data) {i : Nat} (hai : a ≤ i) (hie : i < e)
    (h14 : reg st.data .r14 = BitVec.ofNat 64 i) (h15 : reg st.data .r15 = BitVec.ofNat 64 (i + 1))
    (hax : (reg st.data .rax).setWidth 32 = 0) (hx : m0.dmem.get? (p + BitVec.ofNat 64 i) = some x)
    (hno : NoSep m0.dmem p x (i + 1) e) (hpc : st.pc = Host.addrOf (k + 138)) :
    Eventually (step1 Host.exe) (Goal rt S σ p n a e x m0) st := by
  have hlt := he.lt
  have hen := he.en
  refine walkS (kn := slots2) hp he hS hM.kept hM.same 0
    w138 hpc rfl ⟨hM.frame.rsp, hM.rbp, trivial⟩ (fun w hw ↦ ?_) [(1, 0, 72)] (by decide +kernel)
    ⟨fun st1 h _ _ ↦ ?_, fun st1 h _ _ ↦ ?_, fun st1 h hk _ ↦ ?_, trivial⟩
  · rcases List.mem_append.mp hw with hw | hw
    · exact slots_known hM (by simp [exs]) (by simp [exs]) w hw
    · rw [List.mem_singleton] at hw
      subst hw
      have := hM.frame.saved (32, reg m0 .rdi) (by simp)
      have e0 : (Sym.ptr 1 0).eval (envS k 0 m0 st.data) = reg m0 .rdi := BitVec.add_zero _
      rw [e0]
      exact this.bytes
  · exact absurd (eq_val hax) (Bool.eq_false_iff.mp (of_not_t h.2.1.2.1))
  · exact absurd (eq_val hax) (Bool.eq_false_iff.mp (of_not_t h.2.1.2.1))
  obtain ⟨hm, -, hpc1⟩ := h
  have hs : SameOutside st.data.dmem st1.data.dmem (InLim (envS k 0 m0 st.data) [(1, 8, 16), (1, 40, 48)]) :=
    hm.sameOutside_within (env_wf he hS hM.kept) (by decide +kernel)
  obtain ⟨g1, g2, g3, g4⟩ := hM.frame.back hm (by decide +kernel) (by decide +kernel) rfl saved_all hpc1
  have lt := split_load (k := k) (j := 0) hM.same he (by decide) he.split.stop
  have lp : (Sym.load 0 40 8).eval (envS k 0 m0 st.data) = p := hM.frame.load (by simp)
  have hv := he.out.1.2.1
  unfold NoWrap at hv
  -- The fields the walk leaves alone.
  have keep : ∀ o, o < 72 → (o < 8 ∨ 16 ≤ o) → (o < 40 ∨ 48 ≤ o) →
      st1.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 o) = m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 o) :=
    fun o h1 h2 h3 ↦ by
      refine (hs _ fun ⟨y, hy, b, sz, hb, h4, h5⟩ ↦ ?_).trans (same_byte hM.same he.out.1 h1)
      have ho : (reg m0 .rdi + BitVec.ofNat 64 o).toNat = (reg m0 .rdi).toNat + o := toNat_add_of_lt (by omega)
      rw [ho] at h4 h5
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> cases (show some (reg m0 .rdi, 72) = some (b, sz) from hb) <;>
        simp only at h4 h5 <;> omega
  have keepW : ∀ {o v : Nat}, o + 8 ≤ 72 → (o + 8 ≤ 8 ∨ 16 ≤ o) → (o + 8 ≤ 40 ∨ 48 ≤ o) →
      WordAt m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 v →
      WordAt st1.data.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 v := fun h1 h2 h3 h ↦ h.of_agree fun i hi ↦ by
    rw [addr_add]
    exact keep _ (by omega) (by omega) (by omega)
  have v14 : ((Sym.reg .r14).eval (envS k 0 m0 st.data)).toNat = i := (congrArg BitVec.toNat h14).trans (num (by omega))
  refine .done _ ⟨g1, g2, eff_of he hM hk (ra_same he hM) hs rfl g3 g4, .inl ⟨i, hai, hie, hx, hno, ?_, ?_, ?_⟩⟩
  · refine (regV hm .rax (.bin .add .W64 (.reg .r15) (.load 0 40 8))).trans (add64.trans ?_)
    rw [lp, BitVec.add_comm]
    exact congrArg (p + ·) h15
  · refine (regV hm .rdx (.bin .sub .W64 (.load 1 8 8) (.reg .r15))).trans (sub64.trans ?_)
    rw [lt]
    exact (congrArg (BitVec.ofNat 64 e - ·) h15).trans (sub_val hie)
  · exact {
      start := keepW (by decide) (by decide) (by decide) he.split.start
      stop := split_word hm 8 (.reg .r14) (by decide) (by decide +kernel) v14
      ptr := keepW (by decide) (by decide) (by decide) he.split.ptr
      len := keepW (by decide) (by decide) (by decide) he.split.len
      front := keepW (by decide) (by decide) (by decide) he.split.front
      back := split_word hm 40 (.reg .r14) (by decide) (by decide +kernel) v14
      sep := (keep 48 (by decide) (by decide) (by decide)).trans he.split.sep
      size := (keep 56 (by decide) (by decide) (by decide)).trans he.split.size
      trail := (keep 64 (by decide) (by decide) (by decide)).trans he.split.trail
      going := (keep 65 (by decide) (by decide) (by decide)).trans he.split.going }

omit [Host] in
/-- One byte of memory. -/
theorem bytes_one {d : DataMem} {b : BitVec 64} {y : UInt8} (h : d.get? b = some y) :
    NativeRustcX64.bytesOf d b 1 = [y] := by
  simp only [NativeRustcX64.bytesOf, List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, h,
    Option.getD_some]

/-- **From `119`**: the separator is at `i`; the call of `bcmp`. -/
theorem from119 (hp : NativeRustcX64.Placed code k) (hcmp : BcmpSpecDf S0) (he : Entry rt S σ p n a e x m0)
    (hS : 128 + S0 ≤ S) {st : MachineState} (hM : Mid S m0 8 (exs m0 n a) st.data)
    (hdi : reg st.data .rdi = reg m0 .rdi) (h15 : reg st.data .r15 = 0#64) (hax : reg st.data .rax = p) {i : Nat}
    (hai : a ≤ i) (hie : i < e) (h10 : reg st.data .r10 = BitVec.ofNat 64 a)
    (h11 : reg st.data .r11 = BitVec.ofNat 64 n)
    (h12 : reg st.data .r12 = BitVec.ofNat 64 (i - a)) (hx : m0.dmem.get? (p + BitVec.ofNat 64 i) = some x)
    (hno : NoSep m0.dmem p x (i + 1) e) (hpc : st.pc = Host.addrOf (k + 119)) :
    Eventually (step1 Host.exe) (Goal rt S σ p n a e x m0) st := by
  have hS' : 128 ≤ S := by omega
  have hlt := he.lt
  have hen := he.en
  have hpos : posS.eval (envS k 138 m0 st.data) = BitVec.ofNat 64 i := by
    refine add64.trans ?_
    show reg st.data .r10 + reg st.data .r12 = _
    rw [h10, h12, ← BitVec.ofNat_add, Nat.add_sub_cancel' hai]
  have hend : (Sym.bin .add .W64 (.lit 1) posS).eval (envS k 138 m0 st.data) = BitVec.ofNat 64 (i + 1) := by
    rw [add64, hpos, BitVec.add_comm, BitVec.ofNat_add]
    rfl
  have hbad : badS.eval (envS k 138 m0 st.data) = true := by
    refine bad_val ?_ ?_
    · refine above64.trans (decide_eq_false ?_)
      rw [hend, num (by omega), show (Sym.reg .r11).eval (envS k 138 m0 st.data) = _ from h11, num hlt]
      omega
    · show CmpOp.apply .addC .W64 (BitVec.ofNat 64 1) (posS.eval (envS k 138 m0 st.data)) = false
      rw [hpos]
      simp only [CmpOp.apply, low_W64, bne_eq_false_iff_eq]
      show ((BitVec.ofNat 64 1 + BitVec.ofNat 64 i).toNat : Int) =
        ((BitVec.ofNat 64 1).toNat : Int) + ((BitVec.ofNat 64 i).toNat : Int)
      rw [← BitVec.ofNat_add, num (by omega), num (by omega), num (by omega)]
      omega
  have hneg : (SBool.cmp .ult .W64 posS (.lit 0)).eval (envS k 138 m0 st.data) ≠ true := fun h ↦
    Nat.not_lt_zero _ (of_decide_eq_true (ult64.symm.trans h))
  refine walkS hp he hS' hM.kept hM.same 138 w119 hpc rfl
    ⟨hM.frame.rsp, hM.rbp, hdi.trans (BitVec.add_zero _).symm, h15, trivial⟩
    (slots_known hM (by simp [exs]) (by simp [exs])) [(0, 0, 48), (1, 0, 72)] (by decide +kernel)
    ⟨fun st1 h _ _ ↦ absurd h.2.1.2.1 hneg, fun st1 h _ _ ↦ absurd h.2.1.2.1 hneg,
      fun st1 h _ _ ↦ absurd hbad (Bool.eq_false_iff.mp (of_not_t h.2.1.2.1)),
      fun st1 h _ _ ↦ absurd hbad (Bool.eq_false_iff.mp (of_not_t h.2.1.2.1)), fun st1 h hk _ ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc1⟩ := h
  have hs : SameOutside st.data.dmem st1.data.dmem (InLim (envS k 138 m0 st.data) [(0, 0, 48)]) :=
    hm.sameOutside_within (env_wf he hS' hM.kept) (by decide +kernel)
  have hF := ((hM.frame.next (b := 48) (d' := 0) he.pre.1 hS' (ws_win he hM.kept) hm hs rfl (by simp [aboveOk, exs, pu])
    (by decide +kernel) rfl).add (frame_word hm 40 (.reg .rax) (by decide) (by decide +kernel) hax)).add
    (frame_word hm 32 (.ptr 1 0) (by decide) (by decide +kernel) (BitVec.add_zero _))
  have hs1 := off_same he hS' hM.kept hm (by decide +kernel) hM.same
  have hk1 : Kept m0.dmem st1.data.dmem := fun q hq ↦ hk q (hM.kept q hq)
  have hsp1 : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 128 := hF.rsp0
  -- `bcmp`'s arguments.
  have adi : reg st1.data .rdi = p + BitVec.ofNat 64 i := by
    refine (regV hm .rdi (.bin .add .W64 (.reg .rax) posS)).trans (add64.trans ?_)
    rw [hpos]
    exact congrArg (· + BitVec.ofNat 64 i) hax
  have asi : reg st1.data .rsi = reg m0 .rdi + BitVec.ofNat 64 48 := regV hm .rsi (.ptr 1 48)
  have adx : (reg st1.data .rdx).toNat = 1 := congrArg BitVec.toNat (regV hm .rdx (.lit 1))
  have g1 : st1.data.dmem.get? (p + BitVec.ofNat 64 i) = some x := (same_byte hs1 he.txt (by omega)).trans hx
  have g2 : st1.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 48) = some x :=
    (same_byte hs1 he.out.1 (by decide)).trans he.split.sep
  have one : ∀ {b : BitVec 64} {y : UInt8}, st1.data.dmem.get? b = some y → Mapped st1.data.dmem b 1 ∧ NoWrap b 1 :=
    fun {b y} h ↦ ⟨fun j hj ↦ by
      obtain rfl : j = 0 := by omega
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h]
      rfl, by unfold NoWrap; have := b.isLt; omega⟩
  have hpre : BcmpPre S0 st1.data := by
    unfold BcmpPre
    simp only [adi, asi, adx]
    exact ⟨stackOk_down he.pre.1 (stackAt_of_kept he.pre.1 hk1) hsp1 hS, (one g1).1, (one g2).1, (one g1).2, (one g2).2⟩
  refine Eventually.bind (hcmp.call_keeps hpc1.1 hpre (by call_rule hF.df)) fun st2 ⟨⟨r1, r2, r3, r4, r5⟩, r6⟩ ↦ ?_
  simp only [adi, asi, adx] at r3
  have hoff : ∀ q, ¬ scratchRet m0 S q → ¬ scratch st1.data S0 q := fun q hq h ↦ hq (by
    have h1 := he.pre.1.1
    have h2 : (rspOf st1.data).toNat = (rspOf m0).toNat - 128 := by rw [hsp1]; exact fr_toNat he.pre.1 hS'
    rw [scratch_iff (by omega), h2] at h
    rw [scratchRet_iff h1 he.pre.1.2.1]
    omega)
  have hF2 := hF.call (b := 8) r5.1 r2 (r6.trans hF.df) r4 (by simp [aboveOk, exs, pu]) (fun o h1 h2 h ↦ by
    have h3 := he.pre.1.1
    have h4 : (rspOf st1.data).toNat = (rspOf m0).toNat - 128 := by rw [hsp1]; exact fr_toNat he.pre.1 hS'
    rw [scratch_iff (by omega), h4, fr_off he.pre.1 hS' h2] at h
    omega) rfl
  have hM2 : Mid S m0 8 ((32, reg m0 .rdi) :: (40, p) :: exs m0 n a) st2.data :=
    ⟨fun q hq ↦ r5.2 q (hk1 q hq), fun q hq ↦ (r4 q (hoff q hq)).trans (hs1 q hq), hF2,
      (r5.1 .rbp rfl).trans (regV hm .rbp (.ptr 0 120))⟩
  exact from138 hp he hS' hM2 hai hie ((r5.1 .r14 rfl).trans ((regV hm .r14 posS).trans hpos))
    ((r5.1 .r15 rfl).trans ((regV hm .r15 (.bin .add .W64 (.lit 1) posS)).trans hend))
    (r3.mpr ((bytes_one g1).trans (bytes_one g2).symm)) hx hno (r1.trans hpc1.2)

/-! ## The entry -/

/-- **The entry**: from the search on, by its end. -/
theorem from0 (hp : NativeRustcX64.Placed code k) (hcmp : BcmpSpecDf S0) (he : Entry rt S σ p n a e x m0)
    (hS : 128 + S0 ≤ S) :
    Eventually (step1 Host.exe) (Goal rt S σ p n a e x m0) ⟨m0, Host.addrOf (k + 0)⟩ := by
  have hS' : 128 ≤ S := by omega
  have hlt := he.lt
  have hen := he.en
  have hae := he.ae
  have hf := fr_toNat he.pre.1 hS'
  have hr1 := he.pre.1.2.1
  have hr0 := he.pre.1.1
  have ls := split_load (k := k) (j := 0) (fun _ _ ↦ rfl) he (by decide) he.split.start
  have lp := split_load (k := k) (j := 0) (fun _ _ ↦ rfl) he (by decide) he.split.ptr
  have ln := split_load (k := k) (j := 0) (fun _ _ ↦ rfl) he (by decide) he.split.len
  have lf := split_load (k := k) (j := 0) (fun _ _ ↦ rfl) he (by decide) he.split.front
  have lb := split_load (k := k) (j := 0) (fun _ _ ↦ rfl) he (by decide) he.split.back
  rw [ofNat_self] at lp
  have lg : (SBool.cmp .eq .W8 (.load 1 65 1) (.lit 0)).eval (envS k 0 m0 m0) = true := by
    have e1 : (SBool.cmp .eq .W8 (.load 1 65 1) (.lit 0)).eval (envS k 0 m0 m0) =
        CmpOp.apply .eq .W8 ((envS k 0 m0 m0).load 1 65 1) (BitVec.ofNat 64 0) := rfl
    rw [e1, load1]
    show CmpOp.apply .eq .W8 (BitVec.ofNat 64 ((m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 65)).getD 0).toNat) _ = _
    rw [he.split.going]
    decide +kernel
  refine walkS (st := ⟨m0, Host.addrOf (k + 0)⟩) (kn := []) hp he hS' (fun _ h ↦ h) (fun _ _ ↦ rfl) 0 wEntry rfl rfl
    ⟨(BitVec.sub_add_cancel _ _).symm, (BitVec.add_zero _).symm, trivial⟩ (fun _ h ↦ nomatch h)
    [(0, 8, 128), (1, 65, 66)] (by decide +kernel)
    ⟨fun st h _ _ ↦ ?_, fun st h hk _ ↦ ?_, fun st h _ _ ↦ ?_, trivial⟩
  · have h1 := of_decide_eq_true (ult64.symm.trans h.2.1.1)
    rw [lb, lf, num (by omega), num (by omega)] at h1
    omega
  swap
  · exact absurd lg (Bool.eq_false_iff.mp h.2.1.1)
  obtain ⟨hm, -, hpc⟩ := h
  have hs : SameOutside m0.dmem st.data.dmem (InLim (envS k 0 m0 m0) [(0, 8, 128)]) :=
    hm.sameOutside_within (env_wf he hS' fun _ h ↦ h) (by decide +kernel)
  have hsame := off_same he hS' (fun _ h ↦ h) hm (by decide +kernel) fun _ _ ↦ rfl
  have hF0 := Fr.start he.pre.1 hS' (ws_win he fun _ h ↦ h) he.ok.1.2.1 hm hs (d := 8) (pu := pu) (cs := []) rfl
    (by decide +kernel) (by decide +kernel) rfl
  have w64 := frame_word hm 64 (.load 1 24 8) (by decide) (by decide +kernel) ln
  have w56 := frame_word hm 56 (.load 1 32 8) (by decide) (by decide +kernel) lf
  have w72 := frame_word hm 72 (.lit 1) (y := 1#64) (by decide) (by decide +kernel) rfl
  have w48 := frame_word hm 48 (.ptr 1 48) (y := reg m0 .rdi + BitVec.ofNat 64 48) (by decide) (by decide +kernel) rfl
  have w8 := frame_word hm 8 (.bin .add .W64 (.load 1 16 8) (.lit 18446744073709551615)) (by decide)
    (by decide +kernel) (add64.trans (congrArg (· + BitVec.ofNat 64 18446744073709551615) lp))
  have hF := (((hF0.add w64).add w56).add w72).add w48
  have hM : Mid S m0 8 (exs m0 n a) st.data := ⟨hk, hsame, hF, regV hm .rbp (.ptr 0 120)⟩
  -- The search.
  have hb : ∀ o, fr 128 m0 + 8#64 + BitVec.ofNat 64 o = fr 128 m0 + BitVec.ofNat 64 (8 + o) := fun o ↦
    addr_add _ 8 o
  have hO : (inp m0 p n a e x st.data.dmem).Ok := {
    stk := ⟨fun i hi ↦ by
        show (st.data.dmem.get? (fr 128 m0 + 8#64 + BitVec.ofNat 64 i)).isSome
        rw [hb]
        exact hk _ (stackOk_mapped he.pre.1 (frame_scr he.pre.1 hS' (by omega))), by
        show (fr 128 m0 + 8#64).toNat + 128 ≤ 2 ^ 64
        rw [show (fr 128 m0 + 8#64).toNat = _ from fr_off he.pre.1 hS' (o := 8) (by decide)]
        omega⟩
    self := ⟨fun i hi ↦ hk _ (he.out.1.1 i hi), he.out.1.2.1⟩
    pool := ⟨fun i hi ↦ hk _ (he.pool.1.1.1 i hi), he.pool.1.1.2.1⟩
    txt := ⟨fun i hi ↦ hk _ (he.txt.1 i hi), he.txt.2.1⟩
    le := by show a + (e - a) ≤ n; omega
    lt := hlt
    sep := (same_byte hsame he.out.1 (by decide)).trans he.split.sep
    s0 := by
      show WordAt st.data.dmem (fr 128 m0 + 8#64 + _) 8 _
      rw [hb]
      exact w8
    s40 := by
      show WordAt st.data.dmem (fr 128 m0 + 8#64 + _) 8 _
      rw [hb]
      exact w48
    s48 := by
      show WordAt st.data.dmem (fr 128 m0 + 8#64 + _) 8 _
      rw [hb]
      exact w56
    s56 := by
      show WordAt st.data.dmem (fr 128 m0 + 8#64 + _) 8 _
      rw [hb]
      exact w64 }
  have k0 : (Sym.load 2 0 8).eval (envS k 0 m0 m0) = swarK :=
    load_word (a := (Kraken.label! splitPool).toBitVec) (BitVec.add_zero _) he.pool.2.1
  have k8 : (Sym.load 2 8 8).eval (envS k 0 m0 m0) = swarK :=
    load_word (a := (Kraken.label! splitPool).toBitVec + 8#64) rfl he.pool.2.2
  have hA : At (inp m0 p n a e x st.data.dmem) st.data := {
    mem := rfl
    rsp := hF.rsp
    rbp := (regV hm .rbp (.ptr 0 120)).trans (hb 112).symm
    rdi := (regV hm .rdi (.ptr 1 0)).trans (BitVec.add_zero _)
    r15 := regV hm .r15 (.lit 0)
    rax := (regV hm .rax (.load 1 16 8)).trans lp
    rbx := by
      refine (regV hm .rbx (.bin .add .W64 (.lit 7) (.bin .add .W64 (.load 1 16 8) (.load 1 32 8)))).trans
        (add64.trans ?_)
      rw [add64, lp, lf, BitVec.add_comm]
      show p + BitVec.ofNat 64 a + 7#64 = p + BitVec.ofNat 64 a + 0#64 + 7#64
      rw [BitVec.add_zero]
    r13 := regV hm .r13 (.lit 9259542123273814144)
    k0 := (lane_of hm (v := .load 2 0 8) (by decide) (by decide +kernel)).trans k0
    k1 := (lane_of hm (v := .load 2 8 8) (by decide) (by decide +kernel)).trans k8
    df := hF.df }
  refine Eventually.bind (scan hp hO hA hpc ((regV hm .r10 (.load 1 32 8)).trans lf)
    ((regV hm .r11 (.load 1 24 8)).trans ln) ((regV hm .r12 (.load 1 40 8)).trans (lb.trans ?_)))
    fun st2 ⟨h2, h10, h11, hend⟩ ↦ ?_
  · show _ = BitVec.ofNat 64 (a + (e - a))
    rw [Nat.add_sub_cancel' hae]
  have hd2 : st2.data.dmem = st.data.dmem := h2.mem
  have hM2 : Mid S m0 8 (exs m0 n a) st2.data := ⟨hd2 ▸ hk, hd2 ▸ hsame,
    ⟨h2.rsp, fun q hq ↦ hd2 ▸ hF.saved q hq, fun _ h ↦ (nomatch h), h2.df⟩, h2.rbp.trans (hb 112)⟩
  -- The search's text is the entry's.
  have q0 : ∀ i, i < e - a → st.data.dmem.get? ((inp m0 p n a e x st.data.dmem).q i) =
      m0.dmem.get? (p + BitVec.ofNat 64 (a + i)) := fun i hi ↦ by
    rw [show (inp m0 p n a e x st.data.dmem).q i = p + BitVec.ofNat 64 (a + i) from addr_add _ a i]
    exact same_byte hsame he.txt (by omega)
  have no : ∀ j, Off (inp m0 p n a e x st.data.dmem) j → NoSep m0.dmem p x (a + j) e := fun j hj i h1 h2 h3 ↦ by
    refine hj (i - a) (by omega) (show i - a < e - a by omega) ((q0 _ (by omega)).trans ?_)
    rwa [show a + (i - a) = i by omega]
  rcases hend with ⟨hpc2, i, hi, h12, hx, hoff⟩ | ⟨hpc2, hoff⟩
  · have hi : i < e - a := hi
    refine from119 hp hcmp he hS hM2 h2.rdi h2.r15 h2.rax (i := a + i) (by omega) (by omega) h10 h11
      (by rw [Nat.add_sub_cancel_left]; exact h12) ((q0 i hi).symm.trans hx) (no _ hoff) hpc2
  · exact from165 hp he hS' hM2 h2.rdi h2.r15 h2.rax (no 0 hoff) hpc2

end

/-- **`next_back` of a split that is not finished**, with 128 bytes of stack besides `bcmp`'s `S0`. The direction flag
is clear at both ends of the call of `bcmp`. -/
theorem split_back_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {rt : Runtime} {S S0 : Nat}
    (hcmp : BcmpSpecDf S0) (hS : 128 + S0 ≤ S) : SplitBackSpec rt S := by
  intro σ p n a e x m0 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  rw [show Kraken.label! splitBackLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  exact (from0 hp hcmp ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ hS).mono fun st hg ↦ .inl hg

/-- **`next_back` of a finished split**, with 128 bytes of stack. -/
theorem split_done_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {rt : Runtime} {S : Nat} (hS : 128 ≤ S) :
    SplitDoneSpec rt S := by
  intro σ m0 ⟨h0, ho, hd⟩
  rw [show Kraken.label! splitBackLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  have hst := h0.1.1.1
  have hself : ∀ w ∈ Ws m0, Win S m0 m0 w := fun w hw ↦ by
    rw [Ws, List.mem_singleton] at hw
    subst hw
    exact caller_all (fun _ h ↦ h) ho.1 (Nat.succ_pos 71)
  have hpr : fr 128 m0 + 128#64 = rspOf m0 := BitVec.sub_add_cancel _ _
  refine wstep (st := ⟨m0, Host.addrOf (k + 0)⟩) (j := 0) (Ws := Ws m0) (Rs := []) hp wDone
    (wenv_wf hst hS (stackAt_of_kept hst fun _ h ↦ h) (fun r hr ↦ hself r (by simpa using hr)) (List.pairwise_singleton _ _)
      fun _ _ _ h ↦ nomatch h) rfl rfl rfl ⟨rfl, rfl, trivial⟩ ⟨hpr.symm, (BitVec.add_zero _).symm, trivial⟩ trivial
    (fun w hw ↦ ?_) trivial trivial [(0, 80, 128)] (by decide +kernel) fun lf hlf st h hk hs ↦ ?_
  · rw [List.mem_singleton] at hw
    subst hw
    exact byte1 hd
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm, -, hpc⟩ := h
  have hr := (ret_word hst).2
  rw [← hpr] at hr
  refine .done _ (.inl ⟨?_, ?_, Eff.of_scratch h0 hk (hs.mono fun q hq ↦ ?_) (regs_saved hm)
    (hm.df.trans h0.1.2.1), regV hm .rax (.lit 0)⟩)
  · refine (show st.pc = Int64.ofBitVec _ from hpc).trans ?_
    rw [show (Sym.load 0 128 8).eval (wenv 128 m0 (Ws m0) [] m0 (Host.addrOf (k + 0)).toBitVec) = _ from
      load_word rfl hr, ofNat_self]
    exact Int64.ofBitVec_toBitVec _
  · refine (regV hm .rsp (.ptr 0 136)).trans ?_
    show rspOf m0 - 128#64 + 136#64 = _
    bv_omega
  · obtain ⟨y, hy, b, sz, hb, h1, h2⟩ := hq
    rw [List.mem_singleton] at hy
    subst hy
    cases (show some (fr 128 m0, 136) = some (b, sz) from hb)
    simp only at h1 h2
    rw [fr_toNat hst hS] at h1 h2
    have h3 := hst.1
    rw [scratch_iff h3]
    omega

#guard_axioms split_back_spec
#guard_axioms split_done_spec

end

end ProverAsm.Runtime.Topo.SplitBack
