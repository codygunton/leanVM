module

public import ProverAsm.Layout.X64.Build.Jobs.Counters.Walks
public import ProverAsm.Layout.Jobs.WordsEff
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Heavy
public import ProverX64V3Clmul.Pool.Fixups.Common
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Runtime.RegsIn
public import ProverAsm.Contract.Commit.Layout

/-!
# What the bytecode counters' trampoline's proofs share (x86-64)

- `cenv m st rs ro`: the environment of a machine state `st` in a run from `m`: region 0 the frame
  (`stackBelow m 48`, 56 bytes: the five pushes, the slot a panic's call pushes its return address
  to, and the return address), then the regions `rs`, those of `ro` read-only; `cenv_wf`.
- `cval gpow bc`: the words the trampoline writes, slot `i` `gpow[bytecode_count[i]]`;
- `Filled`: memory outside the frame is the entry's with the words `[lo, hi)` of the column the
  trampoline's;
- `Ctx`: the facts of a run from the entry `m`, `De` the memory after the pushes; `At`: the facts
  at a task's head or a slot, the words `[c.start·w, hi)` written;
- `Within`: the bytes that a claim's walk may read and write; `cenv_in`: an environment within them;
- `At.read`: the bytes the trampoline reads are the entry's; `At.word`: so are their words.
-/

namespace ProverAsm.Layout.X64.Build.Jobs.Counters

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Pool.Fixups (load_eval load0_eval apart_of_bytes wordAt_lt word_of_agree)
open ProverAsm.Runtime (WordAt wordOf Claim scratch scratchRet EnvIn RegsIn)
open ProverAsm.Contract.Layout LeanVM.Parameters ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open scoped Classical

@[expose] public section

/-- The environment of `st` in a run from `m`: the frame, then `rs`, `ro` read-only. -/
abbrev cenv (m st : MachineData) (rs : List (BitVec 64 × Nat)) (ro : List Nat)
    (vars : Nat → BitVec 64 := fun _ ↦ 0) (ret : BitVec 64 := 0) : Env :=
  { Env.ofMachine st ((stackBelow m 48, 56) :: rs) vars ret with roRegions := ro }

/-- The frame's region: 56 bytes from 48 below `m`'s RSP. -/
def InFrame (m : MachineData) (p : BitVec 64) : Prop := InRange (stackBelow m 48) 56 p

/-- The frame's byte at offset `j`. -/
abbrev fr (m : MachineData) (j : Nat) : BitVec 64 := stackBelow m 48 + BitVec.ofNat 64 j

/-- **The bytes of a claim `c`'s walk are within `Rd` and `Wr`**: the frame, what the trampoline reads, the claim's
words. -/
structure Within (Rd Wr : BitVec 64 → Prop) (m : MachineData) (y : CountersEnv) (w n : Nat) (gpow : Array K)
    (bc : Array Nat)
    (c : Claim) : Prop where
  frame : ∀ i < 56, Rd (fr m i) ∧ Wr (fr m i)
  reads : ∀ q, InRegions (countersReads y gpow bc) q → Rd q
  words : ∀ q, wordsW [y.base] w n c q → Rd q ∧ Wr q

/-- The words the trampoline writes: slot `i` gets `gpow[bytecode_count[i]]`. -/
def cval (gpow : Array K) (bc : Array Nat) : Nat → Nat → BitVec 64 :=
  fun _ i ↦ kWord (gpow.getD (bc.getD i 0) 0)

/-- Memory `d` outside the frame is `m`'s with the words `[lo, hi)` of the column the
trampoline's. -/
def Filled (y : CountersEnv) (gpow : Array K) (bc : Array Nat) (m : MachineData) (lo hi : Nat)
    (d : DataMem) : Prop :=
  ∀ q, ¬ InFrame m q → d.get? q =
    if InWordsOf [y.base] lo hi 0 q then some (wordsByte [y.base] (cval gpow bc) 0 q) else m.dmem.get? q

/-- **The indices that the claims read are in bounds**: each of the `n` slots has a count, below `gpow`'s length. So
no
claim panics. -/
def CountersBound (n : Nat) (gpow : Array K) (bc : Array Nat) : Prop :=
  n ≤ bc.size ∧ ∀ i (h : i < bc.size), i < n → bc[i] < gpow.size

/-- The saved registers' frame offsets. -/
def savedAt : List (Reg64 × Nat) := [(.rbx, 8), (.r12, 16), (.r13, 24), (.r14, 32), (.r15, 40)]

/-- A run's facts from the entry `m`, `De` the memory after the pushes. -/
structure Ctx (m : MachineData) (y : CountersEnv) (w n : Nat) (gpow : Array K) (bc : Array Nat) (S : Nat)
    (De : DataMem) : Prop where
  nf : NoWrap (stackBelow m 48) 56
  apart : ∀ p, CountersJ y n gpow bc p → ¬ InFrame m p
  ret : ∀ j < 8, De.get? (rspOf m + BitVec.ofNat 64 j) = m.dmem.get? (rspOf m + BitVec.ofNat 64 j)
  saved : ∀ x ∈ savedAt, WordAt De (fr m x.2) 8 (reg m x.1).toNat
  hS : 48 ≤ S
  stk : StackOk m S
  stkJ : ∀ p, scratchRet m S p → ¬ CountersJ y n gpow bc p
  inv : CountersInv y w n gpow bc m.dmem
  bound : CountersBound n gpow bc

/-- The facts at a task's head or a slot of task `t` of the claim `c`, the words
`[c.start·w, hi)` written. -/
structure At (m : MachineData) (y : CountersEnv) (w n : Nat) (gpow : Array K) (bc : Array Nat)
    (De : DataMem) (c : Claim) (t hi : Nat) (st : MachineData) : Prop where
  rsp : rspOf st = stackBelow m 40
  frame : Mapped st.dmem (stackBelow m 48) 56
  hiF : ∀ j, 8 ≤ j → j < 56 → st.dmem.get? (fr m j) = De.get? (fr m j)
  out : Filled y gpow bc m (c.start * w) hi st.dmem
  hin : hi ≤ n
  kept : Kept m.dmem st.dmem
  df : st.df = m.df
  rbx : reg st .rbx = BitVec.ofNat 64 (8 * t)
  r14 : reg st .r14 = -BitVec.ofNat 64 t
  r11 : reg st .r11 = y.e
  rcx : reg st .rcx = BitVec.ofNat 64 c.stop
  rsi : reg st .rsi = BitVec.ofNat 64 t
  rbp : reg st .rbp = reg m .rbp

/-- At slot `j` of task `t`: `At` with the words to `w·t + j` written, the slot's index in RDI, the
chunk's first slot's address in R12, the slot's offset in R13, the chunk's length in bytes in R8,
`bytecode_count`'s length in RAX, the trace in R15, `gpow`'s `Vec` in RDX. -/
structure SlotAt (m : MachineData) (y : CountersEnv) (w n : Nat) (gpow : Array K) (bc : Array Nat)
    (De : DataMem) (c : Claim) (t j : Nat) (st : MachineData) : Prop where
  at_ : At m y w n gpow bc De c t (t * w + j) st
  rdi : reg st .rdi = BitVec.ofNat 64 (t * w + j)
  r12 : reg st .r12 = y.base + BitVec.ofNat 64 (8 * (t * w))
  r13 : reg st .r13 = BitVec.ofNat 64 (8 * j)
  r8 : reg st .r8 = BitVec.ofNat 64 (8 * min w (n - t * w))
  rax : reg st .rax = BitVec.ofNat 64 bc.size
  r15 : reg st .r15 = y.tr
  rdx : reg st .rdx = y.gp

/-- The trampoline's return on claim `c` from `m`: memory the claim's effect outside the scratch
stack, the callee-saved registers kept. -/
def RetPost [Host] (m : MachineData) (y : CountersEnv) (w n : Nat) (gpow : Array K) (bc : Array Nat)
    (S : Nat) (c : Claim) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
    SameOutside (wordsEff [y.base] w n (cval gpow bc) c m.dmem) st.data.dmem (scratch m S) ∧
    Saved m st.data ∧ st.data.df = m.df

end

public section

/-! ## Arithmetic -/

theorem ofNat_of_toNat {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem inRange_add {a : BitVec 64} {o i N : Nat} (h : o + i < N) (hN : N ≤ 2 ^ 64) :
    InRange a N (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ProverAsm.Runtime.inRange_add_ofNat a h hN

theorem stackBelow_40 (m : MachineData) : stackBelow m 40 = stackBelow m 48 + 8#64 := by
  simp only [stackBelow]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-! ## The environment -/

/-- **The environment is well formed**: the frame mapped and not wrapping, each further region
mapped, not wrapping and apart from the frame, and the writable regions among them (`wr`) apart
from every other. -/
theorem cenv_wf [Kraken.Labels] {m st : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat}
    {vars : Nat → BitVec 64} {ret : BitVec 64}
    (hf : Mapped st.dmem (stackBelow m 48) 56) (hnf : NoWrap (stackBelow m 48) 56)
    (hrs : ∀ e ∈ rs, Mapped st.dmem e.1 e.2 ∧ NoWrap e.1 e.2 ∧ Apart (stackBelow m 48) 56 e.1 e.2)
    (hro : ∀ r r', 1 ≤ r → r ∉ ro → r ≠ r' → 1 ≤ r' → ∀ e e', rs[r - 1]? = some e →
      rs[r' - 1]? = some e' → Apart e.1 e.2 e'.1 e'.2) :
    (cenv m st rs ro vars ret).WFRo := by
  have hget : ∀ r b n, (cenv m st rs ro vars ret).regions[r]? = some (b, n) →
      (r = 0 ∧ b = stackBelow m 48 ∧ n = 56) ∨ (1 ≤ r ∧ rs[r - 1]? = some (b, n)) := by
    intro r b n h
    simp only [Env.ofMachine] at h
    rcases r with _ | r
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
    · simp only [List.getElem?_cons_succ] at h
      exact .inr ⟨by omega, h⟩
  refine ⟨fun r b n h ↦ ?_, fun r b n h ↦ ?_, fun r r' b b' n n' hw hne h h' ↦ ?_⟩
  · rcases hget r b n h with ⟨-, rfl, rfl⟩ | ⟨-, he⟩
    · exact hnf
    · exact (hrs _ (List.mem_of_getElem? he)).2.1
  · rcases hget r b n h with ⟨-, rfl, rfl⟩ | ⟨-, he⟩
    · exact hf
    · exact (hrs _ (List.mem_of_getElem? he)).1
  · have hsym : ∀ {a x c y}, Apart a x c y → Apart c y a x := fun h ↦ by
      unfold Apart at h ⊢; omega
    rcases hget r b n h with ⟨rfl, rfl, rfl⟩ | ⟨h1, he⟩ <;>
      rcases hget r' b' n' h' with ⟨rfl, rfl, rfl⟩ | ⟨h1', he'⟩
    · exact absurd rfl hne
    · exact (hrs _ (List.mem_of_getElem? he')).2.2
    · exact hsym (hrs _ (List.mem_of_getElem? he)).2.2
    · exact hro r r' h1 hw hne h1' _ _ he he'

/-- **The environment within `Rd` and `Wr`**: the frame, the further regions read-only and within `Rd`, or within
both.
-/
theorem cenv_in [Kraken.Labels] {Rd Wr : BitVec 64 → Prop} {y : CountersEnv} {w n : Nat} {gpow : Array K}
    {bc : Array Nat}
    {c : Claim} {m st : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {vars : Nat → BitVec 64}
    {ret : BitVec 64}
    (hI : Within Rd Wr m y w n gpow bc c) (hrs : RegsIn Rd Wr ro 1 rs) : EnvIn Rd Wr (cenv m st rs ro vars ret) :=
  .of ⟨fun i hi ↦ ⟨(hI.frame i hi).1, fun _ ↦ (hI.frame i hi).2⟩, hrs⟩

/-- RSP 40 below `m`'s, the frame's offset `8`. -/
theorem cenv_rsp [Kraken.Labels] {m st : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat}
    {vars : Nat → BitVec 64} {ret : BitVec 64} (h : rspOf st = stackBelow m 40) :
    reg st .rsp = (Sym.ptr 0 8).eval (cenv m st rs ro vars ret) := by
  show rspOf st = stackBelow m 48 + BitVec.ofInt 64 8
  rw [h, stackBelow_40]
  rfl

/-- The base of region `r + 1`. -/
theorem cenv_base [Kraken.Labels] {m st : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : rs[r]? = some (b, n)) : (cenv m st rs ro vars ret).base (r + 1) = b := by
  simp [Env.base, Env.ofMachine, hr]

/-- A region's base plus `o`, as a pointer. -/
theorem cenv_ptr [Kraken.Labels] {m st : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : rs[r]? = some (b, n)) {x : BitVec 64} {o : Int} (h : x = b + BitVec.ofInt 64 o) :
    x = (Sym.ptr (r + 1) o).eval (cenv m st rs ro vars ret) := by
  show x = Env.base _ (r + 1) + BitVec.ofInt 64 o
  rw [h, cenv_base hr]

/-- The leaf's RSP: the frame's offset `8`. -/
theorem leaf_rsp [Kraken.Labels] {m st st' : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (cenv m st rs ro vars ret) S st')
    (h : S.reg .rsp = some (.ptr 0 8)) : rspOf st' = stackBelow m 40 := by
  rw [rspOf, hm.regs .rsp _ h, stackBelow_40]
  rfl

/-- The frame stays mapped. -/
theorem leaf_frame [Kraken.Labels] {m st st' : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (cenv m st rs ro vars ret) S st')
    (hwf : (cenv m st rs ro vars ret).WFRo) (hf : Mapped st.dmem (stackBelow m 48) 56) :
    Mapped st'.dmem (stackBelow m 48) 56 :=
  fun i hi ↦ hm.kept_ro hwf _ (hf i hi)

/-- A register a state keeps as its atom is the environment's. -/
theorem reg_keep [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}
    (hm : Match env S m) {rs : List Reg64} (h : keepsAll S rs = true) {r : Reg64} (hr : r ∈ rs) :
    reg m r = env.regs r := by
  have := List.all_eq_true.mp h r hr
  simp only [beq_iff_eq] at this
  exact hm.regs r _ this

/-! ## Words -/

/-- A `usize`'s bytes are mapped. -/
theorem UsizeAt.mapped {d : DataMem} {a : BitVec 64} {v : Nat} (h : UsizeAt d a v) : Mapped d a 8 :=
  fun i hi ↦ by rw [ProverAsm.Bus.X64.bytes_of_usizeAt h i hi]; rfl

/-- A `usize` is its word. -/
theorem UsizeAt.wordAt {d : DataMem} {a : BitVec 64} {v : Nat} (h : UsizeAt d a v) : WordAt d a 8 v :=
  ProverAsm.Runtime.wordAt_of_digits (h.1.trans_eq (by decide)) fun i hi ↦ by
    rw [ProverAsm.Bus.X64.bytes_of_usizeAt h i hi]
    simp only [byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1, Nat.pow_mul]

/-- **Word `c` of `F64` words**: `kWord xs[c]`, 8 bytes from `a + 8c`. -/
theorem KsAt.wordAt {d : DataMem} {a : BitVec 64} {xs : List K} (h : KsAt d a xs) {c : Nat}
    (hc : c < xs.length) : WordAt d (a + BitVec.ofNat 64 (8 * c)) 8 (kWord xs[c]).toNat := by
  have hbytes : ∀ (l : List K) (c i : Nat) (hc : c < l.length), i < 8 →
      (l.flatMap K.toBytes)[8 * c + i]? = (K.toBytes l[c])[i]? := by
    intro l
    induction l with
    | nil => intro c i hc; exact absurd hc (Nat.not_lt_zero _)
    | cons x l ih =>
      intro c i hc hi
      have hlen : (K.toBytes x).length = 8 := by simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
      rw [List.flatMap_cons]
      rcases c with _ | c
      · rw [List.getElem?_append_left (by omega)]
        simp
      · rw [List.getElem?_append_right (by omega), hlen, show 8 * (c + 1) + i - 8 = 8 * c + i by omega,
          ih c i (by simp at hc; omega) hi]
        simp
  refine ProverAsm.Runtime.wordAt_of_digits (BitVec.isLt _) fun i hi ↦ ?_
  have hlen := ProverAsm.Contract.Commit.length_flatMap_toBytes xs
  have hb := h.2 (8 * c + i) (by omega)
  have hk : (K.toBytes xs[c])[i]? = some (UInt8.ofNat ((kWord xs[c]).toNat / 256 ^ i)) := by
    simp only [K.toBytes, kWord]
    rw [show xs[c].lane = UInt64.ofBitVec xs[c].lane.toBitVec from rfl,
      NativeRustcX64.Hasher.wordBytes_ofBitVec]
    simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, byteOf, Nat.pow_mul]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hb, ← List.getElem?_eq_getElem, hbytes xs c i hc hi, hk]


/-! ## Placement, words and arithmetic -/

/-- A directive of the placed code is an infix of the program at its index. -/
theorem infix_at [Host] {code : List Directive} {k : Nat} (hp : Placed code k) {j : Nat} {d : Directive}
    (hj : code[j]? = some d) : [d].IsInfixAt Host.prog (k + j) := by
  rw [List.isInfixAt_iff_getElem?]
  intro i hi
  have hi0 : i = 0 := by simp only [List.length_singleton] at hi; omega
  subst hi0
  obtain ⟨hjl, hd⟩ := List.getElem?_eq_some_iff.mp hj
  have := (List.isInfixAt_iff_getElem?.mp hp.1) j hjl
  rw [hd] at this
  exact this

theorem off_off (a : BitVec 64) (x z : Nat) : off (off a x) z = off a (x + z) := by
  rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Two mapped ranges end to end. -/
theorem mapped_cat {d : DataMem} {a : BitVec 64} {x z : Nat} (h0 : Mapped d a x)
    (h1 : Mapped d (a + BitVec.ofNat 64 x) z) : Mapped d a (x + z) := fun i hi ↦ by
  by_cases hx : i < x
  · exact h0 i hx
  · have := h1 (i - x) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show x + (i - x) = i by omega] at this

/-- A load of a word that holds an address is the address. -/
theorem load_ptr [Kraken.Labels] {env : Env} {r o : Nat} {x : BitVec 64}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) 8 x.toNat) : (Sym.load r o 8).eval env = x := by
  rw [load_eval h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The first task past the claim's chunks: `t·w < n` below the task count. -/
theorem mul_lt_of_lt_tasks {t n w : Nat} (hw : 0 < w) (ht : t < (n + w - 1) / w) : t * w < n := by
  by_contra hc
  have h1 : (n + w - 1) / w < t + 1 := by
    rw [Nat.div_lt_iff_lt_mul hw, Nat.add_mul, Nat.one_mul]
    omega
  omega

/-- The task count is at most the length. -/
theorem tasks_le {n w : Nat} (hw : 0 < w) : (n + w - 1) / w ≤ n := by
  rcases n with _ | n
  · rw [Nat.div_eq_of_lt (by omega)]
  · apply Nat.div_le_of_le_mul
    have := Nat.mul_le_mul_right n hw
    rw [Nat.mul_succ]
    omega

theorem shl3_apply (a : Nat) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (8 * a) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
  omega

theorem mul_apply' (a b : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  exact (BitVec.ofNat_mul ..).symm

/-- `w·(-t) + n` is `n - w·t`. -/
theorem rest_apply {w t n : Nat} (h : w * t ≤ n) :
    BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 w) (-BitVec.ofNat 64 t))
      (BitVec.ofNat 64 n) = BitVec.ofNat 64 (n - w * t) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.mul_neg, ← BitVec.ofNat_mul, BitVec.add_comm, ← BitVec.sub_eq_add_neg]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have h1 : n % 2 ^ 64 = n % 2 ^ 64 := rfl
  omega


/-! ## What the trampoline reads -/

/-- A byte of a region of a read region `(a, N)`, `o` bytes into it. -/
theorem inRange_of_off {a b : BitVec 64} {o i N : Nat} (hb : b = a + BitVec.ofNat 64 o) (h : o + i < N)
    (hN : N ≤ 2 ^ 64) : InRange a N (b + BitVec.ofNat 64 i) := by
  rw [hb]; exact inRange_add h hN

/-- A sub-range of a range that does not wrap does not wrap. -/
theorem noWrap_of_off {a b : BitVec 64} {o M N : Nat} (ha : NoWrap a N) (hb : b = a + BitVec.ofNat 64 o)
    (h : o + M ≤ N) : NoWrap b M := by
  unfold NoWrap at *
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have := b.isLt; omega
  · rw [hb, toNat_add_ofNat _ _ (by omega)]
    omega

section
variable {m : MachineData} {y : CountersEnv} {w n : Nat} {gpow : Array K} {bc : Array Nat} {S : Nat}
  {De : DataMem}

/-- The invariant's last fact: the column, apart from what the trampoline reads. -/
theorem inv_out {d : DataMem} (h : CountersInv y w n gpow bc d) :
    ColumnsOut d [y.base] n (countersReads y gpow bc) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := h
  exact h

/-- A read region does not wrap. -/
theorem inv_readNoWrap {d : DataMem} (h : CountersInv y w n gpow bc d) {r : BitVec 64 × Nat}
    (hr : r ∈ countersReads y gpow bc) : NoWrap r.1 r.2 :=
  (inv_out h).2.2.2 r hr

/-- A byte the trampoline reads is one of the job's. -/
theorem countersJ_of_reads {p : BitVec 64} (h : InRegions (countersReads y gpow bc) p) :
    CountersJ y n gpow bc p :=
  let ⟨r, hr, hin⟩ := h
  ⟨r, List.mem_cons_of_mem _ hr, hin⟩

/-- **What the trampoline reads is the entry's**: outside the frame and the column. -/
theorem At.read (hC : Ctx m y w n gpow bc S De) {c : Claim} {t hi : Nat} {st : MachineData}
    (h : At m y w n gpow bc De c t hi st) {p : BitVec 64} (hp : InRegions (countersReads y gpow bc) p) :
    st.dmem.get? p = m.dmem.get? p := by
  rw [h.out p (hC.apart p (countersJ_of_reads hp)), ite_eq_right]
  intro hw
  exact (inv_out hC.inv).2.2.1 p ⟨_, List.mem_map_of_mem (List.mem_singleton_self _), hw.inRange h.hin⟩ hp

/-- A read region's word, `o` bytes into the region `(a, N)` of the reads: the entry's. -/
theorem At.word (hC : Ctx m y w n gpow bc S De) {c : Claim} {t hi : Nat} {st : MachineData}
    (h : At m y w n gpow bc De c t hi st) {a : BitVec 64} {N : Nat} (ha : (a, N) ∈ countersReads y gpow bc)
    {o L v : Nat} (hL : o + L ≤ N) (hw : WordAt m.dmem (a + BitVec.ofNat 64 o) L v) :
    WordAt st.dmem (a + BitVec.ofNat 64 o) L v :=
  word_of_agree (R := InRegions (countersReads y gpow bc)) (fun p hp ↦ h.read hC hp) hw fun i hi ↦
    ⟨_, ha, inRange_of_off rfl (by omega) (by
        have := inv_readNoWrap hC.inv ha; unfold NoWrap at this; have := a.isLt; omega)⟩

/-- A read region's first word. -/
theorem At.word0 (hC : Ctx m y w n gpow bc S De) {c : Claim} {t hi : Nat} {st : MachineData}
    (h : At m y w n gpow bc De c t hi st) {a : BitVec 64} {N : Nat} (ha : (a, N) ∈ countersReads y gpow bc)
    {L v : Nat} (hL : L ≤ N) (hw : WordAt m.dmem a L v) : WordAt st.dmem a L v := by
  have := h.word hC ha (o := 0) (L := L) (v := v) (by omega) (by rwa [BitVec.add_zero])
  rwa [BitVec.add_zero] at this

/-- A read region's bytes are apart from the frame. -/
theorem Ctx.apart_frame (hC : Ctx m y w n gpow bc S De) {a : BitVec 64} {N : Nat}
    (ha : (a, N) ∈ countersReads y gpow bc) {b : BitVec 64} {o M : Nat} (hb : b = a + BitVec.ofNat 64 o)
    (hM : 0 < M) (h : o + M ≤ N) : Apart (stackBelow m 48) 56 b M :=
  apart_of_bytes hC.nf (by decide) hM fun i hi hin ↦ hC.apart _ (countersJ_of_reads
    ⟨_, ha, inRange_of_off hb (by omega) (by
        have := inv_readNoWrap hC.inv ha; unfold NoWrap at this; have := a.isLt; omega)⟩) hin

/-- **A sub-range of a read region**, mapped at the entry: mapped at `st`, not wrapping, apart from
the frame. -/
theorem At.region (hC : Ctx m y w n gpow bc S De) {c : Claim} {t hi : Nat} {st : MachineData}
    (h : At m y w n gpow bc De c t hi st) {a : BitVec 64} {N : Nat} (ha : (a, N) ∈ countersReads y gpow bc)
    {b : BitVec 64} {o M : Nat} (hb : b = a + BitVec.ofNat 64 o) (hM : 0 < M) (hoM : o + M ≤ N)
    (hmap : Mapped m.dmem b M) :
    Mapped st.dmem b M ∧ NoWrap b M ∧ Apart (stackBelow m 48) 56 b M := by
  have hN := inv_readNoWrap hC.inv ha
  unfold NoWrap at hN
  refine ⟨fun i hi ↦ ?_, noWrap_of_off hN hb hoM, hC.apart_frame ha hb hM hoM⟩
  rw [h.read hC ⟨_, ha, inRange_of_off hb (by omega) (by have := a.isLt; omega)⟩]
  exact hmap i hi

/-- A sub-range of a read region is within `Rd`. -/
theorem Within.sub {Rd Wr : BitVec 64 → Prop} {c : Claim} (hI : Within Rd Wr m y w n gpow bc c) (hC : Ctx m y w n gpow
    bc S De)
    {a : BitVec 64} {N : Nat} (ha : (a, N) ∈ countersReads y gpow bc) {b : BitVec 64} {o M : Nat}
    (hb : b = a + BitVec.ofNat 64 o)
    (hoM : o + M ≤ N) : ∀ i < M, Rd (b + BitVec.ofNat 64 i) := fun i hi ↦
  hI.reads _ ⟨_, ha, inRange_of_off hb (by omega) (by
      have := inv_readNoWrap hC.inv ha; unfold NoWrap at this; have := a.isLt; omega)⟩

/-- A read region's sub-range does not wrap. -/
theorem Ctx.noWrap (hC : Ctx m y w n gpow bc S De) {a : BitVec 64} {N : Nat}
    (ha : (a, N) ∈ countersReads y gpow bc) {b : BitVec 64} {o M : Nat} (hb : b = a + BitVec.ofNat 64 o)
    (h : o + M ≤ N) : NoWrap b M :=
  noWrap_of_off (inv_readNoWrap hC.inv ha) hb h

end

end

end ProverAsm.Layout.X64.Build.Jobs.Counters
