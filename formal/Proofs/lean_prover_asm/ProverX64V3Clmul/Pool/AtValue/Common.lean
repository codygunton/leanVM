module

public import ProverX64V3Clmul.Pool.AtValue.Exec
public import ProverX64V3Clmul.Pool.AtValue.Prod
public import ProverX64V3Clmul.Pool.Fixups.Common
public import ProverX64V3Clmul.Calib.Run

/-!
# What the proofs of `AtInstance::value`'s trampoline share (x86-64)

- `aenv m st rs ro`: the environment of a machine state `st` in a run from `m`: region 0 the frame
  (`stackBelow m 80`, 88 bytes: the 80 below `m`'s RSP and the return address), then the regions
  `rs`, those of `ro` read-only; `aenv_wf`: it is well formed when the frame is mapped and does not
  wrap, and each further region is mapped, does not wrap and is apart from the frame and, unless
  read-only, from the others.
- The accumulator along the claim (`accTask`, `accStep`) and its steps (`accStep_succ`,
  `accTask_succ`).
- `Base`: the facts of a claim's run that hold from the return of `__tls_get_addr` on; `MemAt`:
  memory at a cut, the slot holding the accumulator.
- Lanes and bytes of the 384-bit accumulator (`byteOf_lane384`, `wordAt_lane384`).
-/

namespace ProverX64V3Clmul.Pool.AtValue

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverAsm.Runtime (WordAt wordOf AvLayout AvOk AvInv AvJ avAcc avFold avProd avBytes byte384
  Claim ClaimOf)

@[expose] public section

/-- The environment of `st` in a run from `m`: the frame, then `rs`, `ro` read-only. -/
abbrev aenv (m st : MachineData) (rs : List (BitVec 64 × Nat)) (ro : List Nat)
    (vars : Nat → BitVec 64 := fun _ ↦ 0) (ret : BitVec 64 := 0) : Env :=
  { Env.ofMachine st ((stackBelow m 80, 88) :: rs) vars ret with roRegions := ro }

/-- The frame's region: 88 bytes from 80 below `m`'s RSP. -/
def InFrame (m : MachineData) (p : BitVec 64) : Prop := InRange (stackBelow m 80) 88 p

/-- The claim's slot. -/
abbrev slotOf (y : AvLayout) (c : Claim) : BitVec 64 := y.slot c.worker

/-- The accumulator after the tasks `start` to `i - 1` of the claim, from memory `d`. -/
def accTask (y : AvLayout) (c : Claim) (d : DataMem) (i : Nat) : BitVec 384 :=
  avAcc d (slotOf y c) ^^^ avFold (avProd y d) y.chunk c.start i

/-- The accumulator after task `i`'s steps up to `t - 1`. -/
def accStep (y : AvLayout) (c : Claim) (d : DataMem) (i t : Nat) : BitVec 384 :=
  (List.range' (i * y.chunk) (t - i * y.chunk)).foldl (fun acc s ↦ acc ^^^ avProd y d s)
    (accTask y c d i)

/-- What the trampoline reads and its slot: the products' tables, the layout's words, the slot's
56 bytes. -/
def AvR [Kraken.Labels] (y : AvLayout) (c : Claim) (p : BitVec 64) : Prop :=
  y.Reads p ∨ (∃ w ∈ y.words, InRange w.1 8 p) ∨ InRange (slotOf y c) 56 p

/-- The facts of a claim's run from `m` that hold once `__tls_get_addr` returned with memory `dT`:
the job's invariant, the claim, the frame mapped and not wrapping, apart from what the trampoline
reads and its slot (`AvR`), which `dT` holds as `m` does; `stop` in the frame. -/
structure Base [Kraken.Labels] (y : AvLayout) (c : Claim) (m : MachineData) (dT : DataMem) :
    Prop where
  inv : AvInv y m.dmem
  claim : ClaimOf y.T y.tasks c
  nw : NoWrap (stackBelow m 80) 88
  fmap : Mapped dT (stackBelow m 80) 88
  notFr : ∀ p, AvR y c p → ¬ InFrame m p
  agree : ∀ p, AvR y c p → dT.get? p = m.dmem.get? p
  stopW : WordAt dT (stackBelow m 80 + 16#64) 8 c.stop

/-- Memory `d` at a cut, the accumulator `acc`: as `dT` outside the frame and the slot; the frame
as `dT` at `stop` and from the pushes on, the slot's address plus `8` and `24 · chunk` in its words
at code offsets `0` and `16`; the slot's tag as the claim leaves it, its accumulator `acc`. -/
structure MemAt (y : AvLayout) (c : Claim) (m : MachineData) (dT d : DataMem) (acc : BitVec 384) :
    Prop where
  out : ∀ p, ¬ InFrame m p → ¬ InRange (slotOf y c) 56 p → d.get? p = dT.get? p
  fr : ∀ i < 88, (16 ≤ i ∧ i < 24) ∨ 32 ≤ i →
    d.get? (stackBelow m 80 + BitVec.ofNat 64 i) = dT.get? (stackBelow m 80 + BitVec.ofNat 64 i)
  w8 : WordAt d (stackBelow m 80 + 8#64) 8 (slotOf y c + 8#64).toNat
  w24 : WordAt d (stackBelow m 80 + 24#64) 8 (24 * y.chunk)
  tag : ∀ i < 8, d.get? (slotOf y c + BitVec.ofNat 64 i) =
    some (avBytes m.dmem (slotOf y c) 0 i)
  acc : ∀ i < 48, d.get? (slotOf y c + 8#64 + BitVec.ofNat 64 i) = some (byte384 acc i)
  kept : Kept dT d

end

public section

/-! ## The environment -/

/-- **The environment is well formed.** -/
theorem aenv_wf [Kraken.Labels] {m st : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat}
    {vars : Nat → BitVec 64} {ret : BitVec 64}
    (hf : Mapped st.dmem (stackBelow m 80) 88) (hnf : NoWrap (stackBelow m 80) 88)
    (hrs : ∀ e ∈ rs, Mapped st.dmem e.1 e.2 ∧ NoWrap e.1 e.2 ∧ Apart (stackBelow m 80) 88 e.1 e.2)
    (hdis : ∀ r r', r < rs.length → r' < rs.length → r ≠ r' → r + 1 ∉ ro →
      ∀ e e', rs[r]? = some e → rs[r']? = some e' → Apart e.1 e.2 e'.1 e'.2) :
    (aenv m st rs ro vars ret).WFRo := by
  have hget : ∀ r b n, (aenv m st rs ro vars ret).regions[r]? = some (b, n) →
      (r = 0 ∧ b = stackBelow m 80 ∧ n = 88) ∨
        (1 ≤ r ∧ r ≤ rs.length ∧ rs[r - 1]? = some (b, n)) := by
    intro r b n h
    simp only [Env.ofMachine] at h
    rcases r with _ | r
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
    · simp only [List.getElem?_cons_succ] at h
      exact .inr ⟨by omega, by have := (List.getElem?_eq_some_iff.mp h).1; omega, h⟩
  have hsym : ∀ {a x c y}, Apart a x c y → Apart c y a x := fun h ↦ by
    unfold Apart at h ⊢; omega
  refine ⟨fun r b n h ↦ ?_, fun r b n h ↦ ?_, fun r r' b b' n n' hw hne h h' ↦ ?_⟩
  · rcases hget r b n h with ⟨-, rfl, rfl⟩ | ⟨-, -, he⟩
    · exact hnf
    · exact (hrs _ (List.mem_of_getElem? he)).2.1
  · rcases hget r b n h with ⟨-, rfl, rfl⟩ | ⟨-, -, he⟩
    · exact hf
    · exact (hrs _ (List.mem_of_getElem? he)).1
  · rcases hget r b n h with ⟨rfl, rfl, rfl⟩ | ⟨h1, h2, he⟩ <;>
      rcases hget r' b' n' h' with ⟨rfl, rfl, rfl⟩ | ⟨h1', h2', he'⟩
    · exact absurd rfl hne
    · exact (hrs _ (List.mem_of_getElem? he')).2.2
    · exact hsym (hrs _ (List.mem_of_getElem? he)).2.2
    · exact hdis (r - 1) (r' - 1) (by omega) (by omega) (by omega)
        (by rw [show r - 1 + 1 = r by omega]; exact hw) _ _ he he'

theorem aenv_base [Kraken.Labels] {m st : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : rs[r]? = some (b, n)) : (aenv m st rs ro vars ret).base (r + 1) = b := by
  simp [Env.base, Env.ofMachine, hr]

theorem aenv_base0 [Kraken.Labels] {m st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (aenv m st rs ro vars ret).base 0 = stackBelow m 80 := rfl

theorem stackBelow_72 (m : MachineData) : stackBelow m 72 = stackBelow m 80 + 8#64 := by
  simp only [stackBelow]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- RSP at the frame's offset `8`. -/
theorem aenv_rsp [Kraken.Labels] {m st : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat}
    {vars : Nat → BitVec 64} {ret : BitVec 64} (h : rspOf st = stackBelow m 72) :
    reg st .rsp = (Sym.ptr 0 8).eval (aenv m st rs ro vars ret) := by
  show rspOf st = stackBelow m 80 + BitVec.ofInt 64 8
  rw [h, stackBelow_72]
  rfl

/-- A register at a region's base plus `o`. -/
theorem aenv_ptr [Kraken.Labels] {m st : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : rs[r]? = some (b, n)) {x : BitVec 64} {o : Int} (h : x = b + BitVec.ofInt 64 o) :
    x = (Sym.ptr (r + 1) o).eval (aenv m st rs ro vars ret) := by
  show x = Env.base _ (r + 1) + BitVec.ofInt 64 o
  rw [h, aenv_base hr]

/-- The leaf's RSP: the frame's offset `8`. -/
theorem leaf_rsp [Kraken.Labels] {m st st' : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (aenv m st rs ro vars ret) S st') (h : S.reg .rsp = some (.ptr 0 8)) :
    rspOf st' = stackBelow m 72 := by
  rw [rspOf, hm.regs .rsp _ h, stackBelow_72]
  rfl

/-- A register kept as its atom. -/
theorem leaf_keep [Kraken.Labels] {env : Env} {S : SState} {st' : MachineData} {rs : List Reg64}
    (hm : Match env S st') (h : keepsAll S rs = true) {r : Reg64} (hr : r ∈ rs) :
    reg st' r = env.regs r := by
  have := List.all_eq_true.mp h r hr
  simp only [beq_iff_eq] at this
  exact hm.regs r _ this

/-- A symbolic load is the word there. -/
theorem load_at [Kraken.Labels] {env : Env} {r off n v : Nat} {a : BitVec 64}
    (hb : env.base r = a) (h : WordAt env.mem0 (a + BitVec.ofNat 64 off) n v) :
    (Sym.load r off n).eval env = BitVec.ofNat 64 v :=
  Fixups.load_eval (by rw [hb]; exact h)

theorem ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp [CmpOp.apply, BitVec.ult, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-! ## The frame -/

theorem frame_toNat {m : MachineData} (h : 80 ≤ (rspOf m).toNat) :
    (stackBelow m 80).toNat = (rspOf m).toNat - 80 :=
  ProverX64V3Clmul.Calib.stackBelow_toNat h

/-- A frame byte at offset `i` is in the frame. -/
theorem inFrame_add {m : MachineData} {i : Nat} (hi : i < 88) :
    InFrame m (stackBelow m 80 + BitVec.ofNat 64 i) :=
  ProverAsm.Runtime.inRange_add_ofNat _ hi (by decide)

/-! ## The accumulator -/

theorem foldl_xor_left (v : Nat → BitVec 384) (x : BitVec 384) :
    ∀ (l : List Nat) (y : BitVec 384),
      x ^^^ l.foldl (fun acc s ↦ acc ^^^ v s) y = l.foldl (fun acc s ↦ acc ^^^ v s) (x ^^^ y)
  | [], _ => rfl
  | s :: l, y => by
    rw [List.foldl_cons, List.foldl_cons, foldl_xor_left v x l, BitVec.xor_assoc]

theorem accTask_start (y : AvLayout) (c : Claim) (d : DataMem) :
    accTask y c d c.start = avAcc d (slotOf y c) := by
  simp [accTask, avFold]

theorem accStep_start (y : AvLayout) (c : Claim) (d : DataMem) (i : Nat) :
    accStep y c d i (i * y.chunk) = accTask y c d i := by
  simp [accStep]

theorem accStep_succ (y : AvLayout) (c : Claim) (d : DataMem) {i t : Nat}
    (h : i * y.chunk ≤ t) :
    accStep y c d i (t + 1) = accStep y c d i t ^^^ avProd y d t := by
  unfold accStep
  rw [show t + 1 - i * y.chunk = (t - i * y.chunk) + 1 by omega, List.range'_concat,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  congr 2
  omega

theorem accTask_succ (y : AvLayout) (c : Claim) (d : DataMem) {i : Nat} (h : c.start ≤ i) :
    accTask y c d (i + 1) = accStep y c d i ((i + 1) * y.chunk) := by
  unfold accStep accTask avFold
  rw [show i + 1 - c.start = (i - c.start) + 1 by omega, List.range'_concat, List.foldl_append,
    List.foldl_cons, List.foldl_nil, show c.start + 1 * (i - c.start) = i by omega,
    show (i + 1) * y.chunk - i * y.chunk = y.chunk by rw [Nat.succ_mul]; omega]
  exact foldl_xor_left _ _ _ _

/-! ## Lanes and bytes -/

theorem byteOf_lane384 (acc : BitVec 384) (j t : Nat) (ht : t < 8) :
    Sym.byteOf (lane64 acc j) t = byte384 acc (8 * j + t) := by
  unfold Sym.byteOf byte384 lane64
  have h1 : (2 : Nat) ^ 64 = 2 ^ (8 * t) * 2 ^ (64 - 8 * t) := by
    rw [← Nat.pow_add]; congr 1; omega
  have h2 : (256 : Nat) ^ (8 * j + t) = 2 ^ (64 * j) * 2 ^ (8 * t) := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
  have h3 : (256 : Nat) ∣ 2 ^ (64 - 8 * t) :=
    ⟨2 ^ (64 - 8 * t - 8), by rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add]; congr 1; omega⟩
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    h1, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ h3, h2, Nat.div_div_eq_div_mul]

/-- **The accumulator's lane `j` is the word at its offset.** -/
theorem wordAt_lane384 {d : DataMem} {b : BitVec 64} {acc : BitVec 384}
    (h : ∀ i < 48, d.get? (b + BitVec.ofNat 64 i) = some (byte384 acc i)) {j : Nat} (hj : j < 6) :
    WordAt d (b + BitVec.ofNat 64 (8 * j)) 8 (lane64 acc j).toNat := by
  refine ProverAsm.Runtime.wordAt_of_digits (BitVec.isLt _) fun t ht ↦ ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h _ (by omega), ← byteOf_lane384 acc j t ht,
    Sym.byteOf, show (2 : Nat) ^ (8 * t) = 256 ^ t by rw [Nat.pow_mul]]

end

end ProverX64V3Clmul.Pool.AtValue
