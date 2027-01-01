module

public import ProverAsm.Runtime.X64.Drain.Steps
public import Elf.X64.Sym.WalkAcc
public import ProverAsm.Runtime.X64.Hrk.Kit
public import ProverX64V3Clmul.Runtime.Threads.Start.Places
public import ProverX64V3Clmul.Runtime.Threads.Start.WalkPc
public import ProverAsm.Runtime.X64.GotSlots

/-!
# A walk on one frame (threads, a thread's start)

The start's functions are walked between their cuts with one region, their frame: the `n` bytes at `b`. Such a walk
is a run whose every step reads and writes only the frame, from a directive of one of the start's functions (`FAcc b
n`, the place `CodePc`), so each of its steps is a step of the thread model whatever the other threads write
elsewhere (`Start/Lift.lean`'s `frame_stepAt`), at a place of the start. `fwalk` runs a walk of any of the start's
functions from a state the thread matches (`fwalkAcc`, without the places, any function: the loop head's); at each
leaf the frame is still mapped (`leaf_mapped`) and a register the leaf gives as a place of the frame is that address
(`leaf_ptr`).
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness (inRange_ofNat)

@[expose] public section

/-- A step that reads and writes only the frame, the `n` bytes at `b`. -/
abbrev FAccR [Host] (b : BitVec 64) (n : Nat) : MachineState → (MachineState → Prop) → Prop :=
  step1Acc (InRange b n) (InRange b n) Host.exe

/-- A step that reads and writes only the frame, the `n` bytes at `b`, from a directive of one of the start's
functions (`CodePc`). -/
abbrev FAcc [Host] (b : BitVec 64) (n : Nat) (s : MachineState) (P : MachineState → Prop) : Prop :=
  step1Acc (InRange b n) (InRange b n) Host.exe s P ∧ CodePc s.pc

/-- A frame walk's environment: the frame alone. -/
abbrev envF (b : BitVec 64) (n : Nat) (u : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine u [(b, n)] (fun _ ↦ 0) ret

/-- The callee-saved registers RBX and R12 to R15 of `st` are those of `u`. -/
def Saved (u st : MachineData) : Prop :=
  reg st .rbx = reg u .rbx ∧ reg st .r12 = reg u .r12 ∧ reg st .r13 = reg u .r13 ∧ reg st .r14 = reg u .r14 ∧
    reg st .r15 = reg u .r15

end

public section

section
variable [Host] {b : BitVec 64} {n : Nat}

omit [Host] in
theorem envF_wf {u : MachineData} (hf : Mapped u.dmem b n) (hnw : b.toNat + n ≤ 2 ^ 64) (ret : BitVec 64) :
    (envF b n u ret).WF :=
  Env.wf_of ⟨⟨hf, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)

omit [Host] in
theorem envF_in {u : MachineData} {ret : BitVec 64} (hn : n ≤ 2 ^ 64) :
    ∀ (r : Nat) (b' : BitVec 64) (n' : Nat), (envF b n u ret).regions[r]? = some (b', n') → ∀ i < n',
      InRange b n (b' + BitVec.ofNat 64 i) := by
  intro r b' n' hb i hi
  match r, hb with
  | 0, hb => cases hb; exact inRange_ofNat hi hn
  | _ + 1, hb => simp at hb

/-- **A walk on one frame**, of the function `code` placed at `k`, from its place `i` and a start state `S0` that the
thread matches (no places: `FAccR`). -/
theorem fwalkAcc {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {k i : Nat} {S0 : SState}
    {lv : List Leaf} (hp : Placed code k) (hw : run code jt cuts i S0 = some lv) (hnw : b.toNat + n ≤ 2 ^ 64)
    {u : MachineState} (hpc : u.pc = Host.addrOf (k + i)) (hf : Mapped u.data.dmem b n) {ret : BitVec 64}
    (hm : Match (envF b n u.data ret) S0 u.data) (hret : AllOf (fun lf ↦ lf.stop.RetOk (envF b n u.data ret) k) lv)
    {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st, lf.Holds (envF b n u.data ret) k st → Eventually (FAccR b n) Q st) lv) :
    Eventually (FAccR b n) Q u :=
  have hn : n ≤ 2 ^ 64 := by omega
  walk_thenAcc hp hw (envF_wf hf hnw ret).toWFRo hret (envF_in hn) (fun r b n h _ ↦ envF_in hn r b n h) hpc hm cont

/-- **A walk whose steps stand at places `Ok`**, in any environment whose regions are read within `Rd` and written
within `Wr`, of `code` placed at `k`, from its place `i` (of `C`, which holds every directive that is not a cut)
and a start state `S0` that the thread matches: each step from a directive `j` of `code` of `C` (by `walk_okPc`),
which `hok` makes a place of `Ok`. -/
theorem walkOk {Ok : Int64 → Prop} {C : Nat → Prop} {env : Env} {Rd Wr : BitVec 64 → Prop} {code : List Directive}
    {jt : List (Nat × Nat)} {cuts : List Nat} {k i : Nat} {S0 : SState} {lv : List Leaf} (hp : Placed code k)
    (hw : run code jt cuts i S0 = some lv) (hwf : env.WFRo)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      r ∉ env.roRegions → ∀ i < n, Wr (b + BitVec.ofNat 64 i))
    {u : MachineState} (hpc : u.pc = Host.addrOf (k + i)) (hm : Match env S0 u.data)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk env k) lv) {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st, lf.Holds env k st →
      Eventually (fun s P ↦ step1Acc Rd Wr Host.exe s P ∧ Ok s.pc) Q st) lv)
    (hC : ∀ j, j ∉ cuts → C j) (hok : ∀ j, C j → j < code.length → Ok (Host.addrOf (k + j))) (hi : C i) :
    Eventually (fun s P ↦ step1Acc Rd Wr Host.exe s P ∧ Ok s.pc) Q u := by
  obtain ⟨d, pc⟩ := u
  simp only at hpc
  subst hpc
  have h := walk_okPc (jt := jt) hp hC hwf _ [] i _ S0 lv hw (dropN_eq i code).symm hi
    (fun _ h => mem_of_allOf hret h) trivial d hm
  refine eventually_trans _ _ _ _ (Eventually.of_imp (fun _ _ ⟨h1, _, h2, _, j, h4, h5, h6⟩ =>
      ⟨Kraken.Effects.AllAcc.mono (Env.rd_sub hRd) (Env.wr_sub hWr) h1,
        (congrArg Ok (h2.trans (congrArg Host.addrOf h4))).mpr (hok j h5 h6)⟩) h)
    fun st ⟨lf, hlf, h⟩ => mem_of_allOf cont hlf st h

/-- **A walk on one frame whose steps stand at places `Ok`** (`walkOk` with the frame alone). -/
theorem fwalkOk {Ok : Int64 → Prop} {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {k i : Nat}
    {S0 : SState} {lv : List Leaf} (hp : Placed code k) (hw : run code jt cuts i S0 = some lv)
    (hnw : b.toNat + n ≤ 2 ^ 64) {u : MachineState} (hpc : u.pc = Host.addrOf (k + i)) (hf : Mapped u.data.dmem b n)
    {ret : BitVec 64} (hm : Match (envF b n u.data ret) S0 u.data)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (envF b n u.data ret) k) lv) {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st, lf.Holds (envF b n u.data ret) k st →
      Eventually (fun s P ↦ FAccR b n s P ∧ Ok s.pc) Q st) lv)
    (hok : ∀ j, j ∉ cuts → j < code.length → Ok (Host.addrOf (k + j))) (hi : i ∉ cuts) :
    Eventually (fun s P ↦ FAccR b n s P ∧ Ok s.pc) Q u :=
  have hn : n ≤ 2 ^ 64 := by omega
  walkOk (C := (· ∉ cuts)) hp hw (envF_wf hf hnw ret).toWFRo (envF_in hn) (fun r b n h _ ↦ envF_in hn r b n h) hpc
    hm hret cont (fun _ h ↦ h) hok hi

/-- **A place of one of the start's functions**, from `walkOk`'s directive. -/
theorem codePc_of {code : List Directive} {k : Nat} (hp : Placed code k) (hc : code ∈ startCodes)
    {j : Nat} (hj : j < code.length) : CodePc (Host.addrOf (k + j)) :=
  ⟨code, hc, k, j, hp, hj, rfl⟩

/-- **A walk on one frame of one of the start's functions**, `code` placed at `k`, from its place `i` (not a cut)
and a start state `S0` that the thread matches: each step from a directive of `code` (`CodePc`, by `fwalkOk`). -/
theorem fwalk {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {k i : Nat} {S0 : SState}
    {lv : List Leaf} (hp : Placed code k) (hw : run code jt cuts i S0 = some lv) (hnw : b.toNat + n ≤ 2 ^ 64)
    {u : MachineState} (hpc : u.pc = Host.addrOf (k + i)) (hf : Mapped u.data.dmem b n) {ret : BitVec 64}
    (hm : Match (envF b n u.data ret) S0 u.data) (hret : AllOf (fun lf ↦ lf.stop.RetOk (envF b n u.data ret) k) lv)
    {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st, lf.Holds (envF b n u.data ret) k st → Eventually (FAcc b n) Q st) lv)
    (hc : code ∈ startCodes := by simp [startCodes]) (hi : i ∉ cuts := by decide) :
    Eventually (FAcc b n) Q u :=
  fwalkOk hp hw hnw hpc hf hm hret cont (fun j _ hj ↦ ⟨code, hc, k, j, hp, hj, rfl⟩) hi

/-- At a leaf the frame is still mapped. -/
theorem leaf_mapped (hnw : b.toNat + n ≤ 2 ^ 64) {u : MachineData} (hf : Mapped u.dmem b n) {ret : BitVec 64}
    {S : SState} {st : MachineData} (hs : Match (envF b n u ret) S st) : Mapped st.dmem b n :=
  fun i hi ↦ hs.kept_ro (envF_wf hf hnw ret).toWFRo _ (hf i hi)

/-- A register that a state gives as the frame's place `o` holds `b + o`. -/
theorem leaf_ptr {u : MachineData} {ret : BitVec 64} {S : SState} {st : MachineData}
    (hs : Match (envF b n u ret) S st) {r : Reg64} {o : Nat} (h : S.reg r = some (.ptr 0 (o : Int))) :
    reg st r = b + BitVec.ofNat 64 o :=
  (hs.regs r _ h).trans (by show b + BitVec.ofInt 64 (o : Int) = _; rw [BitVec.ofInt_natCast])

/-- A leaf that keeps the callee-saved registers. -/
theorem leaf_saved {u : MachineData} {ret : BitVec 64} {S : SState} {st : MachineData}
    (hs : Match (envF b n u ret) S st) (h1 : S.reg .rbx = some (.reg .rbx)) (h2 : S.reg .r12 = some (.reg .r12))
    (h3 : S.reg .r13 = some (.reg .r13)) (h4 : S.reg .r14 = some (.reg .r14)) (h5 : S.reg .r15 = some (.reg .r15)) :
    Saved u st :=
  ⟨hs.regs .rbx _ h1, hs.regs .r12 _ h2, hs.regs .r13 _ h3, hs.regs .r14 _ h4, hs.regs .r15 _ h5⟩

/-- A 16-byte alignment fact at the frame's place `o` holds where `b + o` is a multiple of 16. -/
theorem align_ok {u : MachineData} {ret : BitVec 64} {o : Nat} (h16 : (b.toNat + o) % 16 = 0) :
    ((alignFactAt 0 o 16).1.eval (envF b n u ret)).toNat < (alignFactAt 0 o 16).2 := by
  show (BinOp.apply .and .W64 (b + BitVec.ofInt 64 (o : Int)) (BitVec.ofNat 64 15)).toNat < 1
  rw [BitVec.ofInt_natCast]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [show (15 % 2 ^ 64 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-! The branch conditions of the leaves, on the walk's start. -/

theorem not_eval {E : Env} (b : SBool) : (SBool.not b).eval E = !b.eval E := rfl

theorem zero64_eval {u : MachineData} {ret : BitVec 64} (r : Reg64) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.reg r) (.reg r)) (.lit 0)).eval (envF b n u ret) =
      decide (reg u r = 0) := by
  simp [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, envF, Env.ofMachine, NativeRustcX64.reg, low, ext,
    Bool.beq_eq_decide_eq]

theorem zero32_eval {u : MachineData} {ret : BitVec 64} (r : Reg64) :
    (SBool.cmp .eq .W32 (.bin .and .W32 (.reg r) (.reg r)) (.lit 0)).eval (envF b n u ret) =
      decide ((reg u r).setWidth 32 = 0) := by
  simp [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, envF, Env.ofMachine, NativeRustcX64.reg, low, ext,
    Bool.beq_eq_decide_eq]

/-- A 32-bit zero test of any value: its low 32 bits are `0`. -/
theorem zero32s_eval {E : Env} (s : Sym) :
    (SBool.cmp .eq .W32 (.bin .and .W32 s s) (.lit 0)).eval E = decide ((s.eval E).setWidth 32 = 0) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext]
  simp [Bool.beq_eq_decide_eq]

theorem eq64_eval {u : MachineData} {ret : BitVec 64} (r r' : Reg64) :
    (SBool.cmp .eq .W64 (.reg r) (.reg r')).eval (envF b n u ret) = decide (reg u r = reg u r') := by
  simp [SBool.eval, Sym.eval, CmpOp.apply, envF, Env.ofMachine, NativeRustcX64.reg, low, Bool.beq_eq_decide_eq]

theorem dec64_eval {u : MachineData} {ret : BitVec 64} (r : Reg64) :
    (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg r) (.lit 1)) (.lit 0)).eval (envF b n u ret) =
      decide (reg u r - 1#64 = 0) := by
  simp [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, envF, Env.ofMachine, NativeRustcX64.reg, low, ext,
    Bool.beq_eq_decide_eq]

/-- A load of the frame's `m` bytes at its place `off` is their word at the start. -/
theorem load_frame {u : MachineData} {ret : BitVec 64} (hf : Mapped u.dmem b n) {off m : Nat} (h : off + m ≤ n) :
    (Sym.load 0 off m).eval (envF b n u ret) = BitVec.ofNat 64 (wordOf u.dmem (b + BitVec.ofNat 64 off) m) :=
  Hrk.load_eval rfl ⟨fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hf (off + i) (by omega), rfl⟩

/-! Words at a leaf: each byte is the last write's over it, or the start's (`Match.mem`). The `_at` forms are for any
region `r` of any walk; the `leaf_` forms for a frame walk's region. -/

/-- **A word a leaf wrote from one value**: where the leaf's last writes over the 8 bytes at `o` of the region `r` are
the bytes of `v` (checked on the walk's list of writes), the word there is `v`'s. -/
theorem word_sym_at {E : Env} {S : SState} {st : MachineData} (hs : Match E S st) {r : Nat} {a : BitVec 64}
    {n' o : Nat} (hr : E.regions[r]? = some (a, n')) (ho : o + 8 ≤ n') {v : Sym}
    (hw : ∀ i < 8, findWrite r (o + i) S.mem = some (v, i)) :
    WordAt st.dmem (a + BitVec.ofNat 64 o) 8 (v.eval E).toNat :=
  LibcWitness.wordAt_of_byteOf fun i hi ↦ by
    simp only [List.length_map, List.length_range] at hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hs.mem r a n' hr (o + i) (by omega)]
    simp only [memByte, hw i hi, List.getElem_map, List.getElem_range]

/-- **A word a leaf wrote, of a known value**: where the leaf's last writes over the `m` bytes at `o` of the region
`r` are the bytes of `v`, whose value is `c` (below `256 ^ m`), the word there is `c`. -/
theorem word_val_at {E : Env} {S : SState} {st : MachineData} (hs : Match E S st) {r : Nat} {a : BitVec 64}
    {n' o m : Nat} (hr : E.regions[r]? = some (a, n')) (ho : o + m ≤ n') {v : Sym} {c : Nat} (hc : c < 256 ^ m)
    (hc64 : c < 2 ^ 64) (hv : v.eval E = BitVec.ofNat 64 c)
    (hw : ∀ i < m, findWrite r (o + i) S.mem = some (v, i)) :
    WordAt st.dmem (a + BitVec.ofNat 64 o) m c :=
  wordAt_of_digits hc fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hs.mem r a n' hr (o + i) (by omega)]
    simp only [memByte, hw i hi, hv, LibcWitness.byteOf_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64]

/-- **A word a leaf did not write**: where no write of the leaf covers the `m` bytes at `o` of the region `r`, the
word there is the start's. -/
theorem word_kept_at {u : MachineData} {L : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} {st : MachineData} (hs : Match (Env.ofMachine u L vars ret) S st) {r : Nat} {a : BitVec 64}
    {n' o m : Nat} (hr : L[r]? = some (a, n')) (ho : o + m ≤ n')
    (hw : ∀ i < m, findWrite r (o + i) S.mem = none) :
    wordOf st.dmem (a + BitVec.ofNat 64 o) m = wordOf u.dmem (a + BitVec.ofNat 64 o) m := by
  unfold wordOf
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  have hi' := List.mem_range.mp hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hs.mem r a n' hr (o + i) (by omega)]
  simp only [memByte, hw i hi']
  rfl

/-- **A frame word a leaf wrote from a register**: where the leaf's last writes over the 8 bytes at `o` are the
register `r`'s at the start, the word there is `r`'s. The pushes of the callee-saved registers, the stores of
arguments. -/
theorem leaf_word_reg {u : MachineData} {ret : BitVec 64} {S : SState} {st : MachineData}
    (hs : Match (envF b n u ret) S st) {o : Nat} {r : Reg64} (ho : o + 8 ≤ n)
    (hw : ∀ i < 8, findWrite 0 (o + i) S.mem = some (.reg r, i)) :
    WordAt st.dmem (b + BitVec.ofNat 64 o) 8 (reg u r).toNat :=
  word_sym_at hs rfl ho hw

/-- **A frame word a leaf did not write**: where no write of the leaf covers the `m` bytes at `o`, the word there is
the start's. -/
theorem leaf_word_kept {u : MachineData} {ret : BitVec 64} {S : SState} {st : MachineData}
    (hs : Match (envF b n u ret) S st) {o m : Nat} (ho : o + m ≤ n)
    (hw : ∀ i < m, findWrite 0 (o + i) S.mem = none) :
    wordOf st.dmem (b + BitVec.ofNat 64 o) m = wordOf u.dmem (b + BitVec.ofNat 64 o) m :=
  word_kept_at hs rfl ho hw

omit [Host] in
private theorem wordOf_lt' (d : DataMem) (a : BitVec 64) : ∀ n, wordOf d a n < 256 ^ n
  | 0 => by simp [wordOf]
  | n + 1 => by
    have ih := wordOf_lt' d a n
    have hb : ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat ≤ 255 :=
      Nat.lt_succ_iff.mp (((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat_lt : _ < 256)
    have e : wordOf d a (n + 1) = wordOf d a n + ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat * 256 ^ n := by
      simp only [wordOf, List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [e, Nat.pow_succ]
    have := Nat.mul_le_mul_right (256 ^ n) hb
    omega

omit [Host] in
/-- A word of 8 bytes fits in 64 bits. -/
theorem wordOf_lt8 (d : DataMem) (a : BitVec 64) : wordOf d a 8 < 2 ^ 64 := wordOf_lt' d a 8

omit [Host] in
/-- A word of 4 bytes fits in 32 bits. -/
theorem wordOf_lt4 (d : DataMem) (a : BitVec 64) : wordOf d a 4 < 2 ^ 32 := wordOf_lt' d a 4

/-- **A frame byte a leaf wrote as zero**: where the leaf's last write over the byte at `o` is of the value `0`, the
byte there is `0`. -/
theorem leaf_byte_zero {u : MachineData} {ret : BitVec 64} {S : SState} {st : MachineData}
    (hs : Match (envF b n u ret) S st) {o t : Nat} (ho : o < n) (hw : findWrite 0 o S.mem = some (.lit 0, t)) :
    st.dmem.get? (b + BitVec.ofNat 64 o) = some 0 := by
  rw [hs.mem 0 b n rfl o ho]
  simp [memByte, hw, Sym.eval, byteOf]

/-- **A frame byte a leaf copied from a frame word**: where the leaf's last write over the byte at `o` is byte `t` of
the frame's word at `off` at the start, the byte there is the start's byte at `off + t`. -/
theorem leaf_byte_load {u : MachineData} {ret : BitVec 64} {S : SState} {st : MachineData}
    (hs : Match (envF b n u ret) S st) (hf : Mapped u.dmem b n) {o off t : Nat} (ho : o < n) (hoff : off + 8 ≤ n)
    (ht : t < 8) (hw : findWrite 0 o S.mem = some (.load 0 off 8, t)) :
    st.dmem.get? (b + BitVec.ofNat 64 o) = u.dmem.get? (b + BitVec.ofNat 64 (off + t)) := by
  rw [hs.mem 0 b n rfl o ho]
  simp only [memByte, hw, load_frame hf hoff]
  have hlt := wordOf_lt8 u.dmem (b + BitVec.ofNat 64 off)
  have hW : WordAt u.dmem (b + BitVec.ofNat 64 off) 8 (wordOf u.dmem (b + BitVec.ofNat 64 off) 8) :=
    ⟨fun i hi ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hf (off + i) (by omega), rfl⟩
  rw [show b + BitVec.ofNat 64 (off + t) = b + BitVec.ofNat 64 off + BitVec.ofNat 64 t by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add], hW.get? ht, byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    Nat.pow_mul]

/-- **A frame byte a leaf did not write** is the start's. -/
theorem leaf_byte_kept {u : MachineData} {ret : BitVec 64} {S : SState} {st : MachineData}
    (hs : Match (envF b n u ret) S st) {o : Nat} (ho : o < n) (hw : findWrite 0 o S.mem = none) :
    st.dmem.get? (b + BitVec.ofNat 64 o) = u.dmem.get? (b + BitVec.ofNat 64 o) := by
  rw [hs.mem 0 b n rfl o ho]
  simp only [memByte, hw]
  rfl

/-- **Frame bytes a leaf did not write** are the start's: the `m` bytes at `o`, none covered by a write of the
leaf. -/
theorem leaf_bytes_kept {u : MachineData} {ret : BitVec 64} {S : SState} {st : MachineData}
    (hs : Match (envF b n u ret) S st) {o m : Nat} (ho : o + m ≤ n)
    (hw : ∀ i < m, findWrite 0 (o + i) S.mem = none) :
    ∀ q, InRange (b + BitVec.ofNat 64 o) m q → st.dmem.get? q = u.dmem.get? q := by
  intro q hq
  obtain ⟨he, hlt⟩ := ProverAsm.Runtime.LibcWitness.eq_add_of_inRange hq
  rw [he, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact leaf_byte_kept hs (by omega) (hw _ hlt)

omit [Host] in
/-- **Bytes apart from a step's writes stay mapped.** -/
theorem mapped_same {d d' : DataMem} {W : BitVec 64 → Prop} (hso : SameOutside d d' W) {a : BitVec 64} {m : Nat}
    (hm : m ≤ 2 ^ 64) (hW : ∀ q, InRange a m q → ¬ W q) (hf : Mapped d a m) : Mapped d' a m := fun i hi ↦ by
  rw [hso _ (hW _ (inRange_ofNat hi hm))]
  exact hf i hi

omit [Host] in
/-- **A word apart from a step's writes stays.** -/
theorem wordOf_same {d d' : DataMem} {W : BitVec 64 → Prop} (hso : SameOutside d d' W) {a : BitVec 64} {m : Nat}
    (hm : m ≤ 2 ^ 64) (hW : ∀ q, InRange a m q → ¬ W q) : wordOf d' a m = wordOf d a m := by
  unfold wordOf
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  rw [hso _ (hW _ (inRange_ofNat (List.mem_range.mp hi) hm))]

/-- A register that a state gives as the register `r'` at the start holds its value there. -/
theorem leaf_reg {u : MachineData} {ret : BitVec 64} {S : SState} {st : MachineData}
    (hs : Match (envF b n u ret) S st) {r r' : Reg64} (h : S.reg r = some (.reg r')) : reg st r = reg u r' :=
  hs.regs r _ h

end

end

end ProverAsm.Threads.Start
