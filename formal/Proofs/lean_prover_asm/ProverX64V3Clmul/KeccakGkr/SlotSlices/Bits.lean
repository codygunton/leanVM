module

public import Elf.X64.Sym
public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Ctx
import ProverAsm.Heavy

/-!
# Bits of a symbolic value, and windows of a walk

`bnf x i`: bit `i` of `x` as the exclusive or of bits of atoms (loads, vector lanes, registers), found without evaluating: through the byte
shuffles, masks, shifts and `or`s of apart pieces that the bit transpose, the unpacks and the blends of the code build. `bnf_sound`.

`written_bits`: a walk whose writes to a region are aligned words with known bits leaves those bits there.

`Wins`: the regions of a walk of a loop's body, windows into the frame among them. `Wins.walk`: the walk inside a segment.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotSlices

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

/-- Bit `i` of an atom. -/
abbrev Bit := Sym × Nat

/-- The bit's value. -/
def bitVal [Kraken.Labels] (env : Env) (b : Bit) : Bool := (b.1.eval env).getLsbD b.2

/-- The exclusive or of the bits `l`. -/
def xval [Kraken.Labels] (env : Env) : List Bit → Bool
  | [] => false
  | b :: l => bitVal env b ^^ xval env l

/-- A bit added to a sum: it cancels itself. -/
def addBit (b : Bit) : List Bit → List Bit
  | [] => [b]
  | c :: l => if b = c then l else c :: addBit b l

def addBits : List Bit → List Bit → List Bit
  | [], l => l
  | b :: k, l => addBits k (addBit b l)

/-- **Bit `i` of `x`** (`i < 64`), if its form shows it. -/
def bnf : Sym → Nat → Option (List Bit)
  | .lit c, i => if c.testBit i then none else some []
  | .load r o n, i => some [(.load r o n, i)]
  | .vreg r j, i => some [(.vreg r j, i)]
  | .un op w y, i =>
    match op, w with
    | .bytes k n, _ => if i < 8 * n then (if 8 * k + i < 64 then bnf y (8 * k + i) else some []) else some []
    | .trunc, .W32 => if i < 32 then bnf y i else some []
    | _, _ => none
  | .bin .xor .W64 a b, i =>
    match bnf a i, bnf b i with
    | some k, some l => some (addBits k l)
    | _, _ => none
  | .bin .or .W64 a b, i =>
    match bnf a i, bnf b i with
    | some [], some l => some l
    | some k, some [] => some k
    | _, _ => none
  | .bin .and .W64 a (.lit c), i => if c.testBit i then bnf a i else some []
  | .bin .and .W64 (.lit c) b, i => if c.testBit i then bnf b i else some []
  | .bin .shl .W64 a (.lit c), i => if c < 64 then (if i < c then some [] else bnf a (i - c)) else none
  | .bin .shr .W64 a (.lit c), i => if c < 64 then (if c + i < 64 then bnf a (c + i) else some []) else none
  | _, _ => none

/-- **The check of a region's writes**: aligned words, word `q < n / 8`'s bit `b` being `f q b`. -/
def wordsOk (ws : List Write) (r n : Nat) (f : Nat → Nat → Bit) : Bool :=
  ws.all (fun w ↦ w.r != r || (w.n == 8 && w.off % 8 == 0)) &&
    (List.range (n / 8)).all fun q ↦
      match findWrite r (8 * q) ws with
      | some (v, 0) => (List.range 64).all fun b ↦ bnf v b == some [f q b]
      | _ => false

/-- A window: data memory that the claim may read. -/
structure WinOk [Kraken.Labels] (x : Ctx) (bs : List (BitVec 64 × Nat)) (d : DataMem) (r : BitVec 64 × Nat) : Prop where
  mapped : Mapped d r.1 r.2
  noWrap : NoWrap r.1 r.2
  rd : ∀ i < r.2, x.rd bs (r.1 + BitVec.ofNat 64 i)

/-- **The windows of a walk**: each is only read (`ro`), or the claim's to write and apart from the others. -/
structure Wins [Kraken.Labels] (x : Ctx) (bs : List (BitVec 64 × Nat)) (d : DataMem) (rs : List (BitVec 64 × Nat)) (ro : List Nat) : Prop where
  each : ∀ r ∈ rs, WinOk x bs d r
  ro : ∀ i r, rs[i]? = some r → i ∈ ro ∨ ((∀ j < r.2, x.wr bs (r.1 + BitVec.ofNat 64 j)) ∧
    ∀ j r', j ≠ i → rs[j]? = some r' → Apart r.1 r.2 r'.1 r'.2)

/-- The environment of such a walk. -/
def wenv (m : MachineData) (rs : List (BitVec 64 × Nat)) (ro : List Nat) (ret : BitVec 64 := 0) : Env :=
  { Env.ofMachine m rs (fun _ ↦ 0) ret with roRegions := ro }

end

public section

section
variable [Kraken.Labels] {env : Env}

theorem xval_addBit (b : Bit) : ∀ l, xval env (addBit b l) = (bitVal env b ^^ xval env l)
  | [] => rfl
  | c :: l => by
    unfold addBit
    split
    · next h => subst h; simp [xval]
    · rw [xval, xval_addBit b l, xval, ← Bool.xor_assoc, ← Bool.xor_assoc, Bool.xor_comm (bitVal env c)]

theorem xval_addBits : ∀ k l, xval env (addBits k l) = (xval env k ^^ xval env l)
  | [], l => by simp [addBits, xval]
  | b :: k, l => by rw [addBits, xval_addBits k, xval_addBit, xval, ← Bool.xor_assoc, Bool.xor_comm (xval env k), Bool.xor_assoc]

omit [Kraken.Labels] in
theorem lit_bit {c i : Nat} (hi : i < 64) : (BitVec.ofNat 64 c).getLsbD i = c.testBit i := by
  rw [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow]; simp [hi]

/-- **`bnf` is bit `i` of the value.** -/
theorem bnf_sound (x : Sym) (i : Nat) (l : List Bit) (hi : i < 64) (h : bnf x i = some l) : (x.eval env).getLsbD i = xval env l := by
  fun_induction bnf x i generalizing l with
  | case1 c i hc => cases h
  | case2 c i hc =>
    cases h
    rw [Sym.eval, lit_bit hi]
    simpa [xval] using hc
  | case3 r o n i => cases h; simp [xval, bitVal]
  | case4 r j i => cases h; simp [xval, bitVal]
  | case5 y i w k n h1 h2 ih =>
    rw [← ih l h2 h]
    simp only [Sym.eval, UnOp.apply, Sym.bytesOf]
    rw [lit_bit hi, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, BitVec.testBit_toNat]
    simp [h1, Nat.add_comm]
  | case6 y i w k n h1 h2 =>
    cases h
    simp only [Sym.eval, UnOp.apply, Sym.bytesOf]
    rw [lit_bit hi, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, BitVec.testBit_toNat, BitVec.getLsbD_of_ge _ _ (by omega)]
    simp [xval]
  | case7 y i w k n h1 =>
    cases h
    simp only [Sym.eval, UnOp.apply, Sym.bytesOf]
    rw [lit_bit hi, Nat.testBit_mod_two_pow]
    simp [xval, h1]
  | case8 y i h1 ih =>
    rw [← ih l hi h]
    simp [Sym.eval, UnOp.apply, ext, low, Width.bits, hi, h1]
  | case9 y i h1 =>
    cases h
    simp [Sym.eval, UnOp.apply, ext, low, Width.bits, h1, xval]
  | case10 => cases h
  | case11 a b i k l' ha hb iha ihb =>
    cases h
    rw [xval_addBits, ← iha k hi hb, ← ihb l' hi ha]
    simp [Sym.eval, BinOp.apply, low_W64, ext_W64]
  | case12 => cases h
  | case13 a b i l' ha hb iha ihb =>
    cases h
    rw [← ihb _ hi ha]
    have := iha [] hi hb
    simp only [xval] at this
    simp [Sym.eval, BinOp.apply, low_W64, ext_W64, this]
  | case14 a b i k hn ha hb iha ihb =>
    cases h
    rw [← iha _ hi hb]
    have := ihb [] hi ha
    simp only [xval] at this
    simp [Sym.eval, BinOp.apply, low_W64, ext_W64, this]
  | case15 => cases h
  | case16 a c i hc ih =>
    rw [← ih l hi h]
    simp [Sym.eval, BinOp.apply, low_W64, ext_W64, lit_bit hi, hc]
  | case17 a c i hc =>
    cases h
    simp [Sym.eval, BinOp.apply, low_W64, ext_W64, lit_bit hi, hc, xval]
  | case18 c b i _ hc ih =>
    rw [← ih l hi h]
    simp [Sym.eval, BinOp.apply, low_W64, ext_W64, lit_bit hi, hc]
  | case19 c b i _ hc =>
    cases h
    simp [Sym.eval, BinOp.apply, low_W64, ext_W64, lit_bit hi, hc, xval]
  | case20 a c i hc h1 =>
    cases h
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [shiftCount_lit .W64 c hc]
    simp [h1, xval]
  | case21 a c i hc h1 ih =>
    rw [← ih l (by omega) h]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [shiftCount_lit .W64 c hc]
    simp [h1, hi, -BitVec.getLsbD_eq_getElem]
  | case22 => cases h
  | case23 a c i hc h1 ih =>
    rw [← ih l h1 h]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [shiftCount_lit .W64 c hc]
    simp
  | case24 a c i hc h1 =>
    cases h
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [shiftCount_lit .W64 c hc]
    simp [xval, BitVec.getLsbD_of_ge _ _ (show 64 ≤ c + i by omega)]
  | case25 => cases h
  | case26 => cases h

omit [Kraken.Labels] in
/-- In aligned words of region `r`, the write at byte `8 q + b` is the one at `8 q`. -/
theorem findWrite_word {r q b : Nat} (hb : b < 8) : ∀ {ws : List Write}, (∀ w ∈ ws, w.r = r → w.n = 8 ∧ w.off % 8 = 0) →
    findWrite r (8 * q + b) ws = (findWrite r (8 * q) ws).map fun p ↦ (p.1, p.2 + b)
  | [], _ => rfl
  | w :: ws, hws => by
    have ih := findWrite_word (r := r) (q := q) hb (ws := ws) fun w hw ↦ hws w (List.mem_cons_of_mem _ hw)
    unfold findWrite
    by_cases hr : w.r = r
    · obtain ⟨hn, ho⟩ := hws w List.mem_cons_self hr
      by_cases hc : w.off ≤ 8 * q ∧ 8 * q < w.off + w.n
      · rw [ite_eq_left ⟨hr, by omega, by omega⟩, ite_eq_left ⟨hr, hc⟩]
        show some (w.v, 8 * q + b - w.off) = some (w.v, 8 * q - w.off + b)
        rw [show 8 * q + b - w.off = 8 * q - w.off + b by omega]
      · rw [ite_eq_right (fun h ↦ hc ⟨by omega, by omega⟩), ite_eq_right (fun h ↦ hc h.2), ih]
    · rw [ite_eq_right (fun h ↦ hr h.1), ite_eq_right (fun h ↦ hr h.1), ih]

/-- **The bits that a walk's writes leave.** -/
theorem written_bits {S : SState} {m : MachineData} (hm : Match env S m) {r n : Nat} {a : BitVec 64} (hr : env.regions[r]? = some (a, n))
    (hn : n % 8 = 0) {f : Nat → Nat → Bit} (h : wordsOk S.mem r n f = true) {o : Nat} (ho : o < n) :
    ∃ y : UInt8, m.dmem.get? (a + BitVec.ofNat 64 o) = some y ∧ ∀ b < 8, y.toNat.testBit b = bitVal env (f (o / 8) (8 * (o % 8) + b)) := by
  simp only [wordsOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hq := h2 (o / 8) (by omega)
  have ha : ∀ w ∈ S.mem, w.r = r → w.n = 8 ∧ w.off % 8 = 0 := fun w hw e ↦ (h1 w hw).resolve_left fun h ↦ h e
  have hm' := hm.mem r a n hr o ho
  rw [memByte, show o = 8 * (o / 8) + o % 8 by omega, findWrite_word (Nat.mod_lt _ (by decide)) ha, ← show o = 8 * (o / 8) + o % 8 by omega] at hm'
  split at hq
  · next v hv =>
    rw [hv] at hm'
    simp only [Option.map_some, Nat.zero_add] at hm'
    refine ⟨_, hm', fun b hb ↦ ?_⟩
    have := bnf_sound (env := env) v (8 * (o % 8) + b) _ (by omega) (by
      have := List.all_eq_true.1 hq (8 * (o % 8) + b) (List.mem_range.2 (by omega)); exact beq_iff_eq.1 this)
    simp only [xval, Bool.xor_false] at this
    rw [← this, byteOf, UInt8.toNat_ofNat', show (2 : Nat) ^ 8 = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, BitVec.testBit_toNat]
    simp [hb, Nat.add_comm]
  · cases hq

/-- A bit of a load is a bit of memory. -/
theorem load_bit {r o i : Nat} {a : BitVec 64} (hb : env.base r = a) {f : Nat → UInt8} (hm : ∀ j < 8, env.mem0.get? (a + BitVec.ofNat 64 (o + j)) = some (f j))
    (hi : i < 64) : bitVal env (.load r o 8, i) = (f (i / 8)).toNat.testBit (i % 8) := by
  have h := byteOf_load (env := env) (r := r) (off := o) (n := 8) (t := i / 8) (by omega) (by decide)
  rw [hb, hm _ (by omega), Option.getD_some] at h
  rw [← h, byteOf, UInt8.toNat_ofNat', show (2 : Nat) ^ 8 = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, BitVec.testBit_toNat]
  show (env.load r o 8).getLsbD i = _
  simp [Nat.mod_lt, show i % 8 + 8 * (i / 8) = i by omega]

end

section
variable [Host] {k : Nat} {x : Ctx} {bs : List (BitVec 64 × Nat)}

theorem Wins.wf {m : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} (h : Wins x bs m.dmem rs ro) : (wenv m rs ro ret).WFRo :=
  ⟨fun _ _ _ hb ↦ (h.each _ (List.mem_of_getElem? hb)).noWrap, fun _ _ _ hb ↦ (h.each _ (List.mem_of_getElem? hb)).mapped,
    fun _ _ _ _ _ _ hr hne hb hb' ↦ ((h.ro _ _ hb).resolve_left hr).2 _ _ (Ne.symm hne) hb'⟩

/-- **A walk of a loop's body**, by the steps of any relation `tr` that has the code's own steps on the segment's bytes. -/
theorem Wins.walkR {tr : MachineState → (MachineState → Prop) → Prop} (hl : ∀ s P, step1Acc (x.rd bs) (x.wr bs) Host.exe s P → Eventually tr P s) {code : List Directive} (hp : Placed code k) {cuts : List Nat} {i : Nat} {S : SState} {lv : List Leaf} {jt' : List (Nat × Nat)}
    (hw : run code jt' cuts i S = some lv) {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} {st : MachineState} (h : Wins x bs st.data.dmem rs ro)
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match (wenv st.data rs ro ret) S st.data) (hret : AllOf (fun lf ↦ lf.stop.RetOk (wenv st.data rs ro ret) k) lv)
    {P : MachineState → Prop} (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (wenv st.data rs ro ret) k st' → Eventually tr P st') lv) :
    Eventually tr P st := by
  obtain ⟨m, pc⟩ := st
  simp only at hpc
  subst hpc
  refine eventually_trans _ _ _ _ (Eventually.of_lift (fun s P h ↦ hl s P (step1Acc_iff.mpr h)) (run_reachesIn (Rd := x.rd bs) (Wr := x.wr bs) hp hw h.wf
    (fun _ h ↦ mem_of_allOf hret h) hm (fun r b n hb i hi ↦ (h.each _ (List.mem_of_getElem? hb)).rd i hi) fun r b n hb hr i hi ↦ ((h.ro r _ hb).resolve_left hr).1 i hi))
    fun st ⟨lf, hlf, h⟩ ↦ mem_of_allOf cont hlf st h

/-- **A walk of a loop's body, inside a segment.** -/
theorem Wins.walk {code : List Directive} (hp : Placed code k) {cuts : List Nat} {i : Nat} {S : SState} {lv : List Leaf} {jt' : List (Nat × Nat)}
    (hw : run code jt' cuts i S = some lv) {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} {st : MachineState} (h : Wins x bs st.data.dmem rs ro)
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match (wenv st.data rs ro ret) S st.data) (hret : AllOf (fun lf ↦ lf.stop.RetOk (wenv st.data rs ro ret) k) lv)
    {P : MachineState → Prop} (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (wenv st.data rs ro ret) k st' → Eventually (x.tr bs) P st') lv) :
    Eventually (x.tr bs) P st := h.walkR (fun _ _ h ↦ .inl (step1Acc_iff.mp h)) hp hw hpc hm hret cont

/-- A walk changes only what it writes. -/
theorem Wins.same {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} (h : Wins x bs m.dmem rs ro) {S : SState}
    (hm : Match (wenv m rs ro ret) S m') {r : Nat} {b : BitVec 64} {n : Nat} (hr : rs[r]? = some (b, n)) (hl : writesWithin S [(r, 0, n)] = true) :
    SameOutside m.dmem m'.dmem (InRange b n) ∧ Kept m.dmem m'.dmem := by
  refine ⟨(hm.sameOutside_within h.wf hl).mono fun a ha ↦ ?_, hm.kept_ro h.wf⟩
  obtain ⟨p, hp, b', sz, hg, i, _, h2, rfl⟩ := lim_at ha
  cases List.mem_singleton.mp hp
  cases Option.some.inj (hr.symm.trans hg)
  exact inRange_ofNat h2 (by have := (h.each _ (List.mem_of_getElem? hr)).noWrap; unfold NoWrap at this; omega)

/-- A walk that writes nothing. -/
theorem Wins.same_nil {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} (h : Wins x bs m.dmem rs ro) {S : SState}
    (hm : Match (wenv m rs ro ret) S m') (hl : writesWithin S [] = true) : ∀ q, m'.dmem.get? q = m.dmem.get? q :=
  fun q ↦ (hm.sameOutside_within h.wf hl) q fun ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil

/-! ## Steps of the body -/

/-- The registers outside `L` keep their values. -/
@[expose] def keepsR (S : SState) (L : List Reg64) : Bool := allRegs.all fun r ↦ L.contains r || S.reg r == some (.reg r)

/-- **What a step of the body keeps**: the registers outside `L`, the direction flag, the memory outside `Z`, and what is mapped. -/
structure Stp (L : List Reg64) (Z : BitVec 64 → Prop) (st st' : MachineState) : Prop where
  regs : ∀ r, L.contains r = false → reg st'.data r = reg st.data r
  df : st'.data.df = st.data.df
  same : SameOutside st.data.dmem st'.data.dmem Z
  kept : Kept st.data.dmem st'.data.dmem

omit [Host] in
theorem Stp.refl {L : List Reg64} {Z : BitVec 64 → Prop} (st : MachineState) : Stp L Z st st :=
  ⟨fun _ _ ↦ rfl, rfl, fun _ _ ↦ rfl, fun _ h ↦ h⟩

omit [Host] in
theorem Stp.trans {L L' M : List Reg64} {Z Z' Y : BitVec 64 → Prop} {st st' st'' : MachineState} (h : Stp L Z st st') (h' : Stp L' Z' st' st'')
    (hL : ∀ r, M.contains r = false → L.contains r = false ∧ L'.contains r = false) (hZ : ∀ q, Z q ∨ Z' q → Y q) : Stp M Y st st'' :=
  ⟨fun r hr ↦ (h'.regs r (hL r hr).2).trans (h.regs r (hL r hr).1), h'.df.trans h.df,
    fun q hq ↦ (h'.same q fun h ↦ hq (hZ q (.inr h))).trans (h.same q fun h ↦ hq (hZ q (.inl h))), fun q hq ↦ h'.kept q (h.kept q hq)⟩

/-- Checks an inclusion of lists of registers, register by register. -/
macro "regs_sub" : tactic => `(tactic| (intro r; cases r <;> decide))

omit [Host] in
theorem keepsR_reg {S : SState} {L : List Reg64} (h : keepsR S L = true) {r : Reg64} (hr : L.contains r = false) : S.reg r = some (.reg r) := by
  have := List.all_eq_true.1 h r (mem_allRegs r)
  rw [hr, Bool.false_or] at this
  exact beq_iff_eq.1 this

/-- A walk of windows as a step: it writes at most window `r`. -/
theorem Wins.stp {st st' : MachineState} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} (h : Wins x bs st.data.dmem rs ro) {S : SState}
    (hm : Match (wenv st.data rs ro ret) S st'.data) {L : List Reg64} (hL : keepsR S L = true) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : rs[r]? = some (b, n)) (hl : writesWithin S [(r, 0, n)] = true) : Stp L (InRange b n) st st' :=
  ⟨fun r hr ↦ hm.regs r _ (keepsR_reg hL hr), hm.df, (h.same hm hr hl).1, (h.same hm hr hl).2⟩

/-- A walk of windows that writes nothing. -/
theorem Wins.stp_nil {st st' : MachineState} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} (h : Wins x bs st.data.dmem rs ro) {S : SState}
    (hm : Match (wenv st.data rs ro ret) S st'.data) {L : List Reg64} (hL : keepsR S L = true) (hl : writesWithin S [] = true) :
    Stp L (fun _ ↦ False) st st' :=
  ⟨fun r hr ↦ hm.regs r _ (keepsR_reg hL hr), hm.df, fun q _ ↦ h.same_nil hm hl q, hm.kept_ro h.wf⟩

/-- **A loop of `N` passes.** -/
theorem iter {I : Nat → MachineState → Prop} {Q : MachineState → Prop} {N : Nat}
    (step : ∀ j st, j < N → I j st → Eventually (x.tr bs) (fun st' ↦ if j + 1 = N then Q st' else I (j + 1) st') st) :
    ∀ n j st, j + (n + 1) = N → I j st → Eventually (x.tr bs) Q st := by
  intro n
  induction n with
  | zero => exact fun j st hj h ↦ Eventually.monoR (step j st (by omega) h) fun st' h' ↦ by rwa [ite_eq_left (by omega)] at h'
  | succ n ih => exact fun j st hj h ↦ eventually_trans _ _ _ _ (step j st (by omega) h) fun st' h' ↦ ih (j + 1) st' (by omega) (by rwa [ite_eq_right (by omega)] at h')

/-! ## Vector registers -/

/-- Register `r` holds the words `l`, zero past them. -/
@[expose] def VLit (m : MachineData) (r : RegMm) (l : List Nat) : Prop := ∀ i, i < 8 → lane64 (m.zmms.get512 r) i = BitVec.ofNat 64 (l.getD i 0)

theorem lits_eval (env : Env) (l : List Nat) (i : Nat) : (vlaneAt (l.map .lit) i).eval env = BitVec.ofNat 64 (l.getD i 0) := by
  unfold vlaneAt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

theorem VLit.of {m : MachineData} {env : Env} {S : SState} (hm : Match env S m) {r : RegMm} {l : List Nat} (h : S.vreg r = some (l.map .lit)) : VLit m r l :=
  fun i hi ↦ by rw [hm.vregs r _ h i (by show 64 * i < 512; omega), lits_eval]

theorem VLit.vecOk {m : MachineData} {env : Env} {r : RegMm} {l : List Nat} (h : VLit m r l) : VecOk env (l.map .lit) (m.zmms.get512 r) := fun i hi ↦ by
  rw [h i (by have : 64 * i < 512 := hi; omega), lits_eval]

omit [Host] in
theorem u8_ext {y z : UInt8} (h : ∀ b < 8, y.toNat.testBit b = z.toNat.testBit b) : y = z := by
  apply UInt8.toNat_inj.1
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 8
  · exact h b hb
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega : 8 ≤ b))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le z.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega : 8 ≤ b)))]

omit [Host] in
/-- Adding to a counter below the word's size. -/
theorem cnt_eq {a b n : Nat} (h : n = a + b) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 n := by rw [h, BitVec.ofNat_add]

omit [Host] in
/-- **The checks of a slice pass**, `slice_index_fail`'s: of `n` (`a`), the more than `c` elements from `s` (`b`) are there. -/
theorem rest_ok [Kraken.Labels] {env : Env} {a b : Sym} {n s c : Nat} (ha : a.eval env = BitVec.ofNat 64 n) (hb : b.eval env = BitVec.ofNat 64 s)
    (h : s + c < n) (hn : n < 2 ^ 64) (hc : c < 2 ^ 64) : (SBool.cmp .ult .W64 a b).eval env = false ∧
      (SBool.or (.cmp .ult .W64 (.bin .sub .W64 a b) (.lit c)) (.cmp .eq .W64 (.bin .sub .W64 a b) (.lit c))).eval env = false := by
  have e : (Sym.bin .sub .W64 a b).eval env = BitVec.ofNat 64 (n - s) := by
    rw [Sym.eval, ha, hb]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show Width.W64.bits = 64 from rfl]
    omega
  constructor
  · show CmpOp.apply .ult .W64 (a.eval env) (b.eval env) = false
    rw [ha, hb]
    simp only [CmpOp.apply, low_W64, BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat]
    rw [show Width.W64.bits = 64 from rfl, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]
    omega
  · show (CmpOp.apply .ult .W64 ((Sym.bin .sub .W64 a b).eval env) (BitVec.ofNat 64 c) || CmpOp.apply .eq .W64 ((Sym.bin .sub .W64 a b).eval env) (BitVec.ofNat 64 c)) = false
    rw [e, Bool.or_eq_false_iff]
    refine ⟨?_, ?_⟩
    · simp only [CmpOp.apply, low_W64, BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat]
      rw [show Width.W64.bits = 64 from rfl, Nat.mod_eq_of_lt (show n - s < 2 ^ 64 by omega), Nat.mod_eq_of_lt hc]
      omega
    · simp only [CmpOp.apply, low_W64, beq_eq_false_iff_ne]
      exact fun e ↦ absurd (ofNat_inj (by omega) hc e) (by omega)

omit [Host] in
theorem add_off (a : BitVec 64) (i j : Nat) : a + BitVec.ofNat 64 i + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (i + j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

omit [Host] in
/-- Runs of bytes that share none are apart. -/
theorem apart_of_off {a b : BitVec 64} {n m : Nat} (hn : 0 < n) (hm : 0 < m) (h : ∀ i < n, ¬ InRange b m (a + BitVec.ofNat 64 i)) (hb : NoWrap b m) :
    Apart a n b m := Classical.byContradiction fun hap ↦ by
  obtain ⟨q, h1, h2, h3⟩ := common_of_not_apart hn hm hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := a) (a := q) (n := n) (by omega) (by omega)
  exact h i hi ((Sym.inRange_iff hb).2 (by omega))

/-- A window inside a window. -/
theorem WinOk.sub {d : DataMem} {a : BitVec 64} {n o l : Nat} (h : WinOk x bs d (a, n)) (ho : o + l ≤ n) (hl : 0 < l) : WinOk x bs d (a + BitVec.ofNat 64 o, l) := by
  have hn := h.noWrap
  unfold NoWrap at hn
  refine ⟨fun i hi ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · rw [add_off]; exact h.mapped _ (by have : i < l := hi; omega)
  · show NoWrap (a + BitVec.ofNat 64 o) l
    unfold NoWrap
    rw [Sym.toNat_add_ofNat _ _ (by simp only at hn; omega)]
    simp only at hn
    omega
  · rw [add_off]; exact h.rd _ (by have : i < l := hi; omega)

theorem WinOk.kept {d d' : DataMem} {r : BitVec 64 × Nat} (h : WinOk x bs d r) (hk : Kept d d') : WinOk x bs d' r :=
  ⟨fun i hi ↦ hk _ (h.mapped i hi), h.noWrap, h.rd⟩

end

end

end ProverX64V3Clmul.KeccakGkr.SlotSlices
