module

public import Bridge.Elf.X64.BinaryBridge
import ProverAsm.Heavy

/-!
# An instruction with a label, against the decoded one

The decoder gives a memory operand with a number `v` as its displacement; a program has an expression `e` with a label there. `x64InstrMatches` first
asks whether the two instructions are equal, and only then compares the parts. Here the two come from one instruction `i`:

- `setDisp e i`: `i` with the displacement `e` in each memory operand;
- `oneMem i`: a form whose parts `x64InstrMatches` compares, with one memory operand and numbers as immediates;
- `dispOf d`: the number in the one memory operand; `dispOf_ok`: then `d` is `setDisp (.int64 v) d`;
- **`match_setDisp`**: if `e` has the value `v`, `setDisp e i` matches `setDisp (.int64 v) i`. For literals both sides are `rfl`;
- `match_disp`: the whole test for the five forms of a displacement with one label (`dispE`), from numbers;
- `branch`, `jcc_ok`: a jump or a call to a label.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustc.ElfWitness NativeRustcX64
open Kraken.X64 (Operation)

@[expose] public section

def setA (e : ConstExpr) (a : AddrExpr) : AddrExpr := { a with disp := e }

def setRm (e : ConstExpr) {w : Width} : RegOrMem w → RegOrMem w
  | .reg r => .reg r
  | .mem a => .mem (setA e a)

def setOpd (e : ConstExpr) {w : Width} : Operand w → Operand w
  | .regOrMem a => .regOrMem (setRm e a)
  | .imm i => .imm i

def setT (e : ConstExpr) : RelRegOrMem → RelRegOrMem
  | .mem a => .mem (setA e a)
  | t => t

/-- The operation with the displacement `e` in each memory operand, for the forms of `memR`. -/
def setR (e : ConstExpr) {w : Width} : Operation w → Operation w
  | .mov d s => .mov (setRm e d) (setOpd e s)
  | .movsx d s => .movsx (setRm e d) (setRm e s)
  | .movzx d s => .movzx (setRm e d) (setRm e s)
  | .push s => .push (setOpd e s)
  | .pop d => .pop (setRm e d)
  | .setcc k d => .setcc k (setRm e d)
  | .cmovcc k d s => .cmovcc k d (setRm e s)
  | .lea d a => .lea d (setA e a)
  | .add d s => .add (setRm e d) (setOpd e s)
  | .adc d s => .adc (setRm e d) (setOpd e s)
  | .sub d s => .sub (setRm e d) (setOpd e s)
  | .sbb d s => .sbb (setRm e d) (setOpd e s)
  | .cmp d s => .cmp (setRm e d) (setOpd e s)
  | .test d s => .test (setRm e d) (setOpd e s)
  | .and d s => .and (setRm e d) (setOpd e s)
  | .or d s => .or (setRm e d) (setOpd e s)
  | .xor d s => .xor (setRm e d) (setOpd e s)
  | .not d => .not (setRm e d)
  | .neg d => .neg (setRm e d)
  | .inc d => .inc (setRm e d)
  | .dec d => .dec (setRm e d)
  | .mul s => .mul (setRm e s)
  | .imul1 s => .imul1 (setRm e s)
  | .imul d s t => .imul d (setRm e s) (setOpd e t)
  | .div s => .div (setRm e s)
  | .xchg d s => .xchg (setRm e d) s
  | .lock o a => .lock o (setA e a)
  | .mulx d s t => .mulx d s (setRm e t)
  | .jmp t => .jmp (setT e t)
  | .call t => .call (setT e t)
  | op => op

/-- The operation with the displacement `e` in its memory operands. -/
def setV (e : ConstExpr) {w : AvxWidth} (op : AvxOperation w) : AvxOperation w := avxMapMem (m := Id) (setA e) op

/-- **The instruction with the displacement `e` in each memory operand.** -/
def setDisp (e : ConstExpr) : Instr → Instr
  | .regular a w op => .regular a w (setR e op)
  | .avx a w op => .avx a w (setV e op)

def numK : ConstExpr → Bool
  | .int64 _ => true
  | _ => false

/-- The operand has no memory, and a number as its immediate. -/
def plainO {w : Width} : Operand w → Bool
  | .regOrMem (.reg _) => true
  | .imm i => numK i
  | _ => false

def isM {w : Width} : RegOrMem w → Bool
  | .mem _ => true
  | .reg _ => false

/-- One of the two operands is memory. -/
def oneO {w : Width} : RegOrMem w → Operand w → Bool
  | .mem _, s => plainO s
  | .reg _, .regOrMem a => isM a
  | .reg _, .imm _ => false

/-- The forms that `x64InstrMatches` compares, with one memory operand and numbers as immediates. -/
def memR {w : Width} : Operation w → Bool
  | .mov d s | .add d s | .adc d s | .sub d s | .sbb d s | .cmp d s | .test d s | .and d s | .or d s | .xor d s => oneO d s
  | .movsx d s | .movzx d s => !isM d && isM s
  | .push (.regOrMem a) => isM a
  | .pop d | .setcc _ d | .not d | .neg d | .inc d | .dec d | .mul d | .imul1 d | .div d | .cmovcc _ _ d | .xchg d _ | .mulx _ _ d => isM d
  | .lea _ _ | .lock _ _ => true
  | .imul none s t | .imul (some (.reg _)) s t => isM s && plainO t
  | .jmp (.mem _) | .call (.mem _) => true
  | _ => false

/-- The memory operands of a vector operation, as `avxOpMatches` finds them. -/
def memsV {w : AvxWidth} (op : AvxOperation w) : List AddrExpr :=
  ((avxMapMem (m := StateM (List AddrExpr)) (fun a ↦ do modify (a :: ·); pure a) op).run []).2

/-- **An instruction with one memory operand, in a form that is compared part by part.** -/
def oneMem : Instr → Bool
  | .regular _ _ op => memR op
  | .avx _ _ op => match memsV op with
    | [_] => true
    | _ => false

/-- The number in the displacement. -/
def dispA : AddrExpr → Option Int64
  | ⟨_, _, .int64 v, _⟩ => some v
  | _ => none

def dispRm {w : Width} : RegOrMem w → Option Int64
  | .mem a => dispA a
  | .reg _ => none

def dispTwo {w : Width} : RegOrMem w → Operand w → Option Int64
  | .mem a, s => bif plainO s then dispA a else none
  | .reg _, .regOrMem a => dispRm a
  | .reg _, .imm _ => none

def dispR {w : Width} : Operation w → Option Int64
  | .mov d s | .add d s | .adc d s | .sub d s | .sbb d s | .cmp d s | .test d s | .and d s | .or d s | .xor d s => dispTwo d s
  | .movsx (.reg _) s | .movzx (.reg _) s => dispRm s
  | .push (.regOrMem a) => dispRm a
  | .pop d | .setcc _ d | .not d | .neg d | .inc d | .dec d | .mul d | .imul1 d | .div d | .cmovcc _ _ d | .xchg d _ | .mulx _ _ d => dispRm d
  | .lea _ a | .lock _ a => dispA a
  | .imul none s t | .imul (some (.reg _)) s t => bif plainO t then dispRm s else none
  | .jmp (.mem a) | .call (.mem a) => dispA a
  | _ => none

/-- **The number in the one memory operand** of an instruction with the form `oneMem`. -/
def dispOf : Instr → Option Int64
  | .regular _ _ op => dispR op
  | .avx _ _ op => match memsV op with
    | [a] => dispA a
    | _ => none

/-- The value of the expression as a number, where each label is at `a` and the next instruction at `nx`. -/
def valK (nx a : Nat) : ConstExpr → Nat
  | .label _ => a
  | .int64 i => i.toBitVec.toNat
  | .after_current_instruction => nx
  | .add x y => valK nx a x + valK nx a y
  | .sub x y => valK nx a x + (2 ^ 64 - valK nx a y % 2 ^ 64)

/-- The value is `v`, modulo `2 ^ 64`. -/
def valueK (nx a : Nat) (e : ConstExpr) (v : Int64) : Bool := Nat.beq (valK nx a e % 2 ^ 64) v.toBitVec.toNat

/-- The forms of a displacement with the label `l`. -/
def dispE (g : Nat) (k : Int64) (l : Label) : ConstExpr := match g with
  | 0 => .sub (.label l) .after_current_instruction
  | 1 => .sub (.add (.label l) (.int64 k)) .after_current_instruction
  | 2 => .label l
  | 3 => .add (.label l) (.int64 k)
  | _ => .sub (.sub (.label l) (.int64 k)) .after_current_instruction

/-- The only label in the expression is `l`. -/
def onlyL (l : Label) : ConstExpr → Prop
  | .label m => m = l
  | .int64 _ | .after_current_instruction => True
  | .add x y | .sub x y => onlyL l x ∧ onlyL l y

/-- The jump or call `d` with its target, the number `a`, written as the label `l`. -/
def branch (l : Label) (a : Nat) : Instr → Option Instr
  | .regular .W64 .W64 (.jmp (.rel (.int64 v))) => bif Nat.beq v.toUInt64.toNat a then some (.regular .W64 .W64 (.jmp (.rel (.sub (.label l) .after_current_instruction)))) else none
  | .regular .W64 .W64 (.call (.rel (.int64 v))) => bif Nat.beq v.toUInt64.toNat a then some (.regular .W64 .W64 (.call (.rel (.sub (.label l) .after_current_instruction)))) else none
  | _ => none

end

public section

variable {pc nx : Nat} {adr : Label → Option Nat} {ext : Label → Bool} {e : ConstExpr} {v : Int64}

/-! ## The parts -/

private theorem reg_refl {w : Width} (r : Reg w) : (r == r) = true := by
  cases r with
  | low r w => cases r <;> cases w <;> rfl
  | _ => rfl

private theorem cond_refl (k : CondCode) : (k == k) = true := by cases k <;> rfl

private theorem lock_refl {w : Width} (o : LockOp w) : (o == o) = true := by
  cases o with
  | xadd r => exact reg_refl r
  | cmpxchg r => exact reg_refl r
  | _ => rfl

private theorem addr_ok (h : evalX64Const pc nx adr e = some v) (a : AddrExpr) :
    addrMatches pc nx adr ext (setA e a) (setA (.int64 v) a) = true := by
  have h1 : (a.base == a.base) = true := by
    cases a.base with
    | none => rfl
    | some b => cases b with
      | rip => rfl
      | reg r => cases r <;> rfl
  have h2 : (a.idx == a.idx) = true := by
    cases a.idx with
    | none => rfl
    | some b =>
      obtain ⟨r, s⟩ := b
      cases r <;> cases s <;> rfl
  have h3 : (a.seg == a.seg) = true := by
    cases a.seg with
    | none => rfl
    | some b => cases b; rfl
  unfold addrMatches setA constMatches
  dsimp only
  rw [h1, h2, h3, h]
  simp [evalX64Const]

private theorem rm_ok (h : evalX64Const pc nx adr e = some v) {w : Width} (a : RegOrMem w) :
    rmMatches pc nx adr ext (setRm e a) (setRm (.int64 v) a) = true := by
  cases a with
  | reg r => exact reg_refl r
  | mem a => exact addr_ok h a

private theorem reg_ok {w : Width} (r : Reg w) : rmMatches pc nx adr ext (.reg r) (.reg r) = true := reg_refl r

private theorem num_ok {w : Width} {i : ConstExpr} (hi : numK i = true) : constMatches w pc nx adr ext i i = true := by
  cases i with
  | int64 n => cases w <;> simp [constMatches, evalX64Const]
  | _ => cases hi

private theorem opd_ok (h : evalX64Const pc nx adr e = some v) {w : Width} {s : Operand w} (hs : ∀ i, s = .imm i → numK i = true) :
    opMatches pc nx adr ext (setOpd e s) (setOpd (.int64 v) s) = true := by
  cases s with
  | regOrMem a => exact rm_ok h a
  | imm i => exact num_ok (hs i rfl)

private theorem one_imm {w : Width} {d : RegOrMem w} {s : Operand w} (h : oneO d s = true) : ∀ i, s = .imm i → numK i = true := by
  rintro i rfl
  cases d with
  | reg r => cases h
  | mem a => exact h

private theorem plain_imm {w : Width} {s : Operand w} (h : plainO s = true) : ∀ i, s = .imm i → numK i = true := by
  rintro i rfl
  exact h

/-! ## Vector operations: `avxMapMem` maps the memory operands -/

private theorem mems_map (g : AddrExpr → AddrExpr) {w : AvxWidth} (op : AvxOperation w) : memsV (avxMapMem (m := Id) g op) = (memsV op).map g := by
  cases op
  all_goals (repeat' (rename AvxRegOrMem _ => x; cases x))
  all_goals (repeat' (rename RegOrMem _ => x; cases x))
  all_goals rfl

private theorem map_map (f g : AddrExpr → AddrExpr) {w : AvxWidth} (op : AvxOperation w) :
    avxMapMem (m := Id) f (avxMapMem (m := Id) g op) = avxMapMem (m := Id) (f ∘ g) op := by
  cases op
  all_goals (repeat' (rename AvxRegOrMem _ => x; cases x))
  all_goals (repeat' (rename RegOrMem _ => x; cases x))
  all_goals rfl

private theorem oneMem_avx {aw : Width} {w : AvxWidth} {op : AvxOperation w} (hi : oneMem (.avx aw w op) = true) : ∃ a, memsV op = [a] := by
  unfold oneMem at hi
  dsimp only at hi
  split at hi
  · next a hm => exact ⟨a, hm⟩
  · cases hi

private theorem no_zero {a : AddrExpr} (h : ([] : List AddrExpr) = [a]) : False := by cases h

private theorem no_two {a b c : AddrExpr} {l : List AddrExpr} (h : a :: b :: l = [c]) : False := by cases h

/-- With one memory operand, only the value there counts. -/
private theorem map_at (f : AddrExpr → AddrExpr) {w : AvxWidth} (op : AvxOperation w) {a : AddrExpr} (hm : memsV op = [a]) :
    avxMapMem (m := Id) f op = avxMapMem (m := Id) (fun _ ↦ f a) op := by
  cases op
  all_goals (repeat' (rename AvxRegOrMem _ => x; cases x))
  all_goals (repeat' (rename RegOrMem _ => x; cases x))
  all_goals first
    | exact (no_zero hm).elim
    | exact (no_two hm).elim
    | (cases (List.cons.inj hm).1; rfl)

private theorem map_one {f g h : AddrExpr → AddrExpr} {a : AddrExpr} {w : AvxWidth} (op : AvxOperation w) (hm : memsV op = [a]) (he : f (g a) = h a) :
    avxMapMem (m := Id) f (avxMapMem (m := Id) g op) = avxMapMem (m := Id) h op := by
  rw [map_map, map_at _ op hm, map_at h op hm, Function.comp_apply, he]

private theorem avx_ok (h : evalX64Const pc nx adr e = some v) {w : AvxWidth} {op : AvxOperation w} {a : AddrExpr} (hm : memsV op = [a]) :
    avxOpMatches pc nx adr ext (setV e op) (setV (.int64 v) op) = true := by
  have hd : memsV (setV (.int64 v) op) = [setA (.int64 v) a] := by
    unfold setV
    rw [mems_map, hm]
    rfl
  unfold avxOpMatches
  rw [show ((avxMapMem (m := StateM (List AddrExpr)) (fun a ↦ do modify (a :: ·); pure a) (setV (.int64 v) op)).run []).2 = [setA (.int64 v) a] from hd]
  dsimp only
  rw [beq_iff_eq]
  refine map_one op hm ?_
  exact ite_eq_left (addr_ok h a)

/-! ## The whole instruction -/

/-- **The program's instruction matches the decoded one**, where the expression in its memory operand has the decoded number as its value. -/
theorem match_setDisp {i : Instr} (hi : oneMem i = true) (h : evalX64Const pc nx adr e = some v) :
    x64InstrMatches (setDisp e i) (setDisp (.int64 v) i) pc nx adr ext = true := by
  unfold x64InstrMatches
  split
  · rfl
  cases i with
  | regular aw w op =>
    unfold setDisp
    dsimp only
    rw [ite_eq_right (by cases aw <;> exact Bool.false_ne_true), dite_eq_left rfl]
    unfold oneMem at hi
    cases op with
    | imul d s t =>
      cases d with
      | none =>
        obtain ⟨-, ht⟩ := Bool.and_eq_true_iff.mp hi
        simp only [setR, rm_ok h, opd_ok h (plain_imm ht), Bool.and_self]
      | some d => cases d with
        | reg r =>
          obtain ⟨-, ht⟩ := Bool.and_eq_true_iff.mp hi
          simp only [setR, rm_ok h, opd_ok h (plain_imm ht), reg_ok, Bool.and_self]
        | mem a => cases hi
    | push s => cases s with
      | regOrMem a => exact rm_ok h a
      | imm i => cases hi
    | jmp t | call t => cases t with
      | mem a => exact addr_ok h a
      | _ => cases hi
    | _ =>
      first
        | (cases hi; done)
        | (simp only [setR, rm_ok h, opd_ok h (one_imm hi), Bool.and_self])
        | (simp only [setR, rm_ok h, addr_ok h, reg_refl, cond_refl, lock_refl, Bool.and_self, dite_true])
  | avx aw w op =>
    unfold setDisp
    dsimp only
    rw [dite_eq_left rfl]
    obtain ⟨a, hm⟩ := oneMem_avx hi
    rw [avx_ok h hm]
    cases aw <;> rfl

/-! ## The decoded instruction is its own `setDisp` -/

private theorem dispA_ok {a : AddrExpr} (h : dispA a = some v) : setA (.int64 v) a = a := by
  obtain ⟨b, i, d, g⟩ := a
  cases d <;> cases h
  rfl

private theorem dispRm_ok {w : Width} {a : RegOrMem w} (h : dispRm a = some v) : isM a = true ∧ setRm (.int64 v) a = a := by
  cases a with
  | reg r => cases h
  | mem a => exact ⟨rfl, congrArg RegOrMem.mem (dispA_ok h)⟩

private theorem plain_set {w : Width} {s : Operand w} (h : plainO s = true) : setOpd e s = s := by
  cases s with
  | regOrMem a => cases a with
    | reg r => rfl
    | mem a => cases h
  | imm i => rfl

private theorem dispTwo_ok {w : Width} {d : RegOrMem w} {s : Operand w} (h : dispTwo d s = some v) :
    oneO d s = true ∧ setRm (.int64 v) d = d ∧ setOpd (.int64 v) s = s := by
  cases d with
  | mem a =>
    dsimp only [dispTwo] at h
    cases hs : plainO s with
    | false => rw [hs] at h; cases h
    | true =>
      rw [hs] at h
      exact ⟨hs, congrArg RegOrMem.mem (dispA_ok h), plain_set hs⟩
  | reg r => cases s with
    | imm i => cases h
    | regOrMem a =>
      obtain ⟨h1, h2⟩ := dispRm_ok (a := a) h
      exact ⟨h1, rfl, congrArg Operand.regOrMem h2⟩

private theorem dispPlain_ok {w : Width} {s : RegOrMem w} {t : Operand w} (h : (bif plainO t then dispRm s else none) = some v) :
    (isM s && plainO t) = true ∧ setRm (.int64 v) s = s ∧ setOpd (.int64 v) t = t := by
  cases ht : plainO t with
  | false => rw [ht] at h; cases h
  | true =>
    rw [ht] at h
    obtain ⟨h1, h2⟩ := dispRm_ok (a := s) h
    exact ⟨by rw [h1]; rfl, h2, plain_set ht⟩

private theorem dispR_ok {w : Width} {op : Operation w} (h : dispR op = some v) : memR op = true ∧ setR (.int64 v) op = op := by
  cases op with
  | mov d s | add d s | adc d s | sub d s | sbb d s | cmp d s | test d s | and d s | or d s | xor d s =>
    obtain ⟨h1, h2, h3⟩ := dispTwo_ok (d := d) (s := s) h
    exact ⟨h1, by simp only [setR, h2, h3]⟩
  | movsx d s | movzx d s =>
    cases d with
    | mem a => cases h
    | reg r =>
      obtain ⟨h1, h2⟩ := dispRm_ok (a := s) h
      exact ⟨h1, by first | exact congrArg (Operation.movsx (.reg r)) h2 | exact congrArg (Operation.movzx (.reg r)) h2⟩
  | push s => cases s with
    | imm i => cases h
    | regOrMem a =>
      obtain ⟨h1, h2⟩ := dispRm_ok (a := a) h
      exact ⟨h1, congrArg (Operation.push ∘ Operand.regOrMem) h2⟩
  | pop d | not d | neg d | inc d | dec d | mul d | imul1 d | div d | setcc _ d | cmovcc _ _ d | xchg d _ | mulx _ _ d =>
    obtain ⟨h1, h2⟩ := dispRm_ok (a := d) h
    exact ⟨h1, by simp only [setR, h2]⟩
  | lea _ a | lock _ a => exact ⟨rfl, by simp only [setR, dispA_ok h]⟩
  | jmp t | call t => cases t with
    | mem a => exact ⟨rfl, by simp only [setR, setT, dispA_ok h]⟩
    | _ => cases h
  | imul d s t =>
    cases d with
    | none =>
      obtain ⟨h1, h2, h3⟩ := dispPlain_ok (s := s) (t := t) h
      exact ⟨h1, by simp only [setR, h2, h3]⟩
    | some d => cases d with
      | mem a => cases h
      | reg r =>
        obtain ⟨h1, h2, h3⟩ := dispPlain_ok (s := s) (t := t) h
        exact ⟨h1, by simp only [setR, h2, h3]⟩
  | _ => cases h

private theorem map_self {w : AvxWidth} (op : AvxOperation w) : avxMapMem (m := Id) id op = op := by
  cases op
  all_goals (repeat' (rename AvxRegOrMem _ => x; cases x))
  all_goals (repeat' (rename RegOrMem _ => x; cases x))
  all_goals rfl

/-- **An instruction whose one memory operand has the number `v`** has the form, and is its own `setDisp`. -/
theorem dispOf_ok {d : Instr} (h : dispOf d = some v) : oneMem d = true ∧ setDisp (.int64 v) d = d := by
  cases d with
  | regular aw w op =>
    obtain ⟨h1, h2⟩ := dispR_ok (op := op) h
    exact ⟨h1, congrArg (Instr.regular aw w) h2⟩
  | avx aw w op =>
    unfold dispOf at h
    dsimp only at h
    split at h
    · next a hm =>
      refine ⟨by unfold oneMem; dsimp only; rw [hm], congrArg (Instr.avx aw w) ?_⟩
      unfold setV
      rw [map_at _ op hm, dispA_ok h]
      exact ((map_at id op hm).symm).trans (map_self op)
    · cases h

private theorem ofNat_eq {x : Nat} {i : Int64} (h : x % 2 ^ 64 = i.toBitVec.toNat) : Int64.ofNat x = i := by
  rw [← Int64.toBitVec_inj]
  apply BitVec.eq_of_toNat_eq
  simpa using h

private theorem eval_ofNat {l : Label} {a : Nat} (hl : adr l = some a) : ∀ {e : ConstExpr}, onlyL l e →
    evalX64Const pc nx adr e = some (Int64.ofNat (valK nx a e))
  | .label m, h => by
    obtain rfl : m = l := h
    simp [evalX64Const, valK, hl]
  | .int64 i, _ => by
    unfold evalX64Const valK
    rw [ofNat_eq (Nat.mod_eq_of_lt i.toBitVec.isLt)]
  | .after_current_instruction, _ => rfl
  | .add x y, h => by
    have hx := eval_ofNat hl (e := x) h.1
    have hy := eval_ofNat hl (e := y) h.2
    have e : Int64.ofNat (valK nx a x + valK nx a y) = Int64.ofNat (valK nx a x) + Int64.ofNat (valK nx a y) := ofNat_eq (by simp)
    simp [evalX64Const, hx, hy, valK, e]
  | .sub x y, h => by
    have hx := eval_ofNat hl (e := x) h.1
    have hy := eval_ofNat hl (e := y) h.2
    have e : Int64.ofNat (valK nx a x + (2 ^ 64 - valK nx a y % 2 ^ 64)) = Int64.ofNat (valK nx a x) - Int64.ofNat (valK nx a y) := ofNat_eq (by
      simp only [Int64.toBitVec_sub, Int64.toBitVec_ofNat', BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega)
    simp only [evalX64Const, hx, hy, valK, e]
    rfl

/-- **The whole test for a displacement of the form `dispE` with the label `l` at `a`**, from the decoded instruction. -/
theorem match_disp {i : Instr} {l : Label} {a g : Nat} {k : Int64} (hi : oneMem i = true) (ha : adr l = some a) (hk : valueK nx a (dispE g k l) v = true) :
    x64InstrMatches (setDisp (dispE g k l) i) (setDisp (.int64 v) i) pc nx adr ext = true :=
  match_setDisp hi (by
    rw [eval_ofNat ha (by unfold dispE; split <;> simp [onlyL]), ofNat_eq (Nat.eq_of_beq_eq_true hk)])

/-! ## Jumps and calls -/

/-- **The jump or call matches.** -/
theorem branch_match {l : Label} {a' : Nat} {adr : Label → Option Nat} (ha : adr l = some a') {d i : Instr} (h : branch l a' d = some i) (pc nx : Nat)
    (ext : Label → Bool) : x64InstrMatches i d pc nx adr ext = true := by
  have hv : ∀ v : Int64, Nat.beq v.toUInt64.toNat a' = true → Int64.ofNat a' = v := fun v e ↦ by
    rw [← Nat.eq_of_beq_eq_true e]
    exact congrArg Int64.ofUInt64 (UInt64.ofNat_toNat (x := v.toUInt64))
  unfold branch at h
  split at h
  · next v =>
    cases e : Nat.beq v.toUInt64.toNat a' with
    | false => rw [e] at h; cases h
    | true =>
      rw [e] at h
      cases h
      unfold x64InstrMatches
      split
      · rfl
      · simp only [targetMatches, evalX64Const, ha, Option.map_some, hv v e]
        exact beq_self_eq_true v
  · next v =>
    cases e : Nat.beq v.toUInt64.toNat a' with
    | false => rw [e] at h; cases h
    | true =>
      rw [e] at h
      cases h
      unfold x64InstrMatches
      split
      · rfl
      · simp only [targetMatches, evalX64Const, ha, Option.map_some, hv v e]
        exact beq_self_eq_true v
  · cases h

theorem jcc_ok {l : Label} {c : Nat} {adr : Label → Option Nat} (ha : adr l = some c) (cc : CondCode) (pc nx : Nat) (ext : Label → Bool) :
    x64InstrMatches (.regular .W64 .W64 (.jcc cc l)) (.regular .W64 .W64 (.jcc cc (hexNat c))) pc nx adr ext = true := by
  unfold x64InstrMatches
  split
  · rfl
  · simp only [ha, beq_self_eq_true, Bool.and_true]
    cases cc <;> rfl

end

#guard_axioms match_disp
#guard_axioms dispOf_ok
#guard_axioms branch_match
#guard_axioms jcc_ok

end ProverAsm.Runtime.X64
