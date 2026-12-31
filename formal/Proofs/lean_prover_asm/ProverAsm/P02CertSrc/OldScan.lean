module

public import ProverAsm.P02CertSrc.OldGot
public import ProverAsm.P02CertSrc.DecodeMono
import ProverAsm.Heavy

/-!
# One instruction of the old search

The old search (`scanX64Func`) decodes a function, and at each instruction it records import slots and addresses of tables. `scan_instr` gives this step with the recorded pairs as two lists, `slotRefs` and `dataRefs`.
`same_mems`: what the verifier's comparison of an instruction (`x64InstrMatches`) accepts, it accepts operand by operand, and the search looks at each such operand of the pinned instruction.
-/

namespace ProverAsm.P02CertSrc

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime.X64

@[expose] public section

/-- The memory operands of two operands, side by side. -/
def rmPair {w w' : Width} : RegOrMem w → RegOrMem w' → List (AddrExpr × AddrExpr)
  | .mem a, .mem b => [(a, b)]
  | _, _ => []

def opPair {w w' : Width} : Operand w → Operand w' → List (AddrExpr × AddrExpr)
  | .regOrMem a, .regOrMem b => rmPair a b
  | _, _ => []

/-- The memory operands in which the old search looks for an import slot: of `e`, the pinned instruction, and `d`, the decoded one, side by side. -/
def slotPairs : Instr → Instr → List (AddrExpr × AddrExpr)
  | .regular _ _ (.call (.mem a1)), .regular _ _ (.call (.mem a2))
  | .regular _ _ (.jmp (.mem a1)), .regular _ _ (.jmp (.mem a2)) => [(a1, a2)]
  | .regular _ _ (.mov o1 o2), .regular _ _ (.mov d1 d2)
  | .regular _ _ (.add o1 o2), .regular _ _ (.add d1 d2)
  | .regular _ _ (.sub o1 o2), .regular _ _ (.sub d1 d2)
  | .regular _ _ (.xor o1 o2), .regular _ _ (.xor d1 d2)
  | .regular _ _ (.or o1 o2), .regular _ _ (.or d1 d2)
  | .regular _ _ (.and o1 o2), .regular _ _ (.and d1 d2)
  | .regular _ _ (.cmp o1 o2), .regular _ _ (.cmp d1 d2) => opPair o2 d2 ++ rmPair o1 d1
  | _, _ => []

/-- The same, in which it looks for the address of a table or a static. -/
def dataPairs : Instr → Instr → List (AddrExpr × AddrExpr)
  | .regular _ _ (.lea _ a1), .regular _ _ (.lea _ a2) => [(a1, a2)]
  | .regular _ _ (.mov o1 o2), .regular _ _ (.mov d1 d2)
  | .regular _ _ (.add o1 o2), .regular _ _ (.add d1 d2)
  | .regular _ _ (.sub o1 o2), .regular _ _ (.sub d1 d2)
  | .regular _ _ (.xor o1 o2), .regular _ _ (.xor d1 d2)
  | .regular _ _ (.or o1 o2), .regular _ _ (.or d1 d2)
  | .regular _ _ (.and o1 o2), .regular _ _ (.and d1 d2)
  | .regular _ _ (.cmp o1 o2), .regular _ _ (.cmp d1 d2) => opPair o2 d2 ++ rmPair o1 d1
  | .regular _ _ (.movzx _ o2), .regular _ _ (.movzx _ d2)
  | .regular _ _ (.movsx _ o2), .regular _ _ (.movsx _ d2) => rmPair o2 d2
  | .avx _ _ op1, .avx _ _ op2 => ((OldElf.avxMemOperands op1).zip (OldElf.avxMemOperands op2)).reverse
  | _, _ => []

/-- The import slots and the addresses that the old search reads off one instruction; `np` is the address after it. -/
def slotRefs (np : Nat) (e d : Instr) : List (Label × Nat) := (slotPairs e d).filterMap fun p ↦ extractGotAddrRef np p.1 p.2
def dataRefs (np : Nat) (e d : Instr) : List (Label × Nat) := (dataPairs e d).filterMap fun p ↦ extractRipAddrRef np p.1 p.2

end

public section

variable {f : File} {va : Nat} {s : ByteArray}

private theorem rm_lists {w w' : Width} (np : Nat) (a : RegOrMem w) (b : RegOrMem w') :
    (rmPair a b).filterMap (fun p ↦ extractGotAddrRef np p.1 p.2) = (extractRmRefs np a b).1.toList ∧ (rmPair a b).filterMap (fun p ↦ extractRipAddrRef np p.1 p.2) = (extractRmRefs np a b).2.toList := by
  cases a <;> cases b <;> simp only [extractRmRefs, rmPair, List.filterMap_nil, List.filterMap_cons, Option.toList_none, and_self]
  constructor
  · cases extractGotAddrRef np _ _ <;> rfl
  · cases extractRipAddrRef np _ _ <;> rfl

private theorem op_lists {w w' : Width} (np : Nat) (a : Operand w) (b : Operand w') :
    (opPair a b).filterMap (fun p ↦ extractGotAddrRef np p.1 p.2) = (extractOpRefs np a b).1.toList ∧ (opPair a b).filterMap (fun p ↦ extractRipAddrRef np p.1 p.2) = (extractOpRefs np a b).2.toList := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | exact rm_lists np _ _

/-- **One instruction of the search**: the sizes, the slots and the addresses grow by those of `slotRefs` and `dataRefs`; nothing is said of the calls. -/
theorem scan_instr {off len : Nat} {e d : Instr} {ds : _root_.Program} (hr : OldElf.x64RelaxedTlsSize? s off e ds = none) (hd : decodeX64Instr s off (va + off) = .ok (d, len))
    (hl : len ≠ 0) (sz : List Nat) (cs : List (String × Nat)) (gs rs : List (Label × Nat)) :
    ∃ cs', OldElf.scanX64Func.go f va s off sz cs gs rs (.instr e :: ds) =
      OldElf.scanX64Func.go f va s (off + len) (len :: sz) cs' (slotRefs (va + off + len) e d ++ gs) (dataRefs (va + off + len) e d ++ rs) ds := by
  rw [OldElf.scanX64Func.go]
  simp only [hr, hd, bind, Except.bind, beq_eq_false_iff_ne.mpr hl, Bool.false_eq_true, ite_false]
  split
  case h_1 => exact ⟨_, rfl⟩
  case h_2 => exact ⟨_, rfl⟩
  case h_3 a1 _ _ a2 =>
    simp only [slotRefs, dataRefs, slotPairs, dataPairs, List.filterMap_cons, List.filterMap_nil]
    cases extractGotAddrRef (va + off + len) a1 a2 with
    | none => exact ⟨_, rfl⟩
    | some p => cases h : f.resolveGotSlot p.2 <;> simp only [h] <;> exact ⟨_, rfl⟩
  case h_4 a1 _ _ a2 =>
    simp only [slotRefs, dataRefs, slotPairs, dataPairs, List.filterMap_cons, List.filterMap_nil]
    cases extractGotAddrRef (va + off + len) a1 a2 with
    | none => exact ⟨_, rfl⟩
    | some p => cases h : f.resolveGotSlot p.2 <;> simp only [h] <;> exact ⟨_, rfl⟩
  case h_5 a1 _ _ _ a2 =>
    simp only [slotRefs, dataRefs, slotPairs, dataPairs, List.filterMap_cons, List.filterMap_nil]
    cases extractRipAddrRef (va + off + len) a1 a2 <;> exact ⟨_, rfl⟩
  case h_6 o1 o2 _ _ d1 d2 =>
    simp only [slotRefs, dataRefs, slotPairs, dataPairs, List.filterMap_append, rm_lists, op_lists]
    generalize extractRmRefs (va + off + len) o1 d1 = x
    generalize extractOpRefs (va + off + len) o2 d2 = y
    obtain ⟨_ | ⟨t1, v1⟩, _ | r1⟩ := x <;> obtain ⟨_ | ⟨t2, v2⟩, _ | r2⟩ := y <;> dsimp only <;> (try cases f.resolveGotSlot v1) <;> (try cases f.resolveGotSlot v2) <;> exact ⟨_, rfl⟩
  case h_7 o1 o2 _ _ d1 d2 =>
    simp only [slotRefs, dataRefs, slotPairs, dataPairs, List.filterMap_append, rm_lists, op_lists]
    generalize extractRmRefs (va + off + len) o1 d1 = x
    generalize extractOpRefs (va + off + len) o2 d2 = y
    obtain ⟨_ | ⟨t1, v1⟩, _ | r1⟩ := x <;> obtain ⟨_ | ⟨t2, v2⟩, _ | r2⟩ := y <;> dsimp only <;> (try cases f.resolveGotSlot v1) <;> (try cases f.resolveGotSlot v2) <;> exact ⟨_, rfl⟩
  case h_8 o1 o2 _ _ d1 d2 =>
    simp only [slotRefs, dataRefs, slotPairs, dataPairs, List.filterMap_append, rm_lists, op_lists]
    generalize extractRmRefs (va + off + len) o1 d1 = x
    generalize extractOpRefs (va + off + len) o2 d2 = y
    obtain ⟨_ | ⟨t1, v1⟩, _ | r1⟩ := x <;> obtain ⟨_ | ⟨t2, v2⟩, _ | r2⟩ := y <;> dsimp only <;> (try cases f.resolveGotSlot v1) <;> (try cases f.resolveGotSlot v2) <;> exact ⟨_, rfl⟩
  case h_9 o1 o2 _ _ d1 d2 =>
    simp only [slotRefs, dataRefs, slotPairs, dataPairs, List.filterMap_append, rm_lists, op_lists]
    generalize extractRmRefs (va + off + len) o1 d1 = x
    generalize extractOpRefs (va + off + len) o2 d2 = y
    obtain ⟨_ | ⟨t1, v1⟩, _ | r1⟩ := x <;> obtain ⟨_ | ⟨t2, v2⟩, _ | r2⟩ := y <;> dsimp only <;> (try cases f.resolveGotSlot v1) <;> (try cases f.resolveGotSlot v2) <;> exact ⟨_, rfl⟩
  case h_10 o1 o2 _ _ d1 d2 =>
    simp only [slotRefs, dataRefs, slotPairs, dataPairs, List.filterMap_append, rm_lists, op_lists]
    generalize extractRmRefs (va + off + len) o1 d1 = x
    generalize extractOpRefs (va + off + len) o2 d2 = y
    obtain ⟨_ | ⟨t1, v1⟩, _ | r1⟩ := x <;> obtain ⟨_ | ⟨t2, v2⟩, _ | r2⟩ := y <;> dsimp only <;> (try cases f.resolveGotSlot v1) <;> (try cases f.resolveGotSlot v2) <;> exact ⟨_, rfl⟩
  case h_11 o1 o2 _ _ d1 d2 =>
    simp only [slotRefs, dataRefs, slotPairs, dataPairs, List.filterMap_append, rm_lists, op_lists]
    generalize extractRmRefs (va + off + len) o1 d1 = x
    generalize extractOpRefs (va + off + len) o2 d2 = y
    obtain ⟨_ | ⟨t1, v1⟩, _ | r1⟩ := x <;> obtain ⟨_ | ⟨t2, v2⟩, _ | r2⟩ := y <;> dsimp only <;> (try cases f.resolveGotSlot v1) <;> (try cases f.resolveGotSlot v2) <;> exact ⟨_, rfl⟩
  case h_12 o1 o2 _ _ d1 d2 =>
    simp only [slotRefs, dataRefs, slotPairs, dataPairs, List.filterMap_append, rm_lists, op_lists]
    generalize extractRmRefs (va + off + len) o1 d1 = x
    generalize extractOpRefs (va + off + len) o2 d2 = y
    obtain ⟨_ | ⟨t1, v1⟩, _ | r1⟩ := x <;> obtain ⟨_ | ⟨t2, v2⟩, _ | r2⟩ := y <;> dsimp only <;> (try cases f.resolveGotSlot v1) <;> (try cases f.resolveGotSlot v2) <;> exact ⟨_, rfl⟩
  case h_13 o2 _ _ _ _ d2 =>
    simp only [slotRefs, dataRefs, slotPairs, dataPairs, List.filterMap_nil, rm_lists]
    generalize extractRmRefs (va + off + len) o2 d2 = x
    obtain ⟨_ | ⟨t1, v1⟩, _ | r1⟩ := x <;> exact ⟨_, rfl⟩
  case h_14 o2 _ _ _ _ d2 =>
    simp only [slotRefs, dataRefs, slotPairs, dataPairs, List.filterMap_nil, rm_lists]
    generalize extractRmRefs (va + off + len) o2 d2 = x
    obtain ⟨_ | ⟨t1, v1⟩, _ | r1⟩ := x <;> exact ⟨_, rfl⟩
  case h_15 _ _ op1 _ _ op2 =>
    simp only [slotRefs, dataRefs, slotPairs, dataPairs, List.filterMap_nil, List.nil_append]
    clear hr hd
    refine ⟨cs, ?_⟩
    generalize (OldElf.avxMemOperands op1).zip (OldElf.avxMemOperands op2) = l
    induction l generalizing rs with
    | nil => rfl
    | cons x l ih =>
      rw [List.forIn_cons, List.reverse_cons, List.filterMap_append, List.append_assoc]
      cases h : extractRipAddrRef (va + off + len) x.1 x.2 with
      | none => simpa only [h, List.filterMap_cons, List.filterMap_nil, List.nil_append] using! ih rs
      | some y => simpa only [h, List.filterMap_cons, List.filterMap_nil, List.nil_append] using! ih (y :: rs)
  case h_16 =>
    have h1 : slotPairs e d = [] := by
      unfold slotPairs
      split <;> first | rfl | (exfalso; solve_by_elim)
    have h2 : dataPairs e d = [] := by
      unfold dataPairs
      split <;> first | rfl | (exfalso; solve_by_elim)
    rw [slotRefs, dataRefs, h1, h2]
    exact ⟨_, rfl⟩

/-! ## The operands of a matched instruction -/

/-- The pinned operand `a` and the decoded operand `b` match, as the verifier compares them, or are the same. -/
@[expose] def SameMem (pc np : Nat) (adr : Label → Option Nat) (a b : AddrExpr) : Prop := a = b ∨ addrMatches pc np adr (fun _ ↦ false) a b = true

set_option linter.unusedTactic false in
theorem mems_map {w : AvxWidth} (g : AddrExpr → AddrExpr) (o : AvxOperation w) :
    OldElf.avxMemOperands (Id.run (avxMapMem (fun a ↦ pure (g a)) o)) = (OldElf.avxMemOperands o).map g := by
  cases o <;> first
    | rfl
    | (rename_i a b; cases a <;> cases b <;> rfl)
    | (rename_i a b c; cases a <;> cases b <;> cases c <;> rfl)
    | (rename_i a b _; cases a <;> cases b <;> rfl)
    | (rename_i a b c _; cases a <;> cases b <;> cases c <;> rfl)

private theorem zip_same (l : List AddrExpr) : ∀ p ∈ l.zip l, p.1 = p.2 := by
  induction l with
  | nil => exact fun _ h ↦ by cases h
  | cons a l ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rfl
    · exact ih p hp

theorem avx_mems {w : AvxWidth} {pc np : Nat} {adr : Label → Option Nat} {o1 o2 : AvxOperation w} (h : avxOpMatches pc np adr (fun _ ↦ false) o1 o2 = true) :
    (∀ p ∈ (OldElf.avxMemOperands o1).zip (OldElf.avxMemOperands o2), SameMem pc np adr p.1 p.2) ∧ (OldElf.avxMemOperands o1).length = (OldElf.avxMemOperands o2).length := by
  have same : o1 = o2 → (∀ p ∈ (OldElf.avxMemOperands o1).zip (OldElf.avxMemOperands o2), SameMem pc np adr p.1 p.2) ∧ (OldElf.avxMemOperands o1).length = (OldElf.avxMemOperands o2).length := by
    rintro rfl
    exact ⟨fun p hp ↦ .inl (zip_same _ p hp), rfl⟩
  unfold avxOpMatches at h
  dsimp only at h
  split at h
  · next a2 e =>
    have e' : OldElf.avxMemOperands o2 = [a2] := e
    have h := congrArg OldElf.avxMemOperands (beq_iff_eq.mp h)
    rw [mems_map (fun a1 ↦ if addrMatches pc np adr (fun _ ↦ false) a1 a2 then a2 else a1), e'] at h
    rw [e']
    obtain ⟨a1, e1, h1⟩ := List.map_eq_singleton_iff.mp h
    rw [e1]
    refine ⟨fun p hp ↦ ?_, rfl⟩
    obtain rfl := List.mem_singleton.mp hp
    split at h1
    · next hm => exact .inr hm
    · exact .inl h1
  · exact same (beq_iff_eq.mp h)

/-- The memory operands of the pinned instruction in which the search looks for a slot, and those for a table. -/
@[expose] def rmMem {w : Width} : RegOrMem w → List AddrExpr
  | .mem a => [a]
  | _ => []

@[expose] def opMem {w : Width} : Operand w → List AddrExpr
  | .regOrMem a => rmMem a
  | _ => []

@[expose] def slotMems : Instr → List AddrExpr
  | .regular _ _ (.call (.mem a)) | .regular _ _ (.jmp (.mem a)) => [a]
  | .regular _ _ (.mov o1 o2) | .regular _ _ (.add o1 o2) | .regular _ _ (.sub o1 o2) | .regular _ _ (.xor o1 o2) | .regular _ _ (.or o1 o2) | .regular _ _ (.and o1 o2)
  | .regular _ _ (.cmp o1 o2) => opMem o2 ++ rmMem o1
  | _ => []

@[expose] def dataMems : Instr → List AddrExpr
  | .regular _ _ (.lea _ a) => [a]
  | .regular _ _ (.mov o1 o2) | .regular _ _ (.add o1 o2) | .regular _ _ (.sub o1 o2) | .regular _ _ (.xor o1 o2) | .regular _ _ (.or o1 o2) | .regular _ _ (.and o1 o2)
  | .regular _ _ (.cmp o1 o2) => opMem o2 ++ rmMem o1
  | .regular _ _ (.movzx _ o) | .regular _ _ (.movsx _ o) => rmMem o
  | .avx _ _ o => (OldElf.avxMemOperands o).reverse
  | _ => []

/-- The pairs `l` are the pinned operands `m` with their partners. -/
@[expose] def Paired (pc np : Nat) (adr : Label → Option Nat) (l : List (AddrExpr × AddrExpr)) (m : List AddrExpr) : Prop :=
  (∀ p ∈ l, SameMem pc np adr p.1 p.2) ∧ l.map (·.1) = m

section
variable {pc np : Nat} {adr : Label → Option Nat}

theorem Paired.nil : Paired pc np adr [] [] := ⟨fun _ h ↦ absurd h List.not_mem_nil, rfl⟩

theorem Paired.one {a b : AddrExpr} (h : SameMem pc np adr a b) : Paired pc np adr [(a, b)] [a] :=
  ⟨fun p hp ↦ by obtain rfl := List.mem_singleton.mp hp; exact h, rfl⟩

theorem Paired.append {l l' : List (AddrExpr × AddrExpr)} {m m' : List AddrExpr} (h : Paired pc np adr l m) (h' : Paired pc np adr l' m') : Paired pc np adr (l ++ l') (m ++ m') :=
  ⟨fun p hp ↦ (List.mem_append.mp hp).elim (h.1 p) (h'.1 p), by rw [List.map_append, h.2, h'.2]⟩

theorem rm_refl {w : Width} (a : RegOrMem w) : Paired pc np adr (rmPair a a) (rmMem a) := by
  cases a with
  | reg r => exact .nil
  | mem a => exact .one (.inl rfl)

theorem op_refl {w : Width} (a : Operand w) : Paired pc np adr (opPair a a) (opMem a) := by
  cases a with
  | regOrMem a => exact rm_refl a
  | imm v => exact .nil

theorem rm_paired {w : Width} {a b : RegOrMem w} (h : rmMatches pc np adr (fun _ ↦ false) a b = true) : Paired pc np adr (rmPair a b) (rmMem a) := by
  cases a <;> cases b <;> first | exact .nil | exact .one (.inr h) | cases h

theorem op_paired {w : Width} {a b : Operand w} (h : opMatches pc np adr (fun _ ↦ false) a b = true) : Paired pc np adr (opPair a b) (opMem a) := by
  cases a <;> cases b <;> first | exact .nil | exact rm_paired h | cases h

theorem two_paired {w : Width} {a b : RegOrMem w} {c d : Operand w} (h : (rmMatches pc np adr (fun _ ↦ false) a b && opMatches pc np adr (fun _ ↦ false) c d) = true) :
    Paired pc np adr (opPair c d ++ rmPair a b) (opMem c ++ rmMem a) :=
  (op_paired (Bool.and_eq_true_iff.mp h).2).append (rm_paired (Bool.and_eq_true_iff.mp h).1)

theorem avx_paired {w : AvxWidth} {o1 o2 : AvxOperation w} (h : avxOpMatches pc np adr (fun _ ↦ false) o1 o2 = true) :
    Paired pc np adr ((OldElf.avxMemOperands o1).zip (OldElf.avxMemOperands o2)).reverse (OldElf.avxMemOperands o1).reverse := by
  obtain ⟨h1, h2⟩ := avx_mems h
  exact ⟨fun p hp ↦ h1 p (List.mem_reverse.mp hp), by rw [List.map_reverse, List.map_fst_zip (Nat.le_of_eq h2)]⟩

private theorem mems_refl (e : Instr) : Paired pc np adr (slotPairs e e) (slotMems e) ∧ Paired pc np adr (dataPairs e e) (dataMems e) := by
  rcases e with ⟨aw, w, o⟩ | ⟨aw, w, o⟩
  · cases o <;> first
      | exact ⟨.nil, .nil⟩
      | exact ⟨(op_refl _).append (rm_refl _), (op_refl _).append (rm_refl _)⟩
      | exact ⟨.nil, .one (.inl rfl)⟩
      | exact ⟨.nil, rm_refl _⟩
      | (rename_i t; cases t <;> first | exact ⟨.nil, .nil⟩ | exact ⟨.one (.inl rfl), .nil⟩)
  · refine ⟨.nil, ?_, ?_⟩
    · exact fun p hp ↦ .inl (zip_same _ p (List.mem_reverse.mp hp))
    · show List.map _ (List.zip _ _).reverse = (OldElf.avxMemOperands o).reverse
      rw [List.map_reverse, List.map_fst_zip (Nat.le_refl _)]

set_option maxHeartbeats 2000000 in
/-- **The operands that the search compares are those that the verifier has compared**, and it looks at each one of the pinned instruction. -/
theorem same_mems {e d : Instr} (h : x64InstrMatches e d pc np adr = true) :
    Paired pc np adr (slotPairs e d) (slotMems e) ∧ Paired pc np adr (dataPairs e d) (dataMems e) := by
  unfold x64InstrMatches at h
  split at h
  · next he =>
    obtain rfl := beq_iff_eq.mp he
    exact mems_refl e
  · split at h
    · split at h
      · cases h
      · split at h
        · next hw =>
          subst hw
          rename_i op1 _ _ op2 hq
          clear hq
          cases op1 <;> cases op2 <;> try first
            | exact absurd h Bool.false_ne_true
            | exact ⟨.nil, .nil⟩
            | exact ⟨two_paired h, two_paired h⟩
            | exact ⟨.nil, .one (.inr (Bool.and_eq_true_iff.mp h).2)⟩
          case movsx.movsx | movzx.movzx =>
            dsimp only at h
            split at h
            · next hu =>
              subst hu
              exact ⟨.nil, rm_paired (Bool.and_eq_true_iff.mp h).2⟩
            · cases h
          case jmp.jmp t1 t2 | call.call t1 t2 =>
            cases t1 <;> cases t2 <;> first
              | exact ⟨.one (.inr h), .nil⟩
              | exact ⟨.nil, .nil⟩
              | exact absurd h Bool.false_ne_true
        · cases h
    · obtain ⟨-, h⟩ := Bool.and_eq_true_iff.mp h
      split at h
      · next hw =>
        subst hw
        exact ⟨.nil, avx_paired h⟩
      · cases h
    · cases h

private theorem rmPair_snd {w w' : Width} (a : RegOrMem w) (b : RegOrMem w') : ∀ p ∈ rmPair a b, p.2 ∈ rmMem b := by
  cases a <;> cases b <;> first
    | exact fun _ h ↦ absurd h List.not_mem_nil
    | (intro p hp; obtain rfl := List.mem_singleton.mp hp; exact List.mem_singleton.mpr rfl)

private theorem opPair_snd {w w' : Width} (a : Operand w) (b : Operand w') : ∀ p ∈ opPair a b, p.2 ∈ opMem b := by
  cases a <;> cases b <;> first
    | exact fun _ h ↦ absurd h List.not_mem_nil
    | exact rmPair_snd _ _

private theorem two_snd {w w' : Width} (a : RegOrMem w) (b : RegOrMem w') (c : Operand w) (d : Operand w') : ∀ p ∈ opPair c d ++ rmPair a b, p.2 ∈ opMem d ++ rmMem b :=
  fun p hp ↦ List.mem_append.mpr ((List.mem_append.mp hp).imp (opPair_snd c d p) (rmPair_snd a b p))

/-- The partner of each pinned operand is an operand of the decoded instruction. -/
theorem slotPairs_snd (e d : Instr) : ∀ p ∈ slotPairs e d, p.2 ∈ slotMems d := by
  unfold slotPairs
  split <;> first
    | exact two_snd _ _ _ _
    | (intro p hp; obtain rfl := List.mem_singleton.mp hp; exact List.mem_singleton.mpr rfl)
    | exact fun _ h ↦ absurd h List.not_mem_nil

theorem dataPairs_snd (e d : Instr) : ∀ p ∈ dataPairs e d, p.2 ∈ dataMems d := by
  unfold dataPairs
  split <;> first
    | exact two_snd _ _ _ _
    | exact rmPair_snd _ _
    | (intro p hp; obtain rfl := List.mem_singleton.mp hp; exact List.mem_singleton.mpr rfl)
    | exact fun p hp ↦ List.mem_reverse.mpr (List.of_mem_zip (List.mem_reverse.mp hp)).2
    | exact fun _ h ↦ absurd h List.not_mem_nil

/-! ## The address that the search computes -/

/-- An operand relative to RIP is a label with an addend, less the address after the instruction, as the compiler writes it. The addend is from `-4096` to `2 ^ 32`. -/
@[expose] def ripForm (a : AddrExpr) : Bool :=
  match a.base with
  | some .rip => match a.disp with
    | .sub (.label _) .after_current_instruction => true
    | .sub (.add (.label _) (.int64 c)) .after_current_instruction => Nat.blt c.toBitVec.toNat (2 ^ 32)
    | .sub (.sub (.label _) (.int64 c)) .after_current_instruction => Nat.ble c.toBitVec.toNat 4096
    | _ => false
  | _ => true

/-- The label of an operand relative to RIP. -/
@[expose] def ripLabel (a : AddrExpr) : Option Label :=
  match a.base with
  | some .rip => match a.disp with
    | .sub (.label l) .after_current_instruction => some l
    | .sub (.add (.label l) (.int64 _)) .after_current_instruction => some l
    | .sub (.sub (.label l) (.int64 _)) .after_current_instruction => some l
    | _ => none
  | _ => none

theorem rip_addr {np a c : Nat} (hc : c < 2 ^ 32) (ha : a < 2 ^ 62) : (Int64.ofNat np + (Int64.ofNat a + Int64.ofNat c - Int64.ofNat np)).toBitVec.toNat = a + c := by
  have : Int64.ofNat np + (Int64.ofNat a + Int64.ofNat c - Int64.ofNat np) = Int64.ofNat (a + c) := by
    apply Int64.toBitVec_inj.mp
    rw [Int64.toBitVec_add, Int64.toBitVec_sub, Int64.toBitVec_add]
    simp only [Int64.toBitVec_ofNat']
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [this, Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
  omega

theorem rip_addr_sub {np a c : Nat} (hc : c ≤ a) (ha : a < 2 ^ 62) : (Int64.ofNat np + (Int64.ofNat a - Int64.ofNat c - Int64.ofNat np)).toBitVec.toNat = a - c := by
  have : Int64.ofNat np + (Int64.ofNat a - Int64.ofNat c - Int64.ofNat np) = Int64.ofNat (a - c) := by
    apply Int64.toBitVec_inj.mp
    rw [Int64.toBitVec_add, Int64.toBitVec_sub, Int64.toBitVec_sub]
    simp only [Int64.toBitVec_ofNat']
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [this, Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
  omega

end

end

#guard_axioms scan_instr
#guard_axioms same_mems
#guard_axioms rip_addr

end ProverAsm.P02CertSrc
