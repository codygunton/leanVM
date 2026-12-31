module

public import ProverAsm.Runtime.X64.Decoder.Gen.Elf
public import Bridge.Elf.Binary.DecodeX64
import ProverAsm.Heavy

/-!
# The ELF parser from its steps

`parse_of`: the parser's result from the results of its steps on the reader (`P`). `collect_of`: one table of symbols. `relO`, `symO`: the parsers of the
tables with results that are known already.
-/

namespace ProverAsm.Runtime.X64.ParseFast

open NativeRustc.Binary.Elf64

@[expose] public section

/-! ## The parser from its steps -/

def named (r : Rd) (raw : List Shdr) (s : Shdr) : List Shdr :=
  raw.map fun sh => { sh with shName := P.readCStr r s.shOffset s.shSize sh.shNameOff }

theorem forIn_ok {α : Type} {f : α → PUnit → Except String (ForInStep PUnit)} :
    ∀ {l : List α}, (∀ x ∈ l, f x ⟨⟩ = .ok (.yield ⟨⟩)) → forIn l PUnit.unit f = (.ok ⟨⟩ : Except String PUnit)
  | [], _ => rfl
  | x :: l, h => by
    rw [List.forIn_cons, h x List.mem_cons_self]
    exact forIn_ok fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- **The parser's result from its steps.** -/
theorem parse_of {bs : ByteArray} {r : Rd} (hr : Rd.of bs = r) {eh : Ehdr} {ph : List Phdr} {raw : List Shdr} {s : Shdr}
    {st ds : List Sym} {rl : List Rela} (h1 : P.parseEhdr r = .ok eh)
    (h2 : ((eh.eType == ET_EXEC || eh.eType == ET_DYN) && Nat.blt 0 eh.eShnum && Nat.ble 56 eh.ePhentsize &&
      Nat.ble (eh.ePhoff + eh.ePhnum * eh.ePhentsize) r.size && Nat.ble 64 eh.eShentsize &&
      Nat.ble (eh.eShoff + eh.eShnum * eh.eShentsize) r.size) = true)
    (h3 : P.parsePhdrsAux r eh.ePhoff eh.ePhentsize eh.ePhnum 0 [] = .ok ph)
    (h4 : P.parseShdrsAux r eh.eShoff eh.eShentsize eh.eShnum 0 [] = .ok raw) (h5 : raw[eh.eShstrndx]? = some s)
    (h6 : P.collectSymtab r (named r raw s) = .ok st) (h7 : P.parseDynamic r eh ph (named r raw s) = .ok (ds, rl))
    (h8 : rl.all (fun x => (relaWidth eh.eMachine ds x).isSome) = true) :
    NativeRustc.Binary.Elf64.parse bs = .ok ⟨bs, eh, ph, named r raw s, st, ds, rl⟩ := by
  subst hr
  unfold named at *
  simp only [← P.parseEhdr_eq, ← P.parsePhdrsAux_eq, ← P.parseShdrsAux_eq, ← P.readCStr_eq, ← P.collectSymtab_eq,
    ← P.parseDynamic_eq] at h1 h3 h4 h6 h7 ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, beq_iff_eq] at h2
  obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := h2
  have a4 : eh.ePhoff + eh.ePhnum * eh.ePhentsize ≤ bs.size := a4
  have a6 : eh.eShoff + eh.eShnum * eh.eShentsize ≤ bs.size := a6
  have c1 : (eh.eType != ET_EXEC && eh.eType != ET_DYN) = false := by
    rcases a1 with e | e <;> rw [e] <;> decide
  have c2 : (decide (eh.ePhnum > 0) && decide (eh.ePhentsize < 56)) = false := by
    rw [show decide (eh.ePhentsize < 56) = false from decide_eq_false (by omega), Bool.and_false]
  have c3 : (eh.eShnum == 0) = false := by simpa using (by omega : eh.eShnum ≠ 0)
  have a4' : ¬ eh.ePhoff + eh.ePhnum * eh.ePhentsize > bs.size := by omega
  have a5' : ¬ eh.eShentsize < 64 := by omega
  have a6' : ¬ eh.eShoff + eh.eShnum * eh.eShentsize > bs.size := by omega
  have h8' : ∀ x ∈ rl, (relaWidth eh.eMachine ds x).isNone = false := fun x hx => by
    have := List.all_eq_true.mp h8 x hx
    cases e : relaWidth eh.eMachine ds x with
    | none => rw [e] at this; cases this
    | some _ => rfl
  unfold NativeRustc.Binary.Elf64.parse
  simp only [h1, bind, Except.bind, c1, c2, c3, a4', a5', a6', h3, h4, h5, Bool.false_eq_true, ite_false, pure,
    Except.pure, h6, h7]
  rw [forIn_ok]
  intro x hx
  simp only [h8' x hx, Bool.false_eq_true, ite_false]

abbrev ESym := NativeRustc.Binary.Elf64.Sym

theorem skip_syms {f : List ESym → Shdr → Except String (List ESym)}
    (hf : ∀ acc s, (s.shType != SHT_SYMTAB) = true → f acc s = .ok acc) : ∀ {l : List Shdr} {acc : List ESym},
      (l.all fun s => s.shType != SHT_SYMTAB) = true → l.foldlM f acc = .ok acc
  | [], _, _ => rfl
  | s :: l, acc, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [List.foldlM_cons, hf acc s h.1]
    exact skip_syms hf h.2

theorem one_syms {f : List ESym → Shdr → Except String (List ESym)}
    (hf : ∀ acc s, (s.shType != SHT_SYMTAB) = true → f acc s = .ok acc) {l1 l2 : List Shdr} {sec : Shdr} {st : List ESym}
    (h1 : (l1.all fun s => s.shType != SHT_SYMTAB) = true) (h2 : (l2.all fun s => s.shType != SHT_SYMTAB) = true)
    (hs : f [] sec = .ok st) : (l1 ++ sec :: l2).foldlM f [] = .ok st := by
  rw [List.foldlM_append, skip_syms hf h1]
  change List.foldlM f [] (sec :: l2) = _
  rw [List.foldlM_cons, hs]
  exact skip_syms hf h2

/-- One `.symtab` section, `sec`, with the strings of `str`. -/
theorem collect_of {bs : ByteArray} {l1 l2 : List Shdr} {sec str : Shdr} {st : List ESym}
    (h1 : (l1.all fun s => s.shType != SHT_SYMTAB) = true) (h2 : (l2.all fun s => s.shType != SHT_SYMTAB) = true)
    (h3 : (sec.shType != SHT_SYMTAB) = false) (h4 : (l1 ++ sec :: l2)[sec.shLink]? = some str)
    (h5 : sec.shOffset + sec.shSize ≤ bs.size) (h6 : str.shOffset + str.shSize ≤ bs.size)
    (h7 : parseSymsAux bs sec.shOffset str.shOffset str.shSize (sec.shSize / 24) 0 [] = .ok st) :
    collectSymtab bs (l1 ++ sec :: l2) = .ok st := by
  unfold collectSymtab
  refine one_syms (fun acc s h => ?_) h1 h2 ?_
  · simp only [h, ite_true]
    rfl
  · simp only [h3, h4, h7, Bool.false_eq_true, ite_false, Nat.not_lt.mpr h5, Nat.not_lt.mpr h6, bind, Except.bind,
      pure, Except.pure, List.nil_append]

def okEq {α : Type} [DecidableEq α] (x : Except String α) (v : α) : Bool :=
  match x with
  | .ok a => decide (a = v)
  | .error _ => false

theorem okEq_eq {α : Type} [DecidableEq α] {x : Except String α} {v : α} (h : okEq x v = true) : x = .ok v := by
  cases x with
  | ok a => exact congrArg _ (of_decide_eq_true h)
  | error _ => cases h

/-! ## The dynamic section, with the tables left open -/

export P (dynW dynW_eq)

theorem and_split {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := Bool.and_eq_true_iff.mp h

/-- The parser of relocation tables, with the results `rD`, `rP` of the two tables put in. -/
def relO (r : Rd) (oD nD oP nP : Nat) (rD rP : List Rela) (o n i : Nat) (acc : List Rela) : Except String (List Rela) :=
  match Nat.beq i 0 && acc.isEmpty with
  | false => P.parseRelasAux r o n i acc
  | true =>
    match Nat.beq o oD && Nat.beq n nD with
    | true => .ok rD
    | false =>
      match Nat.beq o oP && Nat.beq n nP with
      | true => .ok rP
      | false => P.parseRelasAux r o n i acc

theorem relO_eq {r : Rd} {oD nD oP nP : Nat} {rD rP : List Rela} (hD : P.parseRelasAux r oD nD 0 [] = .ok rD)
    (hP : P.parseRelasAux r oP nP 0 [] = .ok rP) : relO r oD nD oP nP rD rP = P.parseRelasAux r := by
  funext o n i acc
  unfold relO
  split
  · rfl
  · rename_i h
    obtain ⟨h1, h2⟩ := and_split h
    rw [Nat.eq_of_beq_eq_true h1, List.isEmpty_iff.mp h2]
    split
    · rename_i h
      obtain ⟨h1, h2⟩ := and_split h
      rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2]
      exact hD.symm
    · split
      · rename_i h
        obtain ⟨h1, h2⟩ := and_split h
        rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2]
        exact hP.symm
      · rfl

/-- The parser of symbol tables, with the result `ds` of one table put in. -/
def symO (r : Rd) (oY sO sS nY : Nat) (ds : List NativeRustc.Binary.Elf64.Sym) (o s z n i : Nat) (acc : List NativeRustc.Binary.Elf64.Sym) :
    Except String (List NativeRustc.Binary.Elf64.Sym) :=
  match Nat.beq i 0 && acc.isEmpty && Nat.beq o oY && Nat.beq s sO && Nat.beq z sS && Nat.beq n nY with
  | true => .ok ds
  | false => P.parseSymsAux r o s z n i acc

theorem symO_eq {r : Rd} {oY sO sS nY : Nat} {ds : List NativeRustc.Binary.Elf64.Sym} (h : P.parseSymsAux r oY sO sS nY 0 [] = .ok ds) :
    symO r oY sO sS nY ds = P.parseSymsAux r := by
  funext o s z n i acc
  unfold symO
  split
  · rename_i hc
    obtain ⟨hc, h6⟩ := and_split hc
    obtain ⟨hc, h5⟩ := and_split hc
    obtain ⟨hc, h4⟩ := and_split hc
    obtain ⟨hc, h3⟩ := and_split hc
    obtain ⟨h1, h2⟩ := and_split hc
    rw [Nat.eq_of_beq_eq_true h1, List.isEmpty_iff.mp h2, Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5,
      Nat.eq_of_beq_eq_true h6]
    exact h.symm
  · rfl

/-! ## The dynamic entries -/

theorem entries_of {f : File} {ph : Phdr} {es : List (UInt64 × UInt64)}
    (h1 : f.phdrs.find? (·.pType == PT_DYNAMIC) = some ph)
    (h2 : parseDynEntriesAux f.bytes ph.pOffset (ph.pFilesz / 16) 0 [] = .ok es) : f.dynEntries = some es := by
  unfold File.dynEntries
  rw [h1]
  dsimp only
  rw [h2]

theorem now_of {f : File} {es : List (UInt64 × UInt64)} (h : f.dynEntries = some es) :
    f.bindsNow = es.any fun (tag, val) => tag == DT_BIND_NOW || (tag == DT_FLAGS && (val &&& DF_BIND_NOW) != 0) ||
      (tag == DT_FLAGS_1 && (val &&& DF_1_NOW) != 0) := by
  unfold File.bindsNow
  rw [h]

end

#guard_axioms parse_of
#guard_axioms collect_of
#guard_axioms relO_eq
#guard_axioms symO_eq

end ProverAsm.Runtime.X64.ParseFast
