import ProverAsm.Wave0.Cert.Fn
import ProverAsm.Wave0.Cert.Link

/-!
# The ELF parser on the literals

`parse_of`: `parse bs = .ok ⟨bs, …⟩` from the results of its steps, each of them on the reader. The steps are the
section headers, `.symtab`, and the dynamic section, so each can be a certificate of its own.
-/

namespace Wave0.Cert

open NativeRustc.Binary.Elf64

#reader_copy parseEhdr
#reader_copy parsePhdrsAux
#reader_copy parseShdrsAux
#reader_copy readCStr
#reader_copy collectSymtab
#reader_copy parseDynamic

namespace P
export R.NativeRustc.Binary.Elf64 (parseEhdr parsePhdrsAux parseShdrsAux readCStr collectSymtab parseDynamic
  parseSymsAux parseEhdr_eq parsePhdrsAux_eq parseShdrsAux_eq readCStr_eq collectSymtab_eq parseDynamic_eq)
end P

noncomputable def named (r : Rd) (raw : List Shdr) (s : Shdr) : List Shdr :=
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

end Wave0.Cert
