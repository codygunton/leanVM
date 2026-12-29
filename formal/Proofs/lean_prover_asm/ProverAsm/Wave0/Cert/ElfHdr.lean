import ProverAsm.Wave0.Cert.ElfRel

/-!
# The headers and the symbol table of the image (the image alone)
-/

namespace Wave0.Cert

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness

#reader_copy parseSymsAux

namespace P
export R.NativeRustc.Binary.Elf64 (parseSymsAux_eq)
end P

/-! ## From steps to `collectSymtab` -/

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

/-! ## The image's -/

def okEq {α : Type} [DecidableEq α] (x : Except String α) (v : α) : Bool :=
  match x with
  | .ok a => decide (a = v)
  | .error _ => false

theorem okEq_eq {α : Type} [DecidableEq α] {x : Except String α} {v : α} (h : okEq x v = true) : x = .ok v := by
  cases x with
  | ok a => exact congrArg _ (of_decide_eq_true h)
  | error _ => cases h

def isOk {α : Type} : Except String α → Bool
  | .ok _ => true
  | .error _ => false

def val {α : Type} (x : Except String α) (d : α) : α :=
  match x with
  | .ok a => a
  | .error _ => d

theorem isOk_eq {α : Type} {x : Except String α} {d : α} (h : isOk x = true) : x = .ok (val x d) := by
  cases x with
  | ok a => rfl
  | error _ => cases h

def all2 {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => p a b && all2 p as bs
  | _, _ => false

theorem all2_eq {α β : Type} {p : α → β → Bool} {f : α → β} (hp : ∀ a b, p a b = true → f a = b) :
    ∀ {as : List α} {bs : List β}, all2 p as bs = true → as.map f = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [all2, Bool.and_eq_true] at h
    rw [List.map_cons, hp a b h.1, all2_eq hp h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

noncomputable def sh0 : List Shdr := named r0 raw0 str0

/-- `.symtab`'s place among the section headers, and its header. -/
def symAt0 : Nat := (raw0.takeWhile fun s => s.shType != SHT_SYMTAB).length
noncomputable def sec0 : Shdr := sh0.getD symAt0 str0
noncomputable def strs0 : Shdr := sh0.getD sec0.shLink str0
noncomputable def st0 : List ESym :=
  val (P.parseSymsAux r0 sec0.shOffset strs0.shOffset strs0.shSize (sec0.shSize / 24) 0 []) []

noncomputable def dy0 : List ESym × List Rela := val (dynW r0 relT eh0 ph0 sh0) ([], [])
noncomputable def elf0 : File := ⟨wave0, eh0, ph0, sh0, st0, dy0.1, rl0⟩

/-- The lowest address that a relocation writes. -/
def B0 : Nat := 0x19d760

#kernel_true pEh : okEq (P.parseEhdr r0) eh0
#kernel_true pHd : (eh0.eType == ET_EXEC || eh0.eType == ET_DYN) && Nat.blt 0 eh0.eShnum && Nat.ble 56 eh0.ePhentsize &&
  Nat.ble (eh0.ePhoff + eh0.ePhnum * eh0.ePhentsize) r0.size && Nat.ble 64 eh0.eShentsize &&
  Nat.ble (eh0.eShoff + eh0.eShnum * eh0.eShentsize) r0.size
#kernel_true pPh : okEq (P.parsePhdrsAux r0 eh0.ePhoff eh0.ePhentsize eh0.ePhnum 0 []) ph0
#kernel_true pSh : okEq (P.parseShdrsAux r0 eh0.eShoff eh0.eShentsize eh0.eShnum 0 []) raw0
#kernel_true pStr : decide (raw0[eh0.eShstrndx]? = some str0)
#kernel_true pSt : isOk (P.parseSymsAux r0 sec0.shOffset strs0.shOffset strs0.shSize (sec0.shSize / 24) 0 [])
#kernel_true pS1 : (sh0.take symAt0).all fun s => s.shType != SHT_SYMTAB
#kernel_true pS2 : (sh0.drop (symAt0 + 1)).all fun s => s.shType != SHT_SYMTAB
#kernel_true pS3 : sec0.shType == SHT_SYMTAB && Nat.blt symAt0 sh0.length && Nat.blt sec0.shLink sh0.length &&
  Nat.ble (sec0.shOffset + sec0.shSize) r0.size && Nat.ble (strs0.shOffset + strs0.shSize) r0.size

end Wave0.Cert
