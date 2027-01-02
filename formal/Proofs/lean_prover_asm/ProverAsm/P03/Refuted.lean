module

public import ProverAsm.P03.End
import ProverAsm.Heavy

/-!
# Mutations: a process with one changed fact has not loaded the file

`RecOk` refuses a changed recording (`scripts/p03record`). Here the clauses themselves: for a process that was as a recording says, `P03C` is false if one
recorded fact is another than the clause's. So the tests are not stricter than the text by accident.
-/

set_option linter.concreteInstances false

namespace ProverAsm.P03

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Contract.Prove.EntryImage

public section

variable {f : File} {r : Rec} {run : EntryRun} {e : Entry} {fs : List FnAt} {ts : List TabAt} {X lib : List (FlatSec Instr ConstExpr)}
  {hX : (layOf fs ts).structuralOkExt (specOf fs ts) (X ++ lib) = true} {site k size top : Nat}

/-- **A slot with another word.** `a` is the slot's address in the file. -/
theorem slot_refuted (hs : Shows r f run) {l : Label} (hl : l ∈ loaderNames) {a w : Nat} (hk : a % 8 = 0)
    (hm : (loadPh f.phdrs).any (inSeg a (a + 8)) = true) (hg : r.words.get a = some w) (hw : w < 2 ^ 64)
    (ha : layoutAddr (specOf fs ts) (layOf fs ts) X (gotLabel l) = some a) (hne : w ≠ (run.bound l).getD 0) :
    ¬ P03C e f fs ts X lib hX run site k size top := fun h ↦ by
  let : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX (.none _ _) True 0
  have h1 := word_at hs rfl hk hm hg hw
  have h2 := ((h.slots (.none _ _) True 0).1 l (List.mem_append_left _ hl)).2.1
  have e : gotAddr l = BitVec.ofNat 64 a := addr_ofNat (own_host hX) ha
  rw [e, hs.place.1] at h2
  exact hne (h1.2.symm.trans h2.2)

/-- **A relocated word that is not the base and the addend.** -/
theorem rela_refuted (hs : Shows r f run) (ht : f.ehdr.eType = ET_DYN) {q : Rela} (hq : q ∈ f.relas) (hty : q.rType = R_X86_64_RELATIVE)
    (hsy : q.symIdx = 0) (hro : f.inRelro q.offset 8 = true) (h1 : f.relas.filter (f.relaTouches q.offset 8) = [q])
    (hlw : loaderWrites f q.offset 8 = false) {w : Nat} (hk : q.offset % 8 = 0) (hm : (loadPh f.phdrs).any (inSeg q.offset (q.offset + 8)) = true)
    (hg : r.words.get q.offset = some w) (hw : w < 2 ^ 64) (hne : w ≠ (BitVec.ofNat 64 r.base + q.addend.toBitVec).toNat) :
    ¬ P03C e f fs ts X lib hX run site k size top := fun h ↦ by
  have h2 := h.loaded.word ht q hq hty hsy hro h1 hlw
  rw [hs.place.1] at h2
  exact hne ((word_at hs rfl hk hm hg hw).2.symm.trans h2.2)

/-- **A byte of the code that is not the file's.** `s` is a section with code, `i` a place in it, in the segment `p`. -/
theorem code_refuted (hs : Shows r f run) {s : FlatSec Instr ConstExpr} (hm : s ∈ fs.map fnSec ++ (ts.map tabSec ++ X))
    (hc : P02CertSrc.hasCode s = true) {i : Nat} (hi : i < s.byteLen)
    (hne : ∀ p ∈ f.loadSegments, p.pVaddr ≤ s.vaddr + i → s.vaddr + i < p.pVaddr + p.pFilesz → p.pFilesz ≤ p.pMemsz ∧
      f.bytes.data[p.pOffset + (s.vaddr + i - p.pVaddr)]? ≠ some (r.byte f p (s.vaddr + i - p.pVaddr))) :
    ¬ P03C e f fs ts X lib hX run site k size top := fun h ↦ by
  obtain ⟨p, hp, t, -, -, -, p1, p2, m, -, -, -, -, -, -, -, ⟨b, b1, b2⟩, -⟩ := (h.code s hm hc).2 i hi
  rw [hs.image.2.2] at hp
  have hp : p ∈ f.loadSegments := List.mem_filter.mpr ⟨hp, beq_iff_eq.mpr t⟩
  obtain ⟨n1, n2⟩ := hne p hp p1 p2
  have := (hs.memory p hp (s.vaddr + i - p.pVaddr) (by omega)).1
  rw [show p.pVaddr + (s.vaddr + i - p.pVaddr) = s.vaddr + i by omega, ← Nat.add_assoc, ← hs.place.1, b2] at this
  rw [hs.image.1] at b1
  refine n2 ?_
  unfold readU8 at b1
  split at b1
  · next hlt =>
    rw [← this, ← b1]
    exact Array.getElem?_eq_getElem hlt
  · cases b1

/-- **A second thread.** -/
theorem threads_refuted (hs : Shows r f run) (hne : r.threads ≠ 1) : ¬ P03C e f fs ts X lib hX run site k size top :=
  fun h ↦ hne (hs.threads.symm.trans h.first.2)

/-- **Another return address.** -/
theorem return_refuted (hs : Shows r f run) (hr : r.ret < 2 ^ 64) (hne : r.ret ≠ r.base + site + 5) :
    ¬ P03C e f fs ts X lib hX run site k size top := fun h ↦ by
  have h1 : ProverAsm.Runtime.WordAt run.initial.state.data.dmem (BitVec.ofNat 64 r.rsp) 8 r.ret :=
    wordAt_of hr fun i hi ↦ by rw [addr_add]; exact (hs.stack i hi).2
  have h2 := (h.call (.none _ _) True 0).2.1
  rw [hs.regs.2.1, hs.place.1] at h2
  exact hne (h1.2.symm.trans h2.2)

end

#guard_axioms slot_refuted
#guard_axioms rela_refuted
#guard_axioms code_refuted
#guard_axioms threads_refuted
#guard_axioms return_refuted

end ProverAsm.P03
