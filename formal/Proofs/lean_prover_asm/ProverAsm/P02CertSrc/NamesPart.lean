module

public import ProverAsm.P02CertSrc.NamesFast
public import ProverAsm.Runtime.X64.LabelTable
import all ProverAsm.Runtime.X64.LayoutShards
import ProverAsm.Heavy

/-!
# `namesOk` of a certified layout, from tests on its numbers

`names_of_parts`: for the layout `fs`, `ts`, `X` that the parts of the certificate give (`Part`, `lastOk`), the parsed file `f` that the literals stand for (`NameTab`) has `namesOk` with no library:

- each label of the layout is bound by the file (`allT (bindK C N) A.count A`: a symbol, a slot, a stub, an offset of a thread-local, or one of the nine `tls_index`es the linker removed);
- the thread-locals of the image have a cell (`cellK`);
- each label in the operand of an instruction has an address (`RefsT`).
-/

namespace ProverAsm.P02CertSrc

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime.X64
open ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-- Each label in an operand of the sections has an address in the tree `A`. -/
def RefsT (A : KTree) (n : Nat) (secs : List (FlatSec Instr ConstExpr)) : Bool :=
  secs.all fun s ↦ s.prog.all fun
    | .instr i => (instrLabels i).all fun l ↦ (look A n (labelKey l)).isSome
    | _ => true

theorem RefsT.append {A : KTree} {n : Nat} {a b : List (FlatSec Instr ConstExpr)} (ha : RefsT A n a = true) (hb : RefsT A n b = true) :
    RefsT A n (a ++ b) = true := by
  unfold RefsT at *
  rw [List.all_append, ha, hb]
  rfl

theorem RefsT.nil {A : KTree} {n : Nat} : RefsT A n [] = true := rfl

variable {fs : List FnAt} {ts : List TabAt} {X : List (FlatSec Instr ConstExpr)} {S A : KTree} {i j n : Nat} {f : File} {C : Ctx} {N : Names}

/-- **`namesOk` with no library, from the tests on the numbers.** -/
theorem names_of_parts (h : NameTab f C N) (hP : Part S A (fs.map fnSec ++ (ts.map tabSec ++ X)) 0 i 0 j n) (hl : lastOk S A i j n = true)
    {cs : List (Nat × Nat)} (hc : proveImageAll.locals = cs.map fun c ↦ (strK c.1, c.2)) (hc' : cs.all (cellK N) = true)
    (hb : allT (bindK C N) A.count A = true) (hr : RefsT A A.count (fs.map fnSec ++ (ts.map tabSec ++ X)) = true) :
    namesOk f (layoutAddr (specOf fs ts) (layOf fs ts) X) ((layOf fs ts).rawSectionsExt (specOf fs ts) X) [] = true := by
  have e := layoutAddr_of_parts hP hl
  have hj := hP.label
  rw [Nat.zero_add] at hj
  have hcount : A.count = j := by
    simp only [lastOk, Bool.and_eq_true, Nat.beq_eq] at hl
    exact hl.1.1.2
  refine namesOk_of_fast (A := A) (n := A.count) h ?_ ?_ ?_ hb hc hc' (ks := []) rfl rfl ?_
  · rw [raw_eq]
    exact List.all_eq_true.mpr hP.own
  · rw [raw_eq, show codeTab ([] : List (FlatSec Instr ConstExpr)) = [] from rfl, List.append_nil]
    exact Bool.and_eq_true_iff.mpr ⟨hP.labels, by rw [hcount, hj]; exact Nat.beq_refl _⟩
  · exact Nat.beq_refl _
  · rw [raw_eq]
    simp only [e]
    exact hr

end

end ProverAsm.P02CertSrc
