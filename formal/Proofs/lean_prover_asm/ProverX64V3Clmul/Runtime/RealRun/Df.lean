module

public import ProverX64V3Clmul.Runtime.RealRun.Fast
public import Elf.X64.Frame
import Elf.X64.DfHost
import Elf.X64.Sym.Cfg.Step1
import all Elf.X64.Frame

/-!
# The direction flag: `DfKept` on the record's host

`DfKept` says that every step of the program, from every state, keeps the direction flag. The host of a record has the instructions `std` of the libraries' code at their addresses
(`Rec.stds`), so the check can refuse it: one `std` in the program makes `DfKept` false (`not_dfKept_of_std`), and a program with no `cld` and no `std` meets it (`dfKept_of`). The rest of the
libraries' code is not in the host, so `holds` would speak of the pinned code and of what the record lists.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64

@[expose] public section

def isStd : Directive → Bool
  | .instr (.regular _ _ .std) => true
  | _ => false

/-- The program's first `std`. -/
def stdAt [Host] : Option Nat := Host.prog.findIdx? isStd

/-- The program has no `cld` and no `std`. -/
def noDfB [Host] : Bool := Host.prog.all noDf

/-- The check of `DfKept`. -/
def dfKeptV (h : Host) : Verdict :=
  match @stdAt h with
  | some k => .fails s!"the program has std at {(@Host.addrOf h k).toBitVec.toNat}: a step from there sets the flag"
  | none => if @noDfB h then .holds else .notChecked "the program has cld and no std"

end

public section

theorem dfKept_of [h : Host] (hl : ∀ a, ¬ Host.library.entry a) (hn : noDfB = true) : DfKept := dfKept_of_noDf h hl hn

/-- **One `std` in the program, and `DfKept` is false.** -/
theorem not_dfKept_of_std [Host] {k : Nat} (hk : stdAt = some k) : ¬ DfKept := by
  obtain ⟨d, hd, hstd⟩ : ∃ d, Host.prog[k]? = some d ∧ isStd d = true := by
    obtain ⟨hlt, h, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
    exact ⟨_, List.getElem?_eq_getElem hlt, h⟩
  obtain ⟨a, o, rfl⟩ : ∃ a o, d = .instr (.regular a o .std) := by
    unfold isStd at hstd
    split at hstd
    · exact ⟨_, _, rfl⟩
    · exact absurd hstd Bool.false_ne_true
  have hz : 0 < Host.layout.size k := by
    unfold Kraken.Layout.size
    rw [hd]
    exact Host.layout.instrSize_pos k
  obtain ⟨pc', key⟩ : ∃ pc', ∀ post : MachineState → Prop,
      step1 Host.exe ⟨({ fsBase := Host.tp } : MachineData), Host.addrOf k⟩ post ↔ post ⟨{ ({ fsBase := Host.tp } : MachineData) with df := true }, pc'⟩ := by
    refine ⟨Host.addrOf k + .ofNat (Host.layout.size k), fun post ↦ ?_⟩
    have raw : _root_.step1 Host.exe ⟨({ fsBase := Host.tp } : MachineData), Host.addrOf k⟩ post ↔
        post ⟨{ ({ fsBase := Host.tp } : MachineData) with df := true }, Host.addrOf k + .ofNat (Host.layout.size k)⟩ := by
      unfold _root_.step1 Executable.step
      dsimp only
      rw [show Host.exe = Host.prog.toExecutable from rfl,
        Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog) (Host.directivesAtAddress_addrOf hd hz)]
      exact Iff.rfl
    exact ⟨fun h ↦ raw.1 ((h rfl).resolve_left fun hx ↦ NativeRustcX64.Sym.instr_off hd hx.1).2, fun h _ ↦ .inr ⟨NativeRustcX64.Sym.instr_off hd, raw.2 h⟩⟩
  intro h
  unfold DfKept at h
  have := (key _).mp (h ⟨({ fsBase := Host.tp } : MachineData), Host.addrOf k⟩ (fun _ ↦ True) ((key _).mpr trivial))
  exact Bool.noConfusion (show true = false from this.2)

end

end ProverX64V3Clmul.Runtime.RealRun
