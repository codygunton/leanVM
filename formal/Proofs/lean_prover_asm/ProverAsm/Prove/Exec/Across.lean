module

public import Elf.X64.Sym.Cfg.At2

/-!
# A function's cut across an inlined fragment

`cpu::prove_execution` inlines lane A's fragments (`layout_of`'s, the build, `commit_keeping`, `ood_sample`), each with
a contract from its start to its stop (`FragmentOrStop`, `Fragment2OrStop`) stated on its own state: its arguments
where a location says, its frame `FragmentFrame`, and at the stop what it changed (`SameOutside … R`), the registers and
slots it keeps (`RegsAt`, `SlotsAt`). The function's walk stands at a cut `A` (from its entry `m0`) at the fragment's
start and must stand at a cut `B` at its stop, to walk on to the next fragment or to the return.

`At2.across`: from `A` at the start `st`, a state `d'` at `B`'s directive is at `B` (ghosts `g'`) when the fragment
kept the data memory and changed only where `R` says, `R` inside `B`'s dirty ranges, its heap part, the outer memory
or where `m0` had no data memory, and `B`'s template matches `d'` (`Match`, from `Cut2.match_of`: its registers from
`RegsAt` and its words from `SlotsAt` or kept bytes), its regions well formed, apart from the outer memory unless born,
`A`'s dirty ranges and heap part inside `B`'s, the ghosts below `18` `A`'s.

`Eventually.across` lifts it through a fragment's contract.
-/

namespace NativeRustcX64.Sym.Cfg

@[expose] public section

variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st : MachineState}

/-- **A cut across a fragment**: from `A` at `st`, the state `d'` at `B`'s directive is at `B` with ghosts `g'`. -/
theorem At2.across (hA : At2 k m0 fsz Out H A P g st) {d' : MachineData} {R : BitVec 64 → Prop}
    (hlow : ∀ j < 18, g' j = g j)
    (hwf : (B.envAt k g' d').WFRo) (hm : Match (B.envAt k g' d') B.S d')
    (hk : Kept st.data.dmem d'.dmem) (hso : SameOutside st.data.dmem d'.dmem R)
    (hR : ∀ a, R a → InLim (B.envAt k g' d') B.dirty a ∨ H' g' a ∨ Out a ∨ Unm m0 a)
    (hcov : ∀ a, InLim (A.envAt k g st.data) A.dirty a ∨ H g a →
      InLim (B.envAt k g' d') B.dirty a ∨ H' g' a ∨ Out a ∨ Unm m0 a)
    (hout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (B.regions g')[r]? = some (b, n) →
      r ∉ B.born → ∀ i < n, ¬Out (b + BitVec.ofNat 64 i))
    (hborn : ∀ r ∈ B.born, ∀ b n, (B.regions g')[r]? = some (b, n) → ∀ i < n,
      Out (b + BitVec.ofNat 64 i) ∨ m0.dmem.get? (b + BitVec.ofNat 64 i) = none)
    (hP : P' g' d') :
    At2 k m0 fsz Out H' B P' g' ⟨d', Host.addrOf (k + B.i)⟩ := by
  refine ⟨rfl, hA.fixed.of_low hlow, hwf, hm, hA.kept.trans hk, ?_, hout, hborn, hP⟩
  refine (hA.frame.trans hso).mono fun a h => ?_
  rcases h with (h | h | h | h) | h
  · exact hcov a (.inl h)
  · exact hcov a (.inr h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
  · exact hR a h

/-- **Through a fragment**: from `A` at the fragment's start, given that its run from `st` reaches `stop` with `Q` or
a stop entry (`Stp`), and that `Q st.data d'` puts `d'` at `B` (with `B`'s directive `stop`), the run reaches `B` or a
stop entry. -/
theorem At2.through {Stp : MachineState → Prop} {Q : MachineData → MachineData → Prop} {stop : Int64}
    (hstop : stop = Host.addrOf (k + B.i))
    (hF : Eventually (step1 Host.exe) (fun s => (s.pc = stop ∧ Q st.data s.data) ∨ Stp s) st)
    (hB : ∀ d', Q st.data d' → ∃ g', At2 k m0 fsz Out H' B P' g' ⟨d', Host.addrOf (k + B.i)⟩) :
    Eventually (step1 Host.exe) (fun s => (∃ g', At2 k m0 fsz Out H' B P' g' s) ∨ Stp s) st :=
  NativeRustcX64.Eventually.mono hF fun s h => h.elim (fun ⟨hpc, hq⟩ => .inl (by
    obtain ⟨g', h'⟩ := hB s.data hq
    exact ⟨g', by rw [show s = ⟨s.data, Host.addrOf (k + B.i)⟩ from by rw [← hstop, ← hpc]]; exact h'⟩)) .inr

end

end NativeRustcX64.Sym.Cfg
