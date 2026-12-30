module

public import ProverX64V3Clmul.Shim.Contracts
public import ProverAsm.Model.Shim.Main
import ProverAsm.Heavy

/-!
# What `execute_once` needs of the program that `start` returns

`StartProgram x program` says that `program` is `start`'s on the input `x`. For a valid input its sizes fit the plan:

- `OnceFits program`: fewer than `2^30` instructions; the hints at distinct `pc`s of the program, at most `NO_MARK` of
  them; each name of the witness's streams of fewer than `2^32` bytes;
- `StartProgram.fits`: they hold for `start`'s program.

`ProgramRepr.only PR P`: the representation `PR` of the programs with `P`. A contract that holds for each representation
says `P` of its program so. `cpu::prove` calls its executor on its own program only, so this gives the executor
`StartProgram x program` from `cpu::prove`'s entry.
-/

namespace ProverAsm.Model.End

open NativeRustcX64 ProverAsm.Statement ProverX64V3Clmul.Shim
open ProverAsm.Model.Execute (Compiled noMark)

@[expose] public section

/-- **The sizes of `program` fit `Plan::new`.** -/
structure OnceFits (program : ProverAsm.Model.Shim.Program) : Prop where
  size : program.decoded.prog.length < 2 ^ 30
  good : (program.decoded.compiled program.decoded.hints).Good
  names : ∀ w ∈ program.decoded.witness, w.1.utf8ByteSize < 2 ^ 32

/-- **The representation `PR` of the programs with `P`.** -/
def ProgramRepr.only (PR : ProgramRepr) (P : ProverAsm.Model.Shim.Program → Prop) : ProgramRepr where
  progOf d bs p bl := PR.progOf d bs p bl ∧ P p
  progOf_frame h hb := ⟨PR.progOf_frame h.1 hb, h.2⟩
  witnessElem := PR.witnessElem
  witnessElem_frame := PR.witnessElem_frame

end

public section

variable {PR : ProgramRepr} {P : ProverAsm.Model.Shim.Program → Prop} {d : DataMem} {a : BitVec 64}
  {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}

/-- A program at `a` in `PR.only P` is one in `PR` with `P`. -/
theorem programAt_only : (PR.only P).programAt d a program bl ↔ PR.programAt d a program bl ∧ P program :=
  ⟨fun ⟨⟨bs, h1, h2, h3⟩, h4⟩ ↦ ⟨⟨⟨bs, h1, h2, h3.1⟩, h4⟩, h3.2⟩,
    fun ⟨⟨⟨bs, h1, h2, h3⟩, h4⟩, h5⟩ ↦ ⟨⟨bs, h1, h2, h3, h5⟩, h4⟩⟩

/-- A name of the list has no more bytes than all of them. -/
theorem nameBytes_le {names : List String} {i : Nat} {s : String} (h : names[i]? = some s) :
    s.utf8ByteSize ≤ (nameBytes names).length := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  have hs : names[i].toUTF8.toList.Sublist (nameBytes names) :=
    List.sublist_flatten_of_mem (List.mem_map_of_mem (List.getElem_mem hi))
  exact Nat.le_trans (Nat.le_of_eq (ProverAsm.Model.Shim.length_toUTF8_toList names[i]).symm) hs.length_le

/-- **`start`'s program fits**, for a valid input. -/
theorem _root_.ProverX64V3Clmul.Shim.StartProgram.fits {x : Input} (hv : ValidInput x) (h : StartProgram x program) :
    OnceFits program := by
  obtain ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, henc, hmf, ⟨hI, hH, hA, hNB, hNL, hS, hE, hV⟩, q, hq, hs, hperm, rfl⟩ := h
  obtain ⟨p, hok, -, hwit, -, -, -, hall⟩ := ProverAsm.Model.Shim.start_okOr hv henc hmf hI hH hA hNB hNL hS hE hV
  have hpq : q = p := by
    unfold startRun at hq
    rcases hok o with ⟨o', h⟩ | h
    · rw [StateT.run'_eq] at hq
      simp only [StateT.run, h] at hq
      exact (Except.ok.inj hq).symm
    · rw [StateT.run'_eq] at hq
      simp only [StateT.run, h] at hq
      cases hq
  subst hpq
  obtain ⟨hgood, hsz, -⟩ := hall hs hperm
  refine ⟨?_, hgood, fun w hw ↦ ?_⟩
  · have hsz : q.decoded.prog.toArray.size = 2 ^ x.prog.logSize := hsz.size
    rw [List.size_toArray] at hsz
    rw [hsz]
    exact Nat.pow_lt_pow_right (by decide) hv.1
  · have hw : w ∈ x.adv.streams := hwit ▸ hw
    obtain ⟨-, -, -, hst, -⟩ := henc
    obtain ⟨r, hr⟩ : ∃ i, A.names[i]? = some w.1 := by
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hw
      exact ⟨_, (hst.2 n (hst.1 ▸ hn) hn).1⟩
    exact Nat.lt_of_le_of_lt (nameBytes_le hr) hNB.1

/-- The hints' entries are no more than the instructions. -/
theorem OnceFits.entries (h : OnceFits program) : program.decoded.hints.length < 2 ^ 32 := by
  have h1 : (program.decoded.hints.map (·.1)).length ≤ (List.range program.decoded.prog.length).length :=
    (List.subperm_of_subset h.good.pcs fun n hn ↦ by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hn
      exact List.mem_range.mpr (by simpa [ProverAsm.Model.Shim.Decoded.compiled] using h.good.pcLt e he)).length_le
  have := h.size
  rw [List.length_map, List.length_range] at h1
  omega

end

#guard_axioms ProverX64V3Clmul.Shim.StartProgram.fits
#guard_axioms programAt_only

end ProverAsm.Model.End
