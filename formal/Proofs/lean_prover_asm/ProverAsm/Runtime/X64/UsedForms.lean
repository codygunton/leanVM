module

public import Elf.X64.Sym.Sound

/-!
# The used instruction forms are sound (P.01)

A symbolic use is a directive index of an ingested function with the symbolic state that a walk gives the
instruction there. `useOk` runs the four one-instruction functions of the symbolic executor on it (`stepD`,
`stepCallVal`, `stepJmpVal`, `stepCmpxchg`) and accepts where the directive is an instruction and one of them
succeeds. `usedForm_sound`: at an accepted use, wherever the function is placed, every one of the four that
succeeds describes Kraken's execution of the instruction. `uses_of_groups`: a census of uses given in groups, one
function each, from one check per group (`rowsOk`).

Division has its own rules (`Elf.X64.Sym.Div`), which none of the four functions covers: `useOk` rejects it.
-/

namespace NativeRustcX64.Sym

@[expose] public section

/-- The directive is an instruction that one of the four one-instruction functions runs from `S`. -/
def formOk (d : Directive) (S : SState) : Bool :=
  match d with
  | .instr _ =>
    (stepD d S).isSome || (stepCallVal d S).isSome || (stepJmpVal d S).isSome || (stepCmpxchg d S).isSome
  | _ => false

/-- The use of directive `i` of `code` from `S` is accepted. -/
def useOk (code : Program) (i : Nat) (S : SState) : Bool :=
  match code[i]? with
  | some d => formOk d S
  | none => false

/-- Every use of a group of uses of `code`, each an index and a state, is accepted. -/
def rowsOk (code : Program) (rows : List (Nat × SState)) : Bool :=
  rows.all fun r => useOk code r.1 r.2

theorem useOk_iff {code : Program} {i : Nat} {S : SState} :
    useOk code i S = true ↔ ∃ d, code[i]? = some d ∧ formOk d S = true := by
  unfold useOk
  cases code[i]? <;> simp

/-- **An accepted use is sound**: the directive is an instruction, one of the four functions succeeds, and at every
placement of the function each of the four that succeeds describes the machine's execution of the instruction. A
direct or indirect call needs the environment's return address to be the address after it. -/
theorem usedForm_sound {code : Program} {i : Nat} {S : SState} {d : Directive} (hd : code[i]? = some d)
    (h : formOk d S = true) :
    (∃ ins : Instr, d = .instr ins) ∧
    ((stepD d S).isSome ∨ (stepCallVal d S).isSome ∨ (stepJmpVal d S).isSome ∨ (stepCmpxchg d S).isSome) ∧
    (∀ [Host] (k : Nat), Placed code k → ∀ (env : Env) (m : MachineData), env.WFRo → Match env S m →
      (∀ s x, stepD d S = some (s, x) →
        (∀ l, x = .call l → env.ret = (Host.addrOf (k + i + 1)).toBitVec) →
        Eventually (step1Env env Host.exe)
          (fun st => Match env s st.data ∧ PcOk env x (Host.addrOf (k + i + 1)) st) ⟨m, Host.addrOf (k + i)⟩) ∧
      (∀ s v, stepCallVal d S = some (s, v) → env.ret = (Host.addrOf (k + i + 1)).toBitVec →
        Eventually (step1Env env Host.exe)
          (fun st => Match env s st.data ∧ st.pc = Int64.ofBitVec (v.eval env) ∧
            retOf st.data = Host.addrOf (k + i + 1)) ⟨m, Host.addrOf (k + i)⟩) ∧
      (∀ v, stepJmpVal d S = some v →
        Eventually (step1Env env Host.exe)
          (fun st => Match env S st.data ∧ st.pc = Int64.ofBitVec (v.eval env)) ⟨m, Host.addrOf (k + i)⟩) ∧
      (∀ st sf c, stepCmpxchg d S = some (st, sf, c) →
        Eventually (step1Env env Host.exe)
          (fun m' => ((Match env st m'.data ∧ c.eval env = true) ∨ (Match env sf m'.data ∧ c.eval env = false)) ∧
            m'.pc = Host.addrOf (k + i + 1)) ⟨m, Host.addrOf (k + i)⟩)) := by
  refine ⟨?_, ?_, fun k hp env m hwf hm => ?_⟩
  · cases d with
    | instr ins => exact ⟨ins, rfl⟩
    | _ => cases h
  · cases d with
    | instr ins => simpa only [formOk, Bool.or_eq_true, or_assoc] using h
    | _ => cases h
  · have hdp : [d].IsInfixAt Host.prog (k + i) :=
      List.isInfixAt_iff_getElem?.mpr fun j hj => by
        obtain rfl : j = 0 := by simpa using hj
        exact hp.1.getElem?_of hd rfl
    exact ⟨fun _ _ hs hret => stepD_okE hdp hwf hm hs hret, fun _ _ hs hret => stepCallVal_okE hdp hwf hm hs hret,
      fun _ hs => stepJmpVal_okE hdp hwf hm hs, fun _ _ _ hs => stepCmpxchg_okE hdp hwf hm hs⟩

/-- **A census of uses from one check per group.** A group is a function's label, its code and its uses; `mk` builds
a use of the census and `Q` is the claim about one, which holds at an accepted use (`hQ`, by `usedForm_sound`). -/
theorem uses_of_groups {U : Type} {fn : U → Label} {index : U → Nat} {mk : Label → Nat → SState → U}
    {Q : Program → U → Directive → Prop} (hfn : ∀ l i S, fn (mk l i S) = l) (hindex : ∀ l i S, index (mk l i S) = i)
    (hQ : ∀ code l i S d, code[i]? = some d → formOk d S = true → Q code (mk l i S) d)
    {fns : List (Label × Program)} {groups : List (Label × Program × List (Nat × SState))}
    (h : ∀ g ∈ groups, (g.1, g.2.1) ∈ fns ∧ rowsOk g.2.1 g.2.2 = true) :
    ∀ u ∈ groups.flatMap fun g => g.2.2.map fun r => mk g.1 r.1 r.2,
      ∃ code d, (fn u, code) ∈ fns ∧ code[index u]? = some d ∧ Q code u d := by
  intro u hu
  obtain ⟨g, hg, hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hu
  obtain ⟨hmem, hrows⟩ := h g hg
  obtain ⟨d, hd, hok⟩ := useOk_iff.mp (List.all_eq_true.mp hrows r hr)
  exact ⟨g.2.1, d, by rw [hfn]; exact hmem, by rw [hindex]; exact hd, hQ _ _ _ _ _ hd hok⟩

end

end NativeRustcX64.Sym
