import ProverX64V3Clmul.Runtime.Threads.Design.X64
import ProverX64V3Clmul.Runtime.Threads.Start.Places
import Elf.X64.Sym.Cfg.Div

/-!
# The library's text and the start's places (threads, a thread's start)

`TextOk` says that a directive of the image with bytes at a place of the C library is data. The start uses it in two
forms, in place of a premise that the library's places are off the program's placed code (false: the library's own
sections are placed code, and hold its entries' labels):

- `step_lib_stays`, `Eventually.offText`: a step of the machine at a place of the library leaves the state as it is
  (the directives there are of size zero, or data, where the machine stops), so the steps of a run can be taken at
  places off the library, with nothing known of the code they come from;
- `not_lib_run`, `not_lib_code`, `not_lib_codePc`: a directive of placed code that reaches one of positive size
  through directives of size zero, none of them data, is at no place of the library. The start's functions hold no
  data and end in an instruction (`RunCode`), except `register`, cut at a label, whose end is at no place of the
  library (`RegTail`: the image follows every section by a `.word` filler, `flattenProg`, so no instruction follows
  the cut; `not_lib_end`).
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Threads.X64

section
variable [Host] {lib : Int64 → Prop}

/-- **A step of the machine at a place of the library leaves the state as it is**: the directives at that address
are of size zero, or data (`TextOk.off`), where the machine stops. -/
theorem step_lib_stays (hT : TextOk lib) {s : MachineState} {P : MachineState → Prop} (hl : lib s.pc)
    (h : (Executable.step Host.exe s .done).All P) : P s := by
  obtain ⟨m, pc⟩ := s
  simp only at hl
  unfold Executable.step at h
  dsimp only at h
  rw [show Host.exe = Host.prog.toExecutable from rfl] at h
  by_cases hz : ∃ c ∈ Host.prog.toExecutable.directivesAtAddress pc, 0 < c.size
  · obtain ⟨c, hc, hcz⟩ := hz
    obtain ⟨a, rfl, ha⟩ := Kraken.Program.mem_directivesAtAddress Host.prog hc
    have hpa : pc = Host.addrOf a := ha.symm
    subst hpa
    have hd : Host.prog[(a : Nat)]? = some Host.prog[a] := by
      rw [Fin.getElem_fin]
      exact List.getElem?_eq_getElem a.isLt
    have hcz' : 0 < Host.layout.size a := hcz
    have hdata := hT.off a _ hd hcz' hl
    rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog)
      (Host.directivesAtAddress_addrOf hd hcz')] at h
    simp only [Directives.interp] at h
    generalize Host.prog[a] = d at hd hdata h
    unfold Kraken.Layout.size at hcz'
    rw [hd] at hcz'
    cases d with
    | byteArray bs =>
      simp only at hcz'
      simp [Directive.interp, ByteArray.isEmpty, Nat.pos_iff_ne_zero.mp hcz', Kraken.Effects.All] at h
    | word bytes _ =>
      simp only at hcz'
      simp [Directive.interp, Nat.pos_iff_ne_zero.mp hcz', Kraken.Effects.All] at h
    | _ => simp [IsData] at hdata
  · have hall0 : Kraken.ZeroSizePrefix (Host.prog.toExecutable.directivesAtAddress pc) [] :=
      ⟨Host.prog.toExecutable.directivesAtAddress pc, by simp,
        fun c hc ↦ Nat.eq_zero_of_not_pos fun h ↦ hz ⟨c, hc, h⟩⟩
    rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix hall0] at h
    simpa only [Directives.interp, Kraken.Effects.All] using h

/-- **A run's steps at places off the library**: a step at a place of the library leaves the state as it is
(`step_lib_stays`), so the run goes on from there without it. -/
theorem _root_.Eventually.offText (hT : TextOk lib) {R : MachineState → (MachineState → Prop) → Prop}
    (hR : ∀ s P, R s P → (Executable.step Host.exe s .done).All P) {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually R Q s) : Eventually (fun s P ↦ R s P ∧ ¬ lib s.pc) Q s := by
  induction h with
  | done s hq => exact .done s hq
  | step s mid hs _ ih =>
    by_cases hl : lib s.pc
    · exact ih s (step_lib_stays hT hl (hR _ _ hs))
    · exact .step s mid ⟨hs, hl⟩ ih

/-- **A directive that reaches one of positive size through directives of size zero, none of them data, is at no
place of the library**: the directives from `k` to `k + n` are not data, and the one at `k + n` has bytes. -/
theorem not_lib_run (hT : TextOk lib) : ∀ (n k : Nat),
    (∀ m ≤ n, ∃ d, Host.prog[k + m]? = some d ∧ ¬ IsData d) → 0 < Host.layout.size (k + n) →
    ¬ lib (Host.addrOf k)
  | 0, k, hd, hz, hl => by
    obtain ⟨d, hd0, hnd⟩ := hd 0 (Nat.le_refl 0)
    exact hnd (hT.off k d hd0 hz hl)
  | n + 1, k, hd, hz, hl => by
    obtain ⟨d, hd0, hnd⟩ := hd 0 (Nat.zero_le _)
    by_cases h0 : 0 < Host.layout.size k
    · exact hnd (hT.off k d hd0 h0 hl)
    · have hs : Host.addrOf (k + 1) = Host.addrOf k := by
        simpa [show Host.layout.size k = 0 by omega] using Host.addrOf_succ hd0
      refine not_lib_run hT n (k + 1) (fun m hm ↦ ?_) (by rwa [show k + 1 + n = k + (n + 1) by omega])
        (by rw [hs]; exact hl)
      rw [show k + 1 + m = k + (m + 1) by omega]
      exact hd (m + 1) (by omega)

/-- **A directive that reaches a place off the library through directives of size zero, none of them data, is at no
place of the library**: the directives from `k` below `k + n` are not data, and `k + n` is at no place of the
library. -/
theorem not_lib_end (hT : TextOk lib) : ∀ (n k : Nat),
    (∀ m < n, ∃ d, Host.prog[k + m]? = some d ∧ ¬ IsData d) → ¬ lib (Host.addrOf (k + n)) →
    ¬ lib (Host.addrOf k)
  | 0, k, _, he, hl => he hl
  | n + 1, k, hd, he, hl => by
    obtain ⟨d, hd0, hnd⟩ := hd 0 (Nat.zero_lt_succ _)
    by_cases h0 : 0 < Host.layout.size k
    · exact hnd (hT.off k d hd0 h0 hl)
    · have hs : Host.addrOf (k + 1) = Host.addrOf k := by
        simpa [show Host.layout.size k = 0 by omega] using Host.addrOf_succ hd0
      refine not_lib_end hT n (k + 1) (fun m hm ↦ ?_) (by rwa [show k + 1 + n = k + (n + 1) by omega])
        (by rw [hs]; exact hl)
      rw [show k + 1 + m = k + (m + 1) by omega]
      exact hd (m + 1) (by omega)

/-- A directive the machine runs or passes: not data. -/
def isCodeD : Directive → Bool
  | .byteArray _ | .word _ _ => false
  | _ => true

/-- An instruction. -/
def isInstrD : Directive → Bool
  | .instr _ => true
  | _ => false

omit [Host] in
theorem not_isData {d : Directive} (h : isCodeD d = true) : ¬ IsData d := by
  cases d <;> simp_all [isCodeD, IsData]

/-- **A code the machine runs to its end**: none of its directives data, its last an instruction. -/
def RunCode (c : List Directive) : Bool :=
  c.all isCodeD && c.getLast?.any isInstrD

/-- An instruction of the image has bytes. -/
theorem instr_size_pos {a : Nat} {i : Instr} (hd : Host.prog[a]? = some (.instr i)) : 0 < Host.layout.size a := by
  unfold Kraken.Layout.size
  rw [hd]
  exact Host.layout.instrSize_pos _

/-- A directive of a placed code with no data is not data. -/
theorem code_at {c : List Directive} {k m : Nat} (hp : Placed c k) (hc : c.all isCodeD = true) (hm : m < c.length) :
    ∃ d, Host.prog[k + m]? = some d ∧ ¬ IsData d :=
  ⟨c[m], (Cfg.placed_infix hp (List.getElem?_eq_getElem hm)).cons.1,
    not_isData (List.all_eq_true.1 hc _ (List.getElem_mem hm))⟩

/-- **A directive of a code the machine runs to its end is at no place of the library** (`RunCode`). -/
theorem not_lib_code (hT : TextOk lib) {c : List Directive} {k j : Nat} (hp : Placed c k) (hc : RunCode c = true)
    (hj : j < c.length) : ¬ lib (Host.addrOf (k + j)) := by
  simp only [RunCode, Bool.and_eq_true, Option.any_eq_true] at hc
  obtain ⟨hall, d, hlast, hi⟩ := hc
  cases d with
  | instr i =>
    have he : c[c.length - 1]? = some (.instr i) := by rw [← List.getLast?_eq_getElem?]; exact hlast
    refine not_lib_run hT (c.length - 1 - j) (k + j) (fun m hm ↦ ?_) ?_
    · rw [Nat.add_assoc]
      exact code_at hp hall (by omega)
    · rw [show k + j + (c.length - 1 - j) = k + (c.length - 1) by omega]
      exact instr_size_pos (Cfg.placed_infix hp he).cons.1
  | _ => simp [isInstrD] at hi

variable (lib) in
/-- **`register`'s code ends at no place of the library**: it is cut at a label (`.LRegister_2`, where the function's
tail goes on), which is at the address past the code. The image follows the code by a `.word` filler, not by the
tail's instructions (`flattenProg`), so this is a fact of the library's places, proved at the recorded host
(`ProverAsm/P03/RegEnd.lean`). -/
def RegTail : Prop :=
  ∀ k, Placed ProverX64V3Clmul.Runtime.Register.code k →
    ¬ lib (Host.addrOf (k + ProverX64V3Clmul.Runtime.Register.code.length))

/-- A code with a label is placed at one index at most: the label is the first of its name in the image. -/
theorem Placed.eq_of_label {c : List Directive} {k k' j : Nat} {l : Label} (h1 : Placed c k) (h2 : Placed c k')
    (hl : c[j]? = some (.label l)) : k = k' := by
  obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.mp hl
  have a := h1.2 j hj
  have b := h2.2 j hj
  rw [he] at a b
  simp only [labelFirst] at a b
  have := a.symm.trans b
  simp only [Option.some.injEq] at this
  omega

/-- `RegTail` from `register`'s placement at `kr` and its end off the library there. -/
theorem regTail_of {kr : Nat} (hkr : Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (ht : ¬ lib (Host.addrOf (kr + ProverX64V3Clmul.Runtime.Register.code.length))) : RegTail lib :=
  fun k hk ↦ by
    obtain rfl := Placed.eq_of_label hkr hk (j := 24) (l := ".LRegister_2") (by decide +kernel)
    exact ht

/-- **A directive of `register` is at no place of the library**: its code holds no data, and its end is at no place
of the library (`RegTail`). -/
theorem not_lib_reg (hT : TextOk lib) (hR : RegTail lib) {k j : Nat}
    (hp : Placed ProverX64V3Clmul.Runtime.Register.code k) (hj : j < ProverX64V3Clmul.Runtime.Register.code.length) :
    ¬ lib (Host.addrOf (k + j)) := by
  refine not_lib_end hT (ProverX64V3Clmul.Runtime.Register.code.length - j) (k + j) (fun m hm ↦ ?_) ?_
  · rw [Nat.add_assoc]
    exact code_at hp (by decide +kernel) (by omega)
  · rw [show k + j + (ProverX64V3Clmul.Runtime.Register.code.length - j) =
      k + ProverX64V3Clmul.Runtime.Register.code.length by omega]
    exact hR k hp

/-- **A directive of the start's functions is at no place of the library** (`CodePc`): each function holds no data
and ends in an instruction (`RunCode`), but `register`, whose end is at no place of the library (`RegTail`). -/
theorem not_lib_codePc (hT : TextOk lib) (_hR : RegTail lib) {pc : Int64} (h : CodePc pc) : ¬ lib pc := by
  obtain ⟨c, hc, k, j, hp, hj, rfl⟩ := h
  simp only [startCodes, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact not_lib_reg hT _hR hp hj
    | exact not_lib_code hT hp (by decide +kernel) hj

/-- A directive of `lazy_init` is at no place of the library. -/
theorem not_lib_lz (hT : TextOk lib) {pc : Int64} (h : LzPc pc) : ¬ lib pc := by
  obtain ⟨k, j, hp, hj, rfl⟩ := h
  exact not_lib_code hT hp (by decide +kernel) hj

/-- A directive of `thread_start` before the box's `free` is at no place of the library. -/
theorem TsBox.not_lib (hT : TextOk lib) {pc : Int64} (h : TsBox pc) : ¬ lib pc := by
  obtain ⟨k, j, hp, hj, -, rfl⟩ := h
  exact not_lib_code hT hp (by decide +kernel) hj

/-- The stub `__tls_get_addr@PLT` is at no place of the library. -/
theorem not_lib_stub (hT : TextOk lib) {ks : Nat} (hstub : Placed tlsStubCode ks) :
    ¬ lib (Kraken.label! "__tls_get_addr@PLT") := by
  rw [hstub.label (j := 0) (l := "__tls_get_addr@PLT") rfl]
  exact not_lib_code hT hstub (by decide +kernel) (by decide)

end

end ProverAsm.Threads.Start
