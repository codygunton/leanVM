module

public import Bridge.ProverAsm.StatementX64.BinaryX64
import Elf.X64.ExtLayout
import Elf.X64.Linear
import Elf.X64.Ud2Size
import Elf.X64.Sym.Cfg.Step1
import ProverAsm.LinkedLoader
import ProverAsm.LinkedRelro
import all ProverAsm.Runtime.TlsAccess
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics

/-!
# The linked-ELF statement from the end statements

`linked_of`: the end statements give `LinkedElfTheorems`, on the host of an accepted layout with any further sections
`X`. Its parts:

- `allPlaced_ext`: the host places every ingested function (`AllPlaced`);
- `linkedPlaces_ext`: and the relocated tables and the statics where the code needs them (`LinkedPlaces`);
- `functions_apart`: two ingested functions of different names are at different addresses, which gives (S) and (S*);
- `site_call`: the directive before an environmental site's return label is the call of the site's entry (`sites_ok`,
  over the ingested code), and one step from it reaches the entry with the site's return address, which gives (R).

`stops_of_instance`: what the statement said before it was restricted to the stops that ingested functions define, for
every listed stop and every site: it follows from `LinkedElfTheorems`' conjuncts and
`LinkedRuntimeInstance`, whose `StopsApart` is the condition on the runtime.
-/

open Kraken.X64 (Operation)

namespace ProverAsm.Statement.X64

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open NativeRustcX64.Sym (step1_of_interp step1_mono loadInt_isSome_of_get?)
open ProverAsm.Runtime (pushRet retOf_pushRet int64_add_sub_cancel)

/-! ## Facts of the ingested code -/

/-- The label a direct call calls, in the form Kraken's semantics takes to `label! l`. -/
def callLabel? : Directive → Option Label
  | .instr (.regular .W64 .W64 (.call (.rel (.sub (.label l) .after_current_instruction)))) => some l
  | _ => none

/-- A `ud2`, in the one form the decoder returns. -/
def isUd2 : Directive → Bool
  | .instr (.regular .W64 .W64 .ud2) => true
  | _ => false

/-- The directives `p2` and `p1` before the return label of the site `s` are its call, or its call and a `ud2`. -/
def okBefore (p2 p1 : Option Directive) (s : EnvSite) : Bool :=
  if s.back = 0 then p1.bind callLabel? == some s.entry
  else decide (s.back = 2) && (p1.map isUd2 == some true && p2.bind callLabel? == some s.entry)

/-- The code defines the return label of the site `s`, with `okBefore` of the two directives before it; `p2` and `p1`
are those before the code. -/
def siteIn (s : EnvSite) : Option Directive → Option Directive → List Directive → Bool
  | _, _, [] => false
  | p2, p1, .label l :: ds => okBefore p2 p1 s && l == s.ret || siteIn s p1 (some (.label l)) ds
  | _, p1, d :: ds => siteIn s p1 (some d) ds

/-- The label that a program begins with, if an instruction follows it. -/
def headLabel : Program → Option Label
  | .label l :: .instr _ :: _ => some l
  | _ => none

/-- Every function of `d` begins with the label of its name and an instruction. -/
def HeadsOk (d : List (String × Program)) : Prop := d.map (fun f ↦ headLabel f.2) = d.map (fun f ↦ some f.1)

/-- Each directory's by `rfl`: a check by `decide` compares the names as strings, which takes gigabytes. -/
theorem heads_ok : ∀ d ∈ proverDirs, HeadsOk d := by
  intro d hd
  simp only [proverDirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Eq.refl (busFns.map fun f ↦ some f.1)
  · exact Eq.refl (commitFns.map fun f ↦ some f.1)
  · exact Eq.refl (executeFns.map fun f ↦ some f.1)
  · exact Eq.refl (fieldFns.map fun f ↦ some f.1)
  · exact Eq.refl (isaFns.map fun f ↦ some f.1)
  · exact Eq.refl (keccakFns.map fun f ↦ some f.1)
  · exact Eq.refl (keccakGkrFns.map fun f ↦ some f.1)
  · exact Eq.refl (nttFns.map fun f ↦ some f.1)
  · exact Eq.refl (poolFns.map fun f ↦ some f.1)
  · exact Eq.refl (proveFns.map fun f ↦ some f.1)
  · exact Eq.refl (runtimeFns.map fun f ↦ some f.1)
  · exact Eq.refl (stdFns.map fun f ↦ some f.1)
  · exact Eq.refl (transcriptFns.map fun f ↦ some f.1)
  · exact Eq.refl (verifierFns.map fun f ↦ some f.1)
  · exact Eq.refl (whirFns.map fun f ↦ some f.1)
  · exact Eq.refl (witnessFns.map fun f ↦ some f.1)

/-- **The environmental sites are in ingested functions**, each after its call. -/
theorem sites_ok : ∀ s ∈ envSites,
    ∃ f ∈ proverFunctions, siteIn s none none f.2 = true := by
  have hp : (ProverX64V3Clmul.Pool.ParallelPoolClosure02.entryLabel,
      ProverX64V3Clmul.Pool.ParallelPoolClosure02.code) ∈ proverFunctions := List.mem_flatten.mpr
    ⟨poolFns, List.mem_of_getElem? (i := 8) rfl, List.mem_of_getElem? (i := 12) rfl⟩
  have hr : (ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.entryLabel,
      ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code) ∈ proverFunctions := List.mem_flatten.mpr
    ⟨isaFns, List.mem_of_getElem? (i := 4) rfl, List.mem_of_getElem? (i := 25) rfl⟩
  have he : (ProverX64V3Clmul.Runtime.StdioEprint.entryLabel,
      ProverX64V3Clmul.Runtime.StdioEprint.code) ∈ proverFunctions := List.mem_flatten.mpr
    ⟨runtimeFns, List.mem_of_getElem? (i := 10) rfl, List.mem_of_getElem? (i := 56) rfl⟩
  intro s hs
  simp only [envSites, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact ⟨_, hp, by decide +kernel⟩
  · exact ⟨_, hr, by decide +kernel⟩
  · exact ⟨_, hr, by decide +kernel⟩
  · exact ⟨_, he, by decide +kernel⟩

/-- `handle_error` is ingested, and its code defines no other stop entry's label. -/
theorem handleError_fn : ∃ f ∈ proverFunctions, f.1 = handleErrorLabel ∧
    ∀ l ∈ envStopEntries.tail, (.label l : Directive) ∉ f.2 := by
  have hf : (ProverX64V3Clmul.Isa.RawVecHandleError.entryLabel,
      ProverX64V3Clmul.Isa.RawVecHandleError.code) ∈ proverFunctions := List.mem_flatten.mpr
    ⟨isaFns, List.mem_of_getElem? (i := 4) rfl, List.mem_of_getElem? (i := 36) rfl⟩
  have h : ProverX64V3Clmul.Isa.RawVecHandleError.code.all (fun d ↦
      match d with | .label l => !envStopEntries.tail.contains l | _ => true) = true := by decide +kernel
  refine ⟨_, hf, rfl, fun l hl hm ↦ ?_⟩
  have h := List.all_eq_true.mp h _ hm
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  exact h hl

theorem head_of {f : String × Program} (hf : f ∈ proverFunctions) :
    ∃ x rest, f.2 = .label f.1 :: .instr x :: rest := by
  obtain ⟨d, hd, hf⟩ := List.mem_flatten.mp hf
  have h : headLabel f.2 = some f.1 := List.map_inj_left.mp (heads_ok d hd) f hf
  unfold headLabel at h
  split at h
  · rename_i l x rest e
    rw [Option.some.injEq] at h
    exact ⟨x, rest, h ▸ e⟩
  · cases h

theorem siteIn_cons {s : EnvSite} {p2 p1 : Option Directive} {d : Directive} {ds : List Directive}
    (h : siteIn s p2 p1 (d :: ds) = true) :
    (d = .label s.ret ∧ okBefore p2 p1 s = true) ∨ siteIn s p1 (some d) ds = true := by
  cases d with
  | label l =>
    simp only [siteIn, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    exact h.imp (fun h ↦ ⟨congrArg _ h.2, h.1⟩) id
  | instr _ | byteArray _ | word _ _ | align _ _ | nop _ | nops _ => exact .inr (by simpa only [siteIn] using h)

theorem siteIn_spec {s : EnvSite} : ∀ {ds : List Directive} {p2 p1 : Option Directive}, siteIn s p2 p1 ds = true →
    ∃ r : Nat, ds[r]? = some (.label s.ret) ∧
      okBefore (match r with | 0 => p2 | 1 => p1 | r + 2 => ds[r]?) (match r with | 0 => p1 | r + 1 => ds[r]?) s = true
  | [], _, _, h => by simp [siteIn] at h
  | d :: ds, p2, p1, h => by
    rcases siteIn_cons h with ⟨e, h0⟩ | h1
    · exact ⟨0, by rw [e]; rfl, h0⟩
    · obtain ⟨r, hr, hb⟩ := siteIn_spec h1
      refine ⟨r + 1, by simpa using hr, ?_⟩
      match r, hb with
      | 0, hb => simpa using hb
      | 1, hb => simpa using hb
      | r + 2, hb => simpa using hb

theorem callLabel?_eq {d : Directive} {l : Label} (h : callLabel? d = some l) :
    d = .instr (.regular .W64 .W64 (.call (.rel (.sub (.label l) .after_current_instruction)))) := by
  unfold callLabel? at h
  split at h
  · rw [Option.some.injEq] at h
    rw [h]
  · cases h

theorem isUd2_eq {d : Directive} (h : isUd2 d = true) : d = .instr (.regular .W64 .W64 .ud2) := by
  unfold isUd2 at h
  split at h
  · rfl
  · cases h

/-! ## One call -/

/-- The directive at `c` of a placed function, and the rest of the function, sit in the program. -/
theorem infix_at [Host] {F : List Directive} {k c : Nat} {d : Directive} (hP : Placed F k) (hd : F[c]? = some d) :
    (d :: F.drop (c + 1)).IsInfixAt Host.prog (k + c) := by
  obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.mp hd
  have h : (F.drop c).IsInfixAt F c := ⟨[], List.append_nil _⟩
  rw [List.drop_eq_getElem_cons hc] at h
  exact h.trans hP.1 (List.cons_ne_nil _ _)

/-- **`callq l` is one machine step**: the return address pushed, and the machine at `l`. -/
theorem call_step1 [Host] {k : Nat} {l : Label} {p : Program}
    (hdp : (Kraken.Directive.instr (.regular .W64 .W64
      (.call (.rel (.sub (.label l) .after_current_instruction)))) :: p).IsInfixAt Host.prog k)
    {m : MachineData} (hmap : Mapped m.dmem (rspOf m - 8#64) 8) :
    step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st = ⟨pushRet m (Host.addrOf (k + 1)), Kraken.label! l⟩) := by
  apply step1_of_interp hdp
  simp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp,
    Kraken.Effects.All, ConstExpr.interp!]
  unfold MachineData.store
  rw [Kraken.Effects.All_require_write_access]
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (loadInt_isSome_of_get? m.dmem _ 8 hmap)
  have hb : Width.W64.bytesv = 8#64 := rfl
  simp only [hb]
  rw [show rspOf m = m.regs.get64 .rsp from rfl] at hy
  simp only [Width.bytes, hy, Kraken.Effects.All, int64_add_sub_cancel, Int64.ofBitVec_toBitVec]
  rfl

/-! ## The host with further sections -/

variable {elfBytes : ByteArray} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

/-- **An accepted layout places every ingested function**, with any further sections. -/
theorem allPlaced_ext (hX : lay.structuralOkExt proverX64ElfSpec X = true) :
    @AllPlaced (mkX64HostExt proverX64ElfSpec lay X hX) := by
  intro f hf
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
  obtain ⟨k, hk, -⟩ := X64ElfLayout.structuralOkExt_addrOf proverX64ElfSpec lay X hX hi
  exact ⟨k, hk⟩

/-- **An accepted ELF puts the relocated tables and the statics where the code needs them**, with any further
sections. -/
theorem linkedPlaces_ext (hok : verifyX64Elf proverX64ElfSpec elfBytes lay = .ok ())
    (hX : lay.structuralOkExt proverX64ElfSpec X = true) :
    @LinkedPlaces (@instLabelsOfHost (mkX64HostExt proverX64ElfSpec lay X hX)) :=
  letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
  { near := relro_near hok hX, placed := relro_placed hok hX, apart := relro_apart hok hX,
    statics := statics_pos hok hX }

/-- **Two ingested functions of different names are at different addresses.** -/
theorem functions_apart (hX : lay.structuralOkExt proverX64ElfSpec X = true) {f g : String × Program}
    (hf : f ∈ proverFunctions) (hg : g ∈ proverFunctions) (hne : f.1 ≠ g.1) :
    letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
    Kraken.label! f.1 ≠ Kraken.label! g.1 := by
  obtain ⟨x, rest, e⟩ := head_of hf
  obtain ⟨y, rest', e'⟩ := head_of hg
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
  exact structuralOkExt_codeHeads_ne hX (i := i) (j := j) hi hj e e' (x := x) (x' := y)
    (e ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)) (e' ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)) hne

theorem handleError_mem : handleErrorLabel ∈ proverFunctions.map (·.1) := by
  obtain ⟨f, hf, e, -⟩ := handleError_fn
  exact List.mem_map.mpr ⟨f, hf, e⟩

theorem tail_ne_handleError : ∀ l ∈ envStopEntries.tail, l ≠ handleErrorLabel := by decide +kernel

/-- (R)'s claim about the site `s`. -/
def SiteCall [Host] (s : EnvSite) : Prop :=
  ∃ k,
    Host.prog[k]? = some (.instr (.regular .W64 .W64
      (.call (.rel (.sub (.label s.entry) .after_current_instruction))))) ∧
    Host.addrOf (k + 1) = Kraken.label! s.ret - Int64.ofNat s.back ∧
    ∀ st : MachineState, st.pc = Host.addrOf k →
      8 ≤ (rspOf st.data).toNat → Mapped st.data.dmem (rspOf st.data - 8#64) 8 →
      step1 Host.exe st (fun st' ↦ AtEnvSite st' s)

/-- **An environmental site in the ingested code**: the call before its return label. -/
theorem site_call (hok : verifyX64Elf proverX64ElfSpec elfBytes lay = .ok ())
    (hX : lay.structuralOkExt proverX64ElfSpec X = true) {s : EnvSite}
    {f : String × Program} (hf : f ∈ proverFunctions) (hw : siteIn s none none f.2 = true) :
    @SiteCall (mkX64HostExt proverX64ElfSpec lay X hX) s := by
  letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
  obtain ⟨k, hP, -, hud⟩ := verifyX64Elf_ud2SizeExt hok X hX (i := i) hi
  replace hP : Placed proverFunctions[i].2 k := hP
  obtain ⟨r, hr, hb⟩ := siteIn_spec hw
  have hret : Kraken.label! s.ret = Host.addrOf (k + r) := hP.label hr
  -- the call at the function's directive `c`, whose next directive is at the site's return address
  suffices h : ∃ c d, proverFunctions[i].2[c]? = some d ∧ callLabel? d = some s.entry ∧
      Host.addrOf (k + c + 1) = Kraken.label! s.ret - Int64.ofNat s.back by
    obtain ⟨c, d, hc, hd, ha⟩ := h
    rw [callLabel?_eq hd] at hc
    have hinf := infix_at hP hc
    refine ⟨k + c, hinf.cons.1, ha, fun st hpc _ hmap ↦ ?_⟩
    obtain ⟨m, pc⟩ := st
    dsimp only at hpc hmap
    subst hpc
    refine step1_mono (call_step1 hinf hmap) fun st' e ↦ ?_
    subst e
    exact ⟨rfl, (retOf_pushRet _ _).trans ha⟩
  unfold okBefore at hb
  split at hb
  · rename_i h0
    match r, hr, hb, hret with
    | 0, _, hb, _ => simp at hb
    | c + 1, _, hb, hret =>
      dsimp only at hb
      rw [beq_iff_eq, Option.bind_eq_some_iff] at hb
      obtain ⟨d, hc, hd⟩ := hb
      refine ⟨c, d, hc, hd, ?_⟩
      rw [h0, hret, ← Nat.add_assoc]
      exact (Int64.sub_zero _).symm
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
    obtain ⟨h2, hu, hb⟩ := hb
    match r, hr, hu, hb, hret with
    | 0, _, hu, _, _ => simp at hu
    | 1, _, _, hb, _ => simp at hb
    | c + 2, _, hu, hb, hret =>
      dsimp only at hu hb
      rw [Option.bind_eq_some_iff] at hb
      obtain ⟨d, hc, hd⟩ := hb
      rw [Option.map_eq_some_iff] at hu
      obtain ⟨u, hu, hu'⟩ := hu
      rw [isUd2_eq hu'] at hu
      refine ⟨c, d, hc, hd, ?_⟩
      have h := hud (c + 1) hu
      rw [h2, hret, show k + (c + 2) = k + (c + 1) + 1 from rfl, h, show k + c + 1 = k + (c + 1) from rfl]
      exact (Int64.add_sub_cancel _ _).symm

/-- **The linked-ELF statement from the end statements.** -/
public theorem linked_of {S Sw frames : Nat} (hth : Theorems S Sw frames) : LinkedElfTheorems S Sw frames := by
  intro elfBytes lay hok X hX
  letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
  have hP : AllPlaced := allPlaced_ext hX
  have hL : LinkedPlaces := linkedPlaces_ext hok hX
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, linkedTlsLayout_of_verify hok hX, hth.proveCorrect hP hL,
    hth.executeCorrect hP hL⟩
  · -- `simp` reads the field off the spec: unifying by unfolding would evaluate `proverRodata`.
    have h := structuralOkExt_rodata hX
    rw [show proverX64ElfSpec.rodataSecs = proverRodata ++ proverRelroLocals by simp only [proverX64ElfSpec]] at h
    intro j hj
    have h := h j (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hj] at h
  · have h := structuralOkExt_relro hX
    rw [show proverX64ElfSpec.relroSecs = proverRelro ++ proverStaticTargets by simp only [proverX64ElfSpec]] at h
    intro j hj
    have h := h j (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hj] at h
  · have h := structuralOkExt_data hX
    rw [show proverX64ElfSpec.dataSecs = proverData by simp only [proverX64ElfSpec]] at h
    exact h
  · intro l hl hm
    obtain ⟨f, hf, e⟩ := List.mem_map.mp handleError_mem
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
    rw [← e]
    exact functions_apart hX hf hg fun h ↦ tail_ne_handleError _ hl (h ▸ e)
  · intro s hs hm f hf hn
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
    exact functions_apart hX hf hg fun h ↦ hn (h ▸ hs)
  · intro s hs
    obtain ⟨f, hf, hw⟩ := sites_ok s hs
    exact site_call hok hX hf hw

/-! ## What the restriction leaves to the condition on the runtime -/

/-- **Every listed stop, from the condition on the runtime.** On the host of a `LinkedRuntimeInstance`,
`LinkedElfTheorems`' three conjuncts about stops hold as they stood before they were restricted to the stops that
ingested functions define: `handle_error`'s address is no other stop entry's, and no other ingested function's entry
is at ANY listed stop's address; and each environmental site is a call as (R) states. The first two take `StopsApart`,
a condition on the runtime, for the stops that no ingested function defines. -/
public theorem stops_of_instance {S Sw frames : Nat} (hth : LinkedElfTheorems S Sw frames)
    (hok : verifyX64Elf proverX64ElfSpec elfBytes lay = .ok ())
    {hX : lay.structuralOkExt proverX64ElfSpec X = true} {bias : Nat} {loaded : Label → Option Nat}
    (h : LinkedRuntimeInstance elfBytes lay X hX bias loaded) :
    letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
    (∀ l ∈ envStopEntries.tail, Kraken.label! handleErrorLabel ≠ Kraken.label! l) ∧
    (∀ s ∈ ProverAsm.Runtime.stopEntries ++ envStopEntries, ∀ f ∈ proverFunctions,
      f.1 ∉ ProverAsm.Runtime.stopEntries ++ envStopEntries → Kraken.label! f.1 ≠ Kraken.label! s) ∧
    (∀ s ∈ envSites, ∃ k,
      Host.prog[k]? = some (.instr (.regular .W64 .W64
        (.call (.rel (.sub (.label s.entry) .after_current_instruction))))) ∧
      Host.addrOf (k + 1) = Kraken.label! s.ret - Int64.ofNat s.back ∧
      ∀ st : MachineState, st.pc = Host.addrOf k →
        8 ≤ (rspOf st.data).toNat → Mapped st.data.dmem (rspOf st.data - 8#64) 8 →
        step1 Host.exe st (fun st' ↦ AtEnvSite st' s)) := by
  letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
  obtain ⟨-, -, -, hS, -, hR, -⟩ := hth elfBytes lay hok X hX
  obtain ⟨-, -, hdef, -, -, -, -, -, -, -, hA1, hA2⟩ := h
  refine ⟨fun l hl ↦ ?_, fun s hs f hf hn ↦ hA1 f.1 (List.mem_append_left _ (List.mem_map_of_mem hf)) hn s hs,
    hR⟩
  by_cases hm : l ∈ proverFunctions.map (·.1)
  · exact hS l hl hm
  -- `l` stands in a section other than `handle_error`'s, whose first instruction is at `handle_error`'s address
  intro heq
  have hstop : l ∈ proverStops := List.mem_append_right _ (List.mem_of_mem_tail hl)
  have hext : l ∈ proverLinkedExtLabels := by
    unfold proverLinkedExtLabels
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_tail hl))
  obtain ⟨sec, hsec, hlab⟩ := exists_labelSec (hdef l hext)
  obtain ⟨n, -, hPn⟩ := structuralOkExt_placedAt hX hsec
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hlab
  have hlj := hPn.label hj
  have hprogj := hPn.1.getElem?_of hj rfl
  obtain ⟨f, hf, e, hno⟩ := handleError_fn
  obtain ⟨x, rest, hfe⟩ := head_of hf
  obtain ⟨i, hi, hfi⟩ := List.mem_iff_getElem.mp hf
  obtain ⟨sf, hsf, hsfp⟩ := exists_codeSec hX (i := i) hi
  replace hsfp : sf.prog = f.2 := hsfp.trans (congrArg Prod.snd hfi)
  obtain ⟨m, hm', hPm⟩ := structuralOkExt_placedAt hX hsf
  rw [hsfp] at hPm
  have h0 : f.2[0]? = some (.label f.1) := by rw [hfe]; rfl
  have h1 : f.2[1]? = some (.instr x) := by rw [hfe]; rfl
  have hl0 := hPm.label h0
  have hp0 := hPm.1.getElem?_of h0 rfl
  have hp1 := hPm.1.getElem?_of h1 rfl
  generalize hO : flatOffsetOf (lay.sortedSectionsExt proverX64ElfSpec X) m = O at hl0 hp0 hp1 hPm
  -- the label takes no byte
  have hsucc : Host.addrOf (O + 0 + 1) = Host.addrOf (O + 0) := by
    rw [Host.addrOf_succ hp0]
    simp only [Kraken.Layout.size, hp0]
    exact Int64.add_zero _
  have hin := hA2 l hstop _ hprogj (O + 1) (by rw [← hlj, ← heq, ← e, hl0]; exact hsucc)
    (fun l' hl' ↦ by rw [hp1] at hl'; cases hl') m
    ⟨sf, hm', by omega, by rw [hO, hsfp, hfe]; simp only [List.length_cons]; omega⟩
  obtain ⟨sec', hs', hlo, hhi⟩ := hin
  rw [hm', Option.some.injEq] at hs'
  subst hs'
  rw [hO] at hlo hhi
  rw [hsfp] at hhi
  -- so `handle_error`'s code defines `l`
  refine hno l hl ?_
  generalize flatOffsetOf (lay.sortedSectionsExt proverX64ElfSpec X) n + j = q at hprogj hlo hhi
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hlo
  have ht : t < f.2.length := by omega
  have h2 := hPm.1.getElem?_of (List.getElem?_eq_getElem ht) rfl
  rw [hprogj, Option.some.injEq] at h2
  rw [h2]
  exact List.getElem_mem ht

end ProverAsm.Statement.X64
