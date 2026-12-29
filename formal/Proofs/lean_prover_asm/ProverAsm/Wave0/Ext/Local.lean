import ProverAsm.Wave0.Ext.Step
import Elf.X64.Sym.Cfg.Acc
import Elf.X64.Sym.Cfg.Step1

/-!
# A function's own code under the new step (a held proposal, untrusted)

The proofs of the prover's code turn a run of its own instructions into a run of another step relation by a rule for
EVERY state (`Conf.lift`). `stepX` has no such rule: at a relaxed access the model's `leaq` is no step of the process.
`stepL K Rd Wr` is `step1Acc Rd Wr` at the directives of `K` only. The executor's soundness gives it for a block of `K`
(`exec_soundL`), and `lift_ext` takes it to `stepXA` for a function with no relaxed access.
-/

namespace Wave0.External

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64 Wave0.Host

section
variable [_root_.Host] {K : Nat → Prop} {Rd Wr : BitVec 64 → Prop} {env : Env}

/-- `step1Acc Rd Wr` at a directive of `K` with bytes. -/
def stepL (K : Nat → Prop) (Rd Wr : BitVec 64 → Prop) (s : MachineState) (P : MachineState → Prop) : Prop :=
  (∃ i, K i ∧ 0 < _root_.Host.layout.size i ∧ s.pc = _root_.Host.addrOf i) ∧ step1Acc Rd Wr _root_.Host.exe s P

/-- `Host.eventually_of_interpE` for a directive of `K`. -/
theorem interp_L {k : Nat} (hK : K k) {d : Directive} {p : Program}
    (hdp : (d :: p).IsInfixAt _root_.Host.prog k) {post : MachineState → Prop} {s : MachineData}
    (h : (d.interp s ⟨_root_.Host.addrOf k, _root_.Host.addrOf (k + 1)⟩
      (fun s' => .done ⟨s', _root_.Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).AllEnv env post) :
    Eventually (stepL K env.Rd env.Wr) post ⟨s, _root_.Host.addrOf k⟩ := by
  have hd := hdp.cons.1
  have hsucc := _root_.Host.addrOf_succ hd
  match hsize : _root_.Host.layout.size k with
  | 0 =>
    apply Eventually.done
    have haddr : _root_.Host.addrOf (k + 1) = _root_.Host.addrOf k := by simpa [hsize] using hsucc
    simpa [haddr, inert_of_size_zero hd hsize _ ⟨_, _⟩ rfl, Kraken.Effects.AllAcc] using h
  | _ + 1 =>
    refine .step _ post ⟨⟨k, hK, by omega, rfl⟩, ?_⟩ fun _ => .done _
    unfold step1Acc Executable.step
    dsimp only
    rw [show _root_.Host.exe = _root_.Host.prog.toExecutable from rfl,
      Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := _root_.Host.prog)
        (_root_.Host.directivesAtAddress_addrOf hd (by grind only))]
    simp only [Directives.interp, hsucc, hsize] at h ⊢
    exact h

/-- `Sym.stepD_okE` for a directive of `K`. -/
theorem stepD_L {d : Directive} {p : Program} {k : Nat} (hK : K k) (hdp : (d :: p).IsInfixAt _root_.Host.prog k)
    {S S' : SState} {x : Exit} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : stepD d S = some (S', x))
    (hret : ∀ l, x = .call l → env.ret = (_root_.Host.addrOf k.succ).toBitVec) :
    Eventually (stepL K env.Rd env.Wr) (fun st => Match env S' st.data ∧
      PcOk env x (_root_.Host.addrOf k.succ) st) ⟨m, _root_.Host.addrOf k⟩ := by
  apply interp_L hK hdp
  cases d with
  | label l =>
    cases h
    exact done_fall (p := ⟨_root_.Host.addrOf k, _root_.Host.addrOf k.succ⟩) hm
  | instr i =>
    cases i with
    | regular aw w op =>
      cases aw with
      | W64 => exact stepOp_ok op S S' x m ⟨_root_.Host.addrOf k, _root_.Host.addrOf k.succ⟩ hwf hm h hret
      | _ => cases h
    | avx aw w op =>
      cases aw with
      | W64 => exact stepAvx_ok op S S' x m ⟨_root_.Host.addrOf k, _root_.Host.addrOf k.succ⟩ hwf hm h
      | _ => cases h
  | byteArray _ | word _ _ | nop _ | nops _ => cases h
  | align a pad =>
    obtain ⟨b, rfl⟩ : ∃ b, pad = some b := by
      cases pad with
      | none => cases h
      | some b => exact ⟨b, rfl⟩
    by_cases hb : b = 0x90
    · subst hb
      cases h
      simp only [Directive.interp]
      split
      · exact done_fall (p := ⟨_root_.Host.addrOf k, _root_.Host.addrOf k.succ⟩) hm
      · split
        · exact done_fall (p := ⟨_root_.Host.addrOf k, _root_.Host.addrOf k.succ⟩) hm
        · exact done_fall (p := ⟨_root_.Host.addrOf k, _root_.Host.addrOf k.succ⟩) hm
    · simp [stepD, hb] at h

/-- **The executor's soundness for a block of `K`** (`Sym.exec_soundE`). -/
theorem exec_soundL {ds : List Directive} {k : Nat} (hK : ∀ j < ds.length, K (k + j)) (hk : ds.IsInfixAt _root_.Host.prog k)
    {S S' : SState} {x : Exit} (hx : exec ds S = some (S', x)) (hwf : env.WFRo)
    (hret : ∀ l, x = .call l → env.ret = (_root_.Host.addrOf (k + ds.length)).toBitVec)
    {m : MachineData} (hm : Match env S m) :
    Eventually (stepL K env.Rd env.Wr) (fun st => Match env S' st.data ∧
      PcOk env x (_root_.Host.addrOf (k + ds.length)) st) ⟨m, _root_.Host.addrOf k⟩ := by
  induction ds generalizing k S m with
  | nil =>
    cases hx
    exact Eventually.done _ ⟨hm, rfl⟩
  | cons d ds ih =>
    have hd' := hk.cons
    cases hd : stepD d S with
    | none => simp [exec, hd] at hx
    | some r =>
      obtain ⟨S₁, x₁⟩ := r
      cases x₁ with
      | fall =>
        simp only [exec, hd] at hx
        have hlen : k + 1 + ds.length = k + (d :: ds).length := by
          simp [Nat.add_assoc, Nat.add_comm 1]
        refine eventually_trans _ _ _ _ (stepD_L (hK 0 (by simp)) hk hwf hm hd nofun) fun st ⟨hm₁, hpc⟩ => ?_
        obtain ⟨m₁, pc⟩ := st
        simp only [PcOk] at hpc
        subst hpc
        have := ih (fun j hj => by
          have := hK (j + 1) (by simp; omega)
          rwa [show k + (j + 1) = k + 1 + j by omega] at this) hd'.2 hx (by rw [hlen]; exact hret) hm₁
        rwa [hlen] at this
      | _ =>
        cases ds with
        | cons _ _ => simp [exec, hd] at hx
        | nil =>
          simp only [exec, hd, Option.some.injEq, Prod.mk.injEq] at hx
          obtain ⟨rfl, rfl⟩ := hx
          exact stepD_L (hK 0 (by simp)) hk hwf hm hd hret

theorem stepL_mono {Rd' Wr' : BitVec 64 → Prop} (hR : ∀ q, Rd q → Rd' q) (hW : ∀ q, Wr q → Wr' q) (s : MachineState)
    (P : MachineState → Prop) (h : stepL K Rd Wr s P) : stepL K Rd' Wr' s P :=
  ⟨h.1, Kraken.Effects.AllAcc.mono hR hW h.2⟩

/-- `Sym.exec_soundAcc` for a block of `K`. -/
theorem exec_soundAccL {ds : List Directive} {k : Nat} (hK : ∀ j < ds.length, K (k + j))
    (hk : ds.IsInfixAt _root_.Host.prog k) {S S' : SState} {x : Exit} (hx : exec ds S = some (S', x)) (hwf : env.WFRo)
    (hret : ∀ l, x = .call l → env.ret = (_root_.Host.addrOf (k + ds.length)).toBitVec)
    {m : MachineData} (hm : Match env S m)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n, Rd (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      r ∉ env.roRegions → ∀ i < n, Wr (b + BitVec.ofNat 64 i)) :
    Eventually (stepL K Rd Wr) (fun st => Match env S' st.data ∧
      PcOk env x (_root_.Host.addrOf (k + ds.length)) st) ⟨m, _root_.Host.addrOf k⟩ :=
  (exec_soundL hK hk hx hwf hret hm).of_imp (stepL_mono (Env.rd_sub hRd) (Env.wr_sub hWr))

/-! ## The lift for a function with no relaxed access -/

/-- `leaq l(%rip), %rdi`: how a thread-local pair begins. -/
def isRdiLea : Directive → Bool
  | .instr (.regular .W64 .W64 (.lea (.low .rdi .W64) { base := some .rip, idx := none, disp := .sub (.label _) _ })) => true
  | _ => false

/-- `callq __tls_get_addr@PLT`: how it ends. -/
def isTlsCall : Directive → Bool
  | .instr (.regular .W64 .W64 (.call (.rel (.sub (.label l) _)))) => l == "__tls_get_addr@PLT"
  | _ => false

/-- No thread-local pair begins in the function. -/
def noPair (code : List Directive) : Bool :=
  (List.range code.length).all fun j => !((code[j]?).any isRdiLea && (code[j + 1]?).all isTlsCall)

/-- **No external entry is in the `n` directives from `k`**: where the function's own code steps there is none. -/
def Clear (E : Table) (k n : Nat) : Prop :=
  ∀ i, k ≤ i → i < k + n → (∃ d P, step1 _root_.Host.exe ⟨d, _root_.Host.addrOf i⟩ P) → ∀ c, ¬ AtEntry E (_root_.Host.addrOf i) c

/-- It holds for every function if the host has no code at the entries (`noCodeAt` with `no_step`). -/
theorem clear_of_noCode {E : Table} (h : ∀ pc c, AtEntry E pc c → ∀ d P, ¬ step1 _root_.Host.exe ⟨d, pc⟩ P) (k n : Nat) :
    Clear E k n := fun _ _ _ ⟨d, P, hs⟩ c hc => h _ c hc d P hs

/-- Two directives with bytes are at two addresses. -/
theorem same_index {i j : Nat} {d d' : Directive} (hi : _root_.Host.prog[i]? = some d) (hj : _root_.Host.prog[j]? = some d')
    (h1 : 0 < _root_.Host.layout.size i) (h2 : 0 < _root_.Host.layout.size j)
    (h : _root_.Host.addrOf i = _root_.Host.addrOf j) : i = j := by
  have key : ∀ {i j : Nat} {d : Directive}, _root_.Host.prog[i]? = some d → 0 < _root_.Host.layout.size i →
      _root_.Host.addrOf i = _root_.Host.addrOf j → ¬ i < j := by
    intro i j d hd hs he hlt
    let e := _root_.Host.exe
    have hc : e.program[i]? = some { directive := d, size := _root_.Host.layout.size i } := by
      simp [e, _root_.Host.exe_getElem?, hd]
    have h1 : e.sizeBefore i = e.sizeBefore j := _root_.Host.sizeBefore_eq_of_addrOf_eq he
    have h2 := e.sizeBefore_mono (show i + 1 ≤ j from hlt)
    have h3 : e.sizeBefore (i + 1) = e.sizeBefore i + _root_.Host.layout.size i := by grind
    omega
  have a := key hi h1 h
  have b := key hj h2 h.symm
  omega

/-- The directives of a placed function. -/
def Own (k n i : Nat) : Prop := k ≤ i ∧ i < k + n

omit [_root_.Host] in
theorem own_block {k o n N : Nat} (h : o + n ≤ N) : ∀ j < n, Own k N (k + o + j) := fun j hj => by
  unfold Own
  omega

/-- **The rule for a function's own code**: a placed function with no relaxed access steps in `stepXA` as in
`step1Acc`. -/
theorem lift_ext {code : List Directive} {k : Nat} (hp : Placed code k) (hc : noPair code = true)
    {E : Table} (hE : Clear E k code.length) (tb : BitVec 64) (H : Halt → Prop)
    (s : MachineState) (P : MachineState → Prop) (h : stepL (Own k code.length) Rd Wr s P) : stepXA E tb H Rd Wr s P := by
  obtain ⟨⟨i, hi, hs, hpc⟩, h⟩ := h
  refine .inr (.inr ⟨fun next ⟨k', ld, hk, e, _⟩ => ?_, fun c hn => ?_, h⟩)
  · have h2 := Wave0.LoadBind.prog_pair hk
    have h0 : _root_.Host.prog[k']? = some (.instr (.regular .W64 .W64 (.lea (.low .rdi .W64)
        { base := some .rip, idx := none, disp := .sub (.label ld) .after_current_instruction }))) := by
      have := congrArg (·[0]?) h2
      simpa [tlsPair, List.getElem?_take, List.getElem?_drop] using this
    have h0' : _root_.Host.prog[k' + 1]? = some (.instr (.regular .W64 .W64
        (.call (.rel (.sub (.label "__tls_get_addr@PLT") .after_current_instruction))))) := by
      have := congrArg (·[1]?) h2
      simpa [tlsPair, List.getElem?_take, List.getElem?_drop] using this
    have hj : i - k < code.length := by unfold Own at hi; omega
    have hcode : ∀ j, j < code.length → _root_.Host.prog[k + j]? = code[j]? := by
      intro j hj
      obtain ⟨t, ht⟩ := hp.1
      rw [← List.getElem?_drop, ← ht, List.getElem?_append_left hj]
    have hik : k + (i - k) = i := by unfold Own at hi; omega
    have h1 := hcode _ hj
    rw [hik, List.getElem?_eq_getElem hj] at h1
    obtain rfl := same_index h1 h0 hs (instr_size_pos h0) (hpc.symm.trans e)
    have hb := List.all_eq_true.mp hc (i - k) (List.mem_range.mpr hj)
    have hnext : (code[i - k + 1]?).all isTlsCall = true := by
      by_cases hl : i - k + 1 < code.length
      · rw [← hcode _ hl, ← Nat.add_assoc, hik, h0']
        rfl
      · rw [List.getElem?_eq_none (by omega)]
        rfl
    rw [← hcode _ hj, hik, h0, hnext] at hb
    simp [isRdiLea] at hb
  · obtain ⟨d, pc⟩ := s
    obtain rfl : pc = _ := hpc
    exact hE i hi.1 hi.2 ⟨d, P, Kraken.Effects.AllAcc.all h⟩ c hn

/-! ## A relaxed access, for a function that has one -/

/-- **At a relaxed access** the new step gives in one transition all that `TlsAccessSpec` gives of the model's call, for
the thread-locals at `tb` plus their offset. -/
theorem site_step {E : Table} {tb : BitVec 64} {H : Halt → Prop} {rt : Runtime} {S : Nat} {σ : RtState} {pc next : Int64} (hs : Site pc next)
    (hn : ∀ c, ¬ AtEntry E pc c) {m : MachineData} (hw : WordAt m.dmem tb 8 tb.toNat) (hpre : RtPre rt S σ m)
    (hdf : m.df = false) :
    Eventually (stepX E tb H) (fun st => st.pc = next ∧ rspOf st.data = rspOf m ∧ st.data.df = false ∧
      (∃ σ', RtPost rt S σ σ' (fun _ => False) m st.data ∧ σ'.live = σ.live) ∧ HoleKept m st.data ∧
      ∀ d, reg st.data .rax + tlsOff d = tb + tlsOff d) ⟨m, pc⟩ :=
  .step _ (fun st => st = afterSite tb next m) (.inl ⟨hn, next, hs, hw, rfl⟩) fun st h => .done _ (by
    subst h
    exact ⟨rfl, Wave0.LoadBind.relaxed_meets_access tb hpre hdf⟩)

end

end Wave0.External
