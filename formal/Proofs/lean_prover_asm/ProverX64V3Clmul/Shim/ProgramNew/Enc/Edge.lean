module

public import ProverX64V3Clmul.Shim.ProgramNew.Enc.Check
public import ProverX64V3Clmul.Shim.ProgramNew.Enc.Instr

/-!
# The encode loop's edges, generically

`F_next`: a leaf that writes the frame only, at a cut `B` under ghosts `σ` that keep the loop's
(`nextOk`), carries `Core` over. `cond_of_mem`: a condition of a taken path holds. `once_eval`,
`built_of_once`: the arm's test of `TABLES`' `Once` word.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Enc

open ProverAsm.Commit.X64 (toNat_sub_ofNat)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverAsm.Model.Execute (Op RHint)
open ProverX64V3Clmul.Shim.ProgramNew

set_option Elab.async false

@[expose] public section

/-! ## Ghosts -/

/-- A ghost no pair of `σ` names is its own. -/
theorem sv_of_none {σ : List (Nat × Sym)} {q : Nat} (h : ∀ p ∈ σ, p.1 ≠ q) : sv σ q = .var q := by
  unfold sv
  rw [List.lookup_eq_none_iff.mpr fun p hp => bne_iff_ne.mpr (Ne.symm (h p hp))]
  rfl

theorem keepsCore_spec {σ : List (Nat × Sym)} (h : keepsCore σ = true) {q : Nat} (h1 : 30 ≤ q)
    (h2 : q < 56) : sv σ q = .var q := by
  refine sv_of_none fun p hp he => ?_
  have := List.all_eq_true.mp h p hp
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  omega

/-- A 4-byte word is below `2^32`. -/
theorem wordOf4_lt (d : DataMem) (a : BitVec 64) : wordOf d a 4 < 2 ^ 32 := by
  rw [ProverAsm.Runtime.LibcWitness.wordOf_eq_ofBytes]
  have := natOfBytes_lt ((List.range 4).map fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0)
  simpa using this

/-- An edge's writes lie in its ranges. -/
theorem edge_writes {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {Sy : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOk2 σ A B p Sy lim = true) :
    writesWithin Sy lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

/-- A condition of a taken path holds, by membership. -/
theorem cond_of_mem' [Kraken.Labels] {env : Env} {cs : List (SBool × Bool)} (h : CondsOk env cs)
    {c : SBool × Bool} (hc : c ∈ cs) : c.1.eval env = c.2 := by
  induction cs with
  | nil => cases hc
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.mp hc with rfl | hm
    · exact h1
    · exact ih h2 hm

/-- A condition of a taken path holds. -/
theorem cond_of_mem [Kraken.Labels] {env : Env} {cs : List (SBool × Bool)} (h : CondsOk env cs)
    {c : SBool} {b : Bool} (hc : cs.contains (c, b) = true) : c.eval env = b := by
  induction cs with
  | nil => cases hc
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.mp (List.contains_iff_mem.mp hc) with rfl | hm
    · exact h1
    · exact ih h2 (List.contains_iff_mem.mpr hm)

/-- The arm's test of `TABLES`' `Once` word. -/
theorem once_eval [Kraken.Labels] (env : Env) (h8 : env.base 8 = addrOf gPowTablesLabel) :
    onceC.eval env = !(wordOf env.mem0 (addrOf gPowTablesLabel + 48#64) 4 == 0) := by
  show (!(CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 8 48 4) (env.load 8 48 4))
    (BitVec.ofNat 64 0))) = _
  rw [env_load, h8]
  have hlt : wordOf env.mem0 (addrOf gPowTablesLabel + 48#64) 4 < 2 ^ 32 := wordOf4_lt _ _
  generalize wordOf env.mem0 (addrOf gPowTablesLabel + 48#64) 4 = w at hlt ⊢
  simp only [CmpOp.apply, BinOp.apply, low, ext, BitVec.and_self]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp at this
    omega
  · intro h
    subst h
    rfl

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

theorem stop_retOk {A : Cut2} {k : Nat} {g : Nat → BitVec 64} {d : MachineData} {lf : Leaf}
    (h : retOkB A lf = true) : lf.stop.RetOk (A.envAt k g d) k := by
  unfold retOkB at h
  unfold Stop.RetOk
  split
  · rename_i heq
    rw [heq] at h
    rw [beq_iff_eq.mp h]
    rfl
  · rename_i heq
    rw [heq] at h
    rw [beq_iff_eq.mp h]
    rfl
  · trivial

/-- **A walk from a cut of the loop**, its leaves checked by `C`: each leaf's continuation. -/
theorem walk_leaves (hr : r.Ok rt S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At S A P g st) {lv : List Leaf}
    (hw : run ProverX64V3Clmul.Isa.ProgramNew.code ProverX64V3Clmul.Isa.ProgramNew.jumpTargets
      encCuts A.i A.S = some lv)
    {C : Leaf → Bool} (hall : lv.all (fun lf ↦ retOkB A lf && C lf) = true)
    {R : MachineState → Prop}
    (hleaf : ∀ lf, C lf = true → ∀ st', lf.Holds (A.envAt r.k g st.data) r.k st' →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have h := List.all_eq_true.mp hall
  refine At2.walk hr.1 hA hw (allOf_of_forall fun lf hl => stop_retOk ?_)
    (allOf_of_forall fun lf hl => hleaf lf ?_)
  · exact (Bool.and_eq_true _ _ ▸ h lf hl).1
  · exact (Bool.and_eq_true _ _ ▸ h lf hl).2

/-! ## A leaf at a cut, writing the frame only -/

/-- **A leaf at a cut that writes the frame only**, under ghosts `σ` that keep the loop's: `Core`
carries over. -/
theorem F_next (hr : r.Ok rt S) (hS : fsz ≤ S) {A B : Cut2}
    {Pa : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : r.At S A Pa g st) {pc j : Nat} (hcore : Core rt r pc j g st.data)
    (hc0 : A.rs[0]? = some (17, fsz + 8)) {Sy : SState}
    (hm : Match (A.envAt r.k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (r.k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} (hok : nextOk σ A B p Sy = true)
    (hfr : Fresh2 r.m0 st'.data (Out r.σ0 S r.m0) B (gOf σ (A.envAt r.k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt r.k (gOf σ (A.envAt r.k g st.data)) st'.data) =
      (B.envAt r.k (gOf σ (A.envAt r.k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt r.k (gOf σ (A.envAt r.k g st.data)) st'.data)).toNat < q.2)
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP : Core rt r pc j (gOf σ (A.envAt r.k g st.data)) st'.data →
      P' (gOf σ (A.envAt r.k g st.data)) st'.data) :
    r.At S B P' (gOf σ (A.envAt r.k g st.data)) st' := by
  simp only [nextOk, Bool.and_eq_true] at hok
  obtain ⟨⟨he, hcov⟩, hk⟩ := hok
  have hw : writesWithin Sy limF = true := by
    simp only [edgeOk2, Bool.and_eq_true] at he
    exact he.1.1.2
  refine At2.next hA hm hpc he hfr hal hbd
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov h)) .inr)
    (hP (core_leaf hr.2 hS hA hc0 hm hw rfl hcore fun i h1 h2 => ?_))
  show (sv σ i).eval _ = _
  rw [keepsCore_spec hk h1 h2]
  rfl

/-! ## `TABLES`' `Once` word -/

/-- `TABLES`' region (`8`) at a cut of the loop. -/
theorem base8 {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S c P g st) (h8 : c.rs[8]? = some (23, 56))
    (hl : c.labels = labsIdx) :
    (c.envAt r.k g st.data).base 8 = addrOf gPowTablesLabel := by
  rw [Env.base_eq (n := 56) (b := g 23) (by show (c.regions g)[8]? = _; rw [Cut.regions_get, h8]; rfl)]
  exact base_ghost hA h8 (by rw [hl]; rfl)


end

end

end ProverX64V3Clmul.Shim.ProgramNew.Enc
