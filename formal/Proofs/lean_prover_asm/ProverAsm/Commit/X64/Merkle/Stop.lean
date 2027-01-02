module

public import Elf.X64.Sym.Cfg.Rt
public import ProverAsm.Runtime.X64.FailStop

/-!
# A call of a stop entry

`stop_of_run`: at a direct call of a panic or abort entry (`ProverAsm.Runtime.stopEntries`), with the 8
bytes below RSP data memory, the machine reaches the entry. The executor runs the call from the state that
knows only RSP, whose walk is the one call leaf (`hw`, a closed computation for each call site).
`fail_leaf_of`: at a call of `raw_vec::handle_error` with a nonzero alignment, the stop is `FailStop`, one of `AllocStop`.
-/

namespace ProverAsm.Commit.X64.Merkle

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

public section

variable [Host]

/-- The state at a call site that knows only RSP, 8 bytes above the one region. -/
@[expose] def stopS : SState := init [8] [(.rsp, .ptr 0 8)]

/-- **A call of a stop entry** reaches it. -/
theorem stop_of_run {code : List Directive} {k i : Nat} (hp : Placed code k) {jt : List (Nat × Nat)}
    {cs : List (SBool × Bool)} {S' : SState} {l : Label}
    (hw : run code jt [] i stopS = some [⟨cs, S', .call l (i + 1)⟩]) (hl : l ∈ stopEntries)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i))
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) (hlo : 8 ≤ (rspOf st.data).toNat) :
    Eventually (step1 Host.exe) AtStop st := by
  let env : Env := Env.ofMachine st.data [(rspOf st.data - 8#64, 8)] (fun _ => 0)
    (Host.addrOf (k + (i + 1))).toBitVec
  have hnw : NoWrap (rspOf st.data - 8#64) 8 := by
    unfold NoWrap
    have := (rspOf st.data).isLt
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
    omega
  have hall : AllOf (fun e : BitVec 64 × Nat => Mapped env.mem0 e.1 e.2 ∧ NoWrap e.1 e.2)
      env.regions := ⟨⟨hmap, hnw⟩, trivial⟩
  have hwf : env.WFRo := (Env.wf_of hall (List.pairwise_singleton _ _)).toWFRo
  have hm : Match env stopS st.data := match_init (fun r h => rfl) (fun r v h => by
      cases r <;> cases h
      show rspOf st.data = env.base 0 + BitVec.ofInt 64 8
      rw [Env.base_eq (env := env) (b := rspOf st.data - 8#64) (n := 8) rfl]
      rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]) rfl (fun r n h => by
        rcases r with _ | r
        · cases h; exact ⟨_, rfl⟩
        · simp at h)
    (fun l r h => by cases h) (fun x n h => by cases h) (fun x r o h => by cases h) rfl
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.mono (run_reaches hp hw hwf (fun lf h => by
    simp only [List.mem_singleton] at h
    subst h
    rfl) hm) fun st ⟨lf, hlf, h⟩ => ?_
  simp only [List.mem_singleton] at hlf
  subst hlf
  exact ⟨l, hl, h.2.2.1⟩

/-- **A call of an entry `l`** reaches it, with RDI as at the call. -/
theorem call_of_run {code : List Directive} {k i : Nat} (hp : Placed code k) {jt : List (Nat × Nat)}
    {cs : List (SBool × Bool)} {S' : SState} {l : Label}
    (hw : run code jt [] i stopS = some [⟨cs, S', .call l (i + 1)⟩]) (hr : S'.reg .rdi = some (.reg .rdi))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i))
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) (hlo : 8 ≤ (rspOf st.data).toNat) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Kraken.label! l ∧ reg st'.data .rdi = reg st.data .rdi) st := by
  let env : Env := Env.ofMachine st.data [(rspOf st.data - 8#64, 8)] (fun _ => 0)
    (Host.addrOf (k + (i + 1))).toBitVec
  have hnw : NoWrap (rspOf st.data - 8#64) 8 := by
    unfold NoWrap
    have := (rspOf st.data).isLt
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
    omega
  have hall : AllOf (fun e : BitVec 64 × Nat => Mapped env.mem0 e.1 e.2 ∧ NoWrap e.1 e.2)
      env.regions := ⟨⟨hmap, hnw⟩, trivial⟩
  have hwf : env.WFRo := (Env.wf_of hall (List.pairwise_singleton _ _)).toWFRo
  have hm : Match env stopS st.data := match_init (fun r h => rfl) (fun r v h => by
      cases r <;> cases h
      show rspOf st.data = env.base 0 + BitVec.ofInt 64 8
      rw [Env.base_eq (env := env) (b := rspOf st.data - 8#64) (n := 8) rfl]
      rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]) rfl (fun r n h => by
        rcases r with _ | r
        · cases h; exact ⟨_, rfl⟩
        · simp at h)
    (fun l r h => by cases h) (fun x n h => by cases h) (fun x r o h => by cases h) rfl
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.mono (run_reaches hp hw hwf (fun lf h => by
    simp only [List.mem_singleton] at h
    subst h
    rfl) hm) fun st ⟨lf, hlf, h⟩ => ?_
  simp only [List.mem_singleton] at hlf
  subst hlf
  exact ⟨h.2.2.1, h.1.regs .rdi _ hr⟩

/-- **`raw_vec::handle_error` called with a layout's alignment** `c` in RDI, from a walk's leaf with RSP 8 into region
0: the stop of a failed `Vec` allocation. -/
theorem fail_leaf_of {code : List Directive} {k i : Nat} (hp : Placed code k) {jt : List (Nat × Nat)}
    {cs : List (SBool × Bool)} {S' : SState}
    (hw : run code jt [] i stopS = some [⟨cs, S', .call rawVecHandleErrorLabel (i + 1)⟩])
    (hr : S'.reg .rdi = some (.reg .rdi)) {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {rel : Option (BitVec 64 → Prop)}
    (hA : At2 k m0 fsz Out H A P g st rel) {b : BitVec 64} {n : Nat}
    (h0 : (A.envAt k g st.data).regions[0]? = some (b, n)) (hn : 8 < n) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hrsp : S.reg .rsp = some (.ptr 0 8)) {c : Nat}
    (hrdi : S.reg .rdi = some (.lit c)) (hc : BitVec.ofNat 64 c ≠ 0) (href : Host.refuses) (hpc : st'.pc = Host.addrOf (k + i)) :
    Eventually (step1 Host.exe) FailStop st' := by
  have hnw := hA.wf.noWrap 0 b n h0
  have hrs : rspOf st'.data = b + 8#64 := by
    rw [show rspOf st'.data = _ from hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq h0]
    rfl
  have hb8 : (b + 8#64).toNat = b.toNat + 8 := toNat_add_ofNat b 8 (by omega)
  refine (call_of_run hp hw hr hpc (fun i hi => ?_) (by rw [hrs, hb8]; omega)).mono fun st ⟨h1, h2⟩ => ?_
  · rw [hrs, BitVec.add_sub_cancel]
    exact hm.kept_ro hA.wf _ (hA.wf.mapped 0 b n h0 i (by omega))
  · exact ⟨h1, by
      rw [h2, show reg st'.data .rdi = _ from hm.regs .rdi _ hrdi]
      exact hc, href⟩

/-- `fail_leaf_of` as one of the stops of a failed allocation. -/
theorem alloc_leaf_of {code : List Directive} {k i : Nat} (hp : Placed code k) {jt : List (Nat × Nat)}
    {cs : List (SBool × Bool)} {S' : SState}
    (hw : run code jt [] i stopS = some [⟨cs, S', .call rawVecHandleErrorLabel (i + 1)⟩])
    (hr : S'.reg .rdi = some (.reg .rdi)) {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {rel : Option (BitVec 64 → Prop)}
    (hA : At2 k m0 fsz Out H A P g st rel) {b : BitVec 64} {n : Nat}
    (h0 : (A.envAt k g st.data).regions[0]? = some (b, n)) (hn : 8 < n) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hrsp : S.reg .rsp = some (.ptr 0 8)) {c : Nat}
    (hrdi : S.reg .rdi = some (.lit c)) (hc : BitVec.ofNat 64 c ≠ 0) (href : Host.refuses) (hpc : st'.pc = Host.addrOf (k + i)) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∧ AllocStop st) st' :=
  (fail_leaf_of hp hw hr hA h0 hn hm hrsp hrdi hc href hpc).mono fun _ h => ⟨h.alloc.atStop, h.alloc⟩

end

end ProverAsm.Commit.X64.Merkle
