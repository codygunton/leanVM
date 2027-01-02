module

public import Elf.X64.Sym.WalkAcc

/-!
# A walk re-run with read-only bytes

The executor refuses a store that may hit `SState.roBytes` (`SState.storeAt`: the bytes of a constant-offset store
overlap one of them, or an indexed store's region has some) and reads the list nowhere else. A walk run from `S` with
the bytes `rb` read-only (`runRoB`: the run from `{S with roBytes := rb}`, its leaves' read-only bytes set back to `S`'s)
that succeeds witnesses that no step of the walk stores to those bytes: its steps write only the writable regions'
bytes outside `rb` (`Env.Wr` of the environment with `roBytes := rb`).

This is the region split done once, in the executor, rather than walk by walk: a walk whose environment holds a whole
block as one writable region (the `Pool`'s 640 bytes) shows, by re-running with the words other threads read as `rb`,
that it writes none of them.

- `run_reachesRoB`: `run_reachesAcc` with `Wr` holding only the writable bytes outside `rb`;
- `walk_thenRoB`, `walk_casesRoB`: `walk_thenAcc`, `walk_casesAcc` so.

Under `rb` the environment is `env` with `roBytes := rb`, whose symbolic values are `env`'s (`eval_withRoB`), so the state
`S` describes in `env` it describes there (`Match.withRoB`), and back.
-/

namespace NativeRustcX64.Sym

@[expose] public section

/-- A leaf with its state's read-only bytes `rb`. -/
def Leaf.withRoB (rb : List (Nat × Nat × Nat)) (lf : Leaf) : Leaf := { lf with S := { lf.S with roBytes := rb } }

/-- **The walk from `S` with the bytes `rb` read-only**, its leaves' read-only bytes set back to `S`'s. -/
def runRoB (code : List Directive) (jt : List (Nat × Nat)) (cuts : List Nat) (i : Nat) (S : SState)
    (rb : List (Nat × Nat × Nat)) (fuel : Nat := 100000) : Option (List Leaf) :=
  (run code jt cuts i { S with roBytes := rb } fuel).map (List.map (Leaf.withRoB S.roBytes))

end

public section

variable [Kraken.Labels] {env : Env} (rb : List (Nat × Nat × Nat))

mutual
/-- A symbolic value's value does not read the read-only bytes. -/
theorem eval_withRoB : ∀ s : Sym, s.eval { env with roBytes := rb } = s.eval env
  | .lit _ => rfl
  | .reg _ => rfl
  | .var _ => rfl
  | .ptr _ _ => rfl
  | .label _ => rfl
  | .load _ _ _ => rfl
  | .loadx r off idx n => by
    simp only [Sym.eval]
    rw [eval_withRoB idx]
    rfl
  | .retAddr => rfl
  | .vreg _ _ => rfl
  | .bin op w a b => by
    simp only [Sym.eval]
    rw [eval_withRoB a, eval_withRoB b]
  | .un op w a => by
    simp only [Sym.eval]
    rw [eval_withRoB a]
  | .tern op w a b c => by
    simp only [Sym.eval]
    rw [eval_withRoB a, eval_withRoB b, eval_withRoB c]
  | .ite c a b => by
    simp only [Sym.eval]
    rw [evalB_withRoB c, eval_withRoB a, eval_withRoB b]

/-- A symbolic boolean's value does not read the read-only bytes. -/
theorem evalB_withRoB : ∀ b : SBool, b.eval { env with roBytes := rb } = b.eval env
  | .lit _ => rfl
  | .not b => by
    simp only [SBool.eval]
    rw [evalB_withRoB b]
  | .and b c => by
    simp only [SBool.eval]
    rw [evalB_withRoB b, evalB_withRoB c]
  | .or b c => by
    simp only [SBool.eval]
    rw [evalB_withRoB b, evalB_withRoB c]
  | .beq b c => by
    simp only [SBool.eval]
    rw [evalB_withRoB b, evalB_withRoB c]
  | .ite c a b => by
    simp only [SBool.eval]
    rw [evalB_withRoB c, evalB_withRoB a, evalB_withRoB b]
  | .cmp op w a b => by
    simp only [SBool.eval]
    rw [eval_withRoB a, eval_withRoB b]
  | .msb w a => by
    simp only [SBool.eval]
    rw [eval_withRoB a]
  | .flagCF => rfl
  | .flagZF => rfl
  | .flagSF => rfl
  | .flagOF => rfl
end

variable {rb}

/-- **A state describes the machine with any read-only bytes**, the environment's and the state's the same. -/
theorem Match.withRoB {S : SState} {m : MachineData} (hm : Match env S m) :
    Match { env with roBytes := rb } { S with roBytes := rb } m where
  regs r v h := (hm.regs r v h).trans (eval_withRoB rb v).symm
  flags := by
    obtain ⟨h1, h2, h3, h4⟩ := hm.flags
    exact ⟨fun b hb => (h1 b hb).trans (evalB_withRoB rb b).symm,
      fun b hb => (h2 b hb).trans (evalB_withRoB rb b).symm,
      fun b hb => (h3 b hb).trans (evalB_withRoB rb b).symm,
      fun b hb => (h4 b hb).trans (evalB_withRoB rb b).symm⟩
  regions := hm.regions
  mem r b n hb i hi := by
    rw [hm.mem r b n hb i hi]
    unfold memByte
    cases findWrite r i S.mem with
    | none => rfl
    | some p => simp only [eval_withRoB]
  labels := hm.labels
  bounds x n h := by rw [eval_withRoB]; exact hm.bounds x n h
  aliases x r o h := by rw [eval_withRoB]; exact hm.aliases x r o h
  outside := hm.outside
  known w hw i hi := by rw [eval_withRoB]; exact hm.known w hw i hi
  roRegions := hm.roRegions
  vregs r ls h i hi := by rw [eval_withRoB]; exact hm.vregs r ls h i hi
  df := hm.df
  roBytes := rfl

omit [Kraken.Labels] in
/-- With other read-only bytes, an environment stays well formed. -/
theorem Env.WFRo.withRoB (hwf : env.WFRo) : ({ env with roBytes := rb } : Env).WFRo :=
  ⟨hwf.noWrap, hwf.mapped, hwf.disjointOf⟩

end

public section

variable [Host] {env : Env} {Rd Wr : BitVec 64 → Prop}
variable {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}

/-- A leaf of the walk with the bytes `rb` read-only holds in `env` once its read-only bytes are `env`'s. -/
theorem Leaf.Holds.ofRoB {rb : List (Nat × Nat × Nat)} {lf : Leaf} {st : MachineState}
    (h : lf.Holds { env with roBytes := rb } k st) : (lf.withRoB env.roBytes).Holds env k st := by
  obtain ⟨hm, hc, hs⟩ := h
  refine ⟨hm.withRoB (rb := env.roBytes), ?_, ?_⟩
  · show CondsOk env lf.conds
    simpa only [CondsOk, evalB_withRoB] using hc
  · show lf.stop.Ok env k st
    cases hst : lf.stop with
    | callAt t i => rw [hst] at hs; simpa only [Stop.Ok, eval_withRoB] using hs
    | jmpAt t => rw [hst] at hs; simpa only [Stop.Ok, eval_withRoB] using hs
    | ret a => rw [hst] at hs; simpa only [Stop.Ok, eval_withRoB] using hs
    | _ => rw [hst] at hs; exact hs

/-- **A walk's leaves, reached, writing no byte of `rb`**: `run_reachesAcc` for the leaves of the walk from `S` with
the bytes `rb` read-only (`runRoB`), `Wr` holding only the writable regions' bytes outside `rb`. -/
theorem run_reachesRoB (hp : Placed code k) {i : Nat} {S : SState} {rb : List (Nat × Nat × Nat)} {lv : List Leaf}
    {fuel : Nat} (hw : runRoB code jt cuts i S rb fuel = some lv) (hwf : env.WFRo)
    (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) {m : MachineData} (hm : Match env S m)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      r ∉ env.roRegions → ∀ i < n, ¬ ({ env with roBytes := rb } : Env).RoB r i → Wr (b + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st ↦ ∃ lf ∈ lv, lf.Holds env k st)
      ⟨m, Host.addrOf (k + i)⟩ := by
  obtain ⟨lv', hw', rfl⟩ := Option.map_eq_some_iff.mp hw
  rw [hm.roBytes] at hret ⊢
  refine ((run_reachesE (env := { env with roBytes := rb }) hp hw' hwf.withRoB
    (fun lf hlf => hret (lf.withRoB env.roBytes) (List.mem_map_of_mem hlf)) hm.withRoB).accMono
      (Env.rd_sub hRd) (Env.wr_subB hWr)).monoR fun st ⟨lf, hlf, h⟩ =>
      ⟨_, List.mem_map_of_mem hlf, h.ofRoB⟩

/-- `walk_thenAcc` for the walk with the bytes `rb` read-only (`run_reachesRoB`). -/
theorem walk_thenRoB (hp : Placed code k) {i : Nat} {S : SState} {rb : List (Nat × Nat × Nat)} {lv : List Leaf}
    (hw : runRoB code jt cuts i S rb = some lv) (hwf : env.WFRo)
    (hret : AllOf (fun lf => lf.stop.RetOk env k) lv)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      r ∉ env.roRegions → ∀ i < n, ¬ ({ env with roBytes := rb } : Env).RoB r i → Wr (b + BitVec.ofNat 64 i))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data)
    {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds env k st' → Eventually (step1Acc Rd Wr Host.exe) R st') lv) :
    Eventually (step1Acc Rd Wr Host.exe) R st := by
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  exact eventually_trans _ _ _ _ (run_reachesRoB hp hw hwf (fun _ h => mem_of_allOf hret h) hm hRd hWr)
    fun st ⟨lf, hlf, h⟩ => mem_of_allOf cont hlf st h

/-- `walk_casesAcc` for the walk with the bytes `rb` read-only (`run_reachesRoB`). -/
theorem walk_casesRoB (hp : Placed code k) {i : Nat} {S : SState} {rb : List (Nat × Nat × Nat)} {lv : List Leaf}
    (hw : runRoB code jt cuts i S rb = some lv) (hwf : env.WFRo)
    (hret : ∀ lf ∈ lv, lf.stop.RetOk env k)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      r ∉ env.roRegions → ∀ i < n, ¬ ({ env with roBytes := rb } : Env).RoB r i → Wr (b + BitVec.ofNat 64 i))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data)
    {R : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ st', lf.Holds env k st' → Eventually (step1Acc Rd Wr Host.exe) R st') :
    Eventually (step1Acc Rd Wr Host.exe) R st := by
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  exact eventually_trans _ _ _ _ (run_reachesRoB hp hw hwf hret hm hRd hWr) fun st ⟨lf, hlf, h⟩ => cont lf hlf st h

end

end NativeRustcX64.Sym
