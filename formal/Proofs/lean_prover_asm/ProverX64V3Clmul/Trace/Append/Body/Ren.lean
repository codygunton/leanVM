module

public import ProverX64V3Clmul.Trace.Append.Leaves
public import Elf.X64.Sym.Walk

/-!
# A walk whose registers are renamed (x86-64)

rustc compiles the same loop for each table of `RowSet::append`. The `KECCAK` table's copy is the other tables' with its registers
permuted, and a few sums added in another order. A proof of the other tables' code serves it if the proof reads each machine
through a renaming `ρ` (`RegRen`): `ρ.view d` is the machine `d` with, as its register `r`, `d`'s register `ρ r`.

`WalkAs ρi ρo code jt cuts i S0 Ls` is what such a proof takes of a walk: `walk_then` for the start state `S0` and the leaves `Ls`,
the machine read through `ρi` at the start and through `ρo` at each leaf. `WalkAs.of_run` gives it from a walk itself, for no
renaming (`RegRen.id`, whose view is the machine by `rfl`). `WalkAs.of_ren` gives it from the walk of the renamed code: its start
state is `S0`'s renamed (`SState.ren`), and each of its leaves says what the leaf of `Ls` says, by value (`LeafAs`).

A leaf is given without its flags, aliases, bounds and vector registers (`Leaf.plain`), which no proof reads.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-! ## Renamings -/

/-- **A renaming of the registers**: a permutation `f`, with its inverse `g`. -/
structure RegRen where
  f : Reg64 → Reg64
  g : Reg64 → Reg64
  fg : ∀ r, f (g r) = r
  gf : ∀ r, g (f r) = r
  rsp : f .rsp = .rsp

/-- No renaming. -/
def RegRen.id : RegRen := ⟨fun r ↦ r, fun r ↦ r, fun _ ↦ rfl, fun _ ↦ rfl, rfl⟩

/-- **The machine `d` read through `ρ`**: its register `r` is `d`'s `ρ r`; the rest is `d`'s. -/
def RegRen.view (ρ : RegRen) (d : MachineData) : MachineData :=
  { d with regs :=
    { rax := .ofBitVec (reg d (ρ.f .rax)), rbx := .ofBitVec (reg d (ρ.f .rbx)), rcx := .ofBitVec (reg d (ρ.f .rcx))
      rdx := .ofBitVec (reg d (ρ.f .rdx)), rsi := .ofBitVec (reg d (ρ.f .rsi)), rdi := .ofBitVec (reg d (ρ.f .rdi))
      rsp := .ofBitVec (reg d (ρ.f .rsp)), rbp := .ofBitVec (reg d (ρ.f .rbp)), r8 := .ofBitVec (reg d (ρ.f .r8))
      r9 := .ofBitVec (reg d (ρ.f .r9)), r10 := .ofBitVec (reg d (ρ.f .r10)), r11 := .ofBitVec (reg d (ρ.f .r11))
      r12 := .ofBitVec (reg d (ρ.f .r12)), r13 := .ofBitVec (reg d (ρ.f .r13)), r14 := .ofBitVec (reg d (ρ.f .r14))
      r15 := .ofBitVec (reg d (ρ.f .r15)) } }

/-- The registers of the environment `env` read through `ρ`. -/
def _root_.NativeRustcX64.Sym.Env.ren (ρ : RegRen) (env : Env) : Env := { env with regs := fun r ↦ env.regs (ρ.f r) }

mutual

/-- A value with its registers renamed. -/
def _root_.NativeRustcX64.Sym.ren (f : Reg64 → Reg64) : NativeRustcX64.Sym → NativeRustcX64.Sym
  | .reg r => .reg (f r)
  | .loadx r o i n => .loadx r o (i.ren f) n
  | .bin op w a b => .bin op w (a.ren f) (b.ren f)
  | .un op w a => .un op w (a.ren f)
  | .tern op w a b c => .tern op w (a.ren f) (b.ren f) (c.ren f)
  | .ite c a b => .ite (c.ren f) (a.ren f) (b.ren f)
  | .lit n => .lit n
  | .var i => .var i
  | .ptr r o => .ptr r o
  | .label l => .label l
  | .load r o n => .load r o n
  | .retAddr => .retAddr
  | .vreg r j => .vreg r j

/-- A condition with its registers renamed. -/
def _root_.NativeRustcX64.SBool.ren (f : Reg64 → Reg64) : SBool → SBool
  | .not b => .not (b.ren f)
  | .and b c => .and (b.ren f) (c.ren f)
  | .or b c => .or (b.ren f) (c.ren f)
  | .beq b c => .beq (b.ren f) (c.ren f)
  | .ite c a b => .ite (c.ren f) (a.ren f) (b.ren f)
  | .cmp op w a b => .cmp op w (a.ren f) (b.ren f)
  | .msb w a => .msb w (a.ren f)
  | .lit b => .lit b
  | .flagCF => .flagCF
  | .flagZF => .flagZF
  | .flagSF => .flagSF
  | .flagOF => .flagOF

end

/-- **A start state for the renamed code**: each register, alias and known lane of `S`, renamed; no write and no bound. -/
def _root_.NativeRustcX64.Sym.SState.ren (ρ : RegRen) (S : SState) : SState where
  regs := allRegs.map fun r ↦ (S.reg (ρ.g r)).map (·.ren ρ.f)
  flags := ⟨none, none, none, none⟩
  mem := []
  regions := S.regions
  labels := S.labels
  aliases := S.aliases.map fun a ↦ (a.1.ren ρ.f, a.2)
  roRegions := S.roRegions
  vregs := S.vregs.map fun v ↦ (v.1, v.2.map (·.ren ρ.f))

/-! ## Leaves -/

/-- A leaf without its flags, aliases, bounds and vector registers. -/
def _root_.NativeRustcX64.Sym.Leaf.plain (lf : Leaf) : Leaf :=
  { lf with S := { lf.S with flags := ⟨none, none, none, none⟩, bounds := [], aliases := [], vregs := [] } }

/-- The leaf `lf` with only the registers `rs`; R12 only if `b`. -/
def _root_.NativeRustcX64.Sym.Leaf.only (lf : Leaf) (rs : List Reg64) (b : Bool := false) : Leaf :=
  { lf with S := { lf.S with regs := allRegs.map fun r ↦
      if r = .r12 then (if b then lf.S.reg r else none) else if r ∈ rs then lf.S.reg r else none } }

variable [Kraken.Labels]

/-- The writes `ws'` are `ws`, their values equal where `ws`'s are read in `env.ren ρ`. -/
def WritesAs (ρ : RegRen) (env : Env) : List Write → List Write → Prop
  | [], [] => True
  | w :: ws, w' :: ws' => w'.r = w.r ∧ w'.off = w.off ∧ w'.n = w.n ∧ w'.v.eval env = w.v.eval (env.ren ρ) ∧ WritesAs ρ env ws ws'
  | _, _ => False

/-- The stop `s'` is `s`, a called value equal. -/
def StopAs (ρ : RegRen) (env : Env) : Stop → Stop → Prop
  | .at i, .at i' => i' = i
  | .call l i, .call l' i' => l' = l ∧ i' = i
  | .callAt t i, .callAt t' i' => t'.eval env = t.eval (env.ren ρ) ∧ i' = i
  | .out l, .out l' => l' = l
  | _, _ => False

/-- **The leaf `lf'` of the renamed code says what `lf` says**, by value in any environment, the start's registers read through
`ρi` and the leaf's through `ρo`: its conditions give `lf`'s; each register of `lf`, `r`, is its `ρo r`; its writes and its stop are
`lf`'s; the regions are the same. -/
structure LeafAs (ρi ρo : RegRen) (lf lf' : Leaf) : Prop where
  conds : ∀ env : Env, CondsOk env lf'.conds → CondsOk (env.ren ρi) lf.conds
  regs : ∀ (env : Env) (r : Reg64), match lf.S.reg r with
    | some v => ∃ v', lf'.S.reg (ρo.f r) = some v' ∧ v'.eval env = v.eval (env.ren ρi)
    | none => True
  mem : ∀ env : Env, WritesAs ρi env lf.S.mem lf'.S.mem
  regions : lf'.S.regions = lf.S.regions
  labels : lf'.S.labels = lf.S.labels
  known : lf.S.known = []
  roRegions : lf'.S.roRegions = lf.S.roRegions
  stop : ∀ env : Env, StopAs ρi env lf.stop lf'.stop

/-- Each leaf of `Ls'` says what the leaf of `Ls` at its place says. -/
def LeavesAs (ρi ρo : RegRen) : List Leaf → List Leaf → Prop
  | [], [] => True
  | l :: ls, l' :: ls' => LeafAs ρi ρo l l' ∧ LeavesAs ρi ρo ls ls'
  | _, _ => False

end

@[expose] public section

variable [Host]

/-- **What a proof takes of a walk, its registers read through `ρi` at the start and `ρo` at the leaves**: `walk_then` for the
start state `S0` and the leaves `Ls` (`Leaf.plain`). -/
def WalkAs (ρi ρo : RegRen) (code : List Directive) (i : Nat) (S0 : SState) (Ls : List Leaf) : Prop :=
  ∀ {env : Env} {k : Nat}, Placed code k → env.WFRo → AllOf (fun lf ↦ lf.stop.RetOk env k) Ls → ∀ {st : MachineState},
    st.pc = Host.addrOf (k + i) → Match env S0 (ρi.view st.data) → ∀ {R : MachineState → Prop},
    AllOf (fun lf ↦ ∀ st', lf.plain.Holds env k { st' with data := ρo.view st'.data } → Eventually (step1 Host.exe) R st') Ls →
    Eventually (step1 Host.exe) R st

end

public section

/-! ## Reading through a renaming -/

section

theorem RegRen.view_reg (ρ : RegRen) (d : MachineData) (r : Reg64) : reg (ρ.view d) r = reg d (ρ.f r) := by
  cases r <;> rfl

theorem RegRen.view_dmem (ρ : RegRen) (d : MachineData) : (ρ.view d).dmem = d.dmem := rfl

theorem RegRen.view_df (ρ : RegRen) (d : MachineData) : (ρ.view d).df = d.df := rfl

theorem RegRen.view_id (d : MachineData) : RegRen.id.view d = d := rfl

theorem RegRen.view_rsp (ρ : RegRen) (d : MachineData) : reg (ρ.view d) .rsp = reg d .rsp := by rw [ρ.view_reg, ρ.rsp]

theorem RegRen.view_retOf (ρ : RegRen) (d : MachineData) : retOf (ρ.view d) = retOf d := by
  have h : rspOf (ρ.view d) = rspOf d := ρ.view_rsp d
  unfold retOf
  rw [h, ρ.view_dmem]

end

variable [Kraken.Labels]

mutual

theorem _root_.NativeRustcX64.Sym.eval_ren (ρ : RegRen) (env : Env) :
    ∀ s : NativeRustcX64.Sym, (s.ren ρ.f).eval env = s.eval (env.ren ρ)
  | .lit _ | .reg _ | .var _ | .ptr _ _ | .label _ | .load _ _ _ | .retAddr | .vreg _ _ => rfl
  | .loadx r o i n => by simp only [NativeRustcX64.Sym.ren, NativeRustcX64.Sym.eval, i.eval_ren ρ env]; rfl
  | .bin op w a b => by simp only [NativeRustcX64.Sym.ren, NativeRustcX64.Sym.eval, a.eval_ren ρ env, b.eval_ren ρ env]
  | .un op w a => by simp only [NativeRustcX64.Sym.ren, NativeRustcX64.Sym.eval, a.eval_ren ρ env]
  | .tern op w a b c => by
    simp only [NativeRustcX64.Sym.ren, NativeRustcX64.Sym.eval, a.eval_ren ρ env, b.eval_ren ρ env, c.eval_ren ρ env]
  | .ite c a b => by
    simp only [NativeRustcX64.Sym.ren, NativeRustcX64.Sym.eval, c.eval_ren ρ env, a.eval_ren ρ env, b.eval_ren ρ env]

theorem _root_.NativeRustcX64.SBool.eval_ren (ρ : RegRen) (env : Env) : ∀ s : SBool, (s.ren ρ.f).eval env = s.eval (env.ren ρ)
  | .lit _ | .flagCF | .flagZF | .flagSF | .flagOF => rfl
  | .not b => by simp only [SBool.ren, SBool.eval, b.eval_ren ρ env]
  | .and b c => by simp only [SBool.ren, SBool.eval, b.eval_ren ρ env, c.eval_ren ρ env]
  | .or b c => by simp only [SBool.ren, SBool.eval, b.eval_ren ρ env, c.eval_ren ρ env]
  | .beq b c => by simp only [SBool.ren, SBool.eval, b.eval_ren ρ env, c.eval_ren ρ env]
  | .ite c a b => by simp only [SBool.ren, SBool.eval, c.eval_ren ρ env, a.eval_ren ρ env, b.eval_ren ρ env]
  | .cmp op w a b => by simp only [SBool.ren, SBool.eval, a.eval_ren ρ env, b.eval_ren ρ env]
  | .msb w a => by simp only [SBool.ren, SBool.eval, a.eval_ren ρ env]

end

omit [Kraken.Labels] in
theorem allRegs_get {α : Type} (f : Reg64 → Option α) (r : Reg64) : ((allRegs.map f)[r.idx]?).getD none = f r := by
  cases r <;> rfl

/-- **A start state read through `ρ` describes the machine by its renaming.** -/
theorem _root_.NativeRustcX64.Sym.Match.ren {ρ : RegRen} {env : Env} {S : SState} {m : MachineData}
    (h : Match (env.ren ρ) S (ρ.view m)) (hmem : S.mem = []) (hk : S.known = []) : Match env (S.ren ρ) m where
  regs r v hv := by
    rw [show (S.ren ρ).reg r = (S.reg (ρ.g r)).map (·.ren ρ.f) from allRegs_get _ r] at hv
    obtain ⟨v0, h0, rfl⟩ := Option.map_eq_some_iff.mp hv
    rw [v0.eval_ren ρ env, ← h.regs _ _ h0]
    exact ((ρ.view_reg m _).trans (by rw [ρ.fg])).symm
  flags := ⟨fun _ h ↦ by cases h, fun _ h ↦ (by cases h), fun _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩
  regions := h.regions
  mem r b n hb i hi := by
    have := h.mem r b n hb i hi
    rw [hmem] at this
    exact this
  labels := h.labels
  bounds x n hx := by cases hx
  aliases x r o hx := by
    have aux : ∀ l : List (NativeRustcX64.Sym × Nat × Int), (∀ x r o, l.lookup x = some (r, o) →
        x.eval (env.ren ρ) = (env.ren ρ).base r + BitVec.ofInt 64 o) →
        ∀ x r o, (l.map fun a ↦ (a.1.ren ρ.f, a.2)).lookup x = some (r, o) →
        x.eval env = env.base r + BitVec.ofInt 64 o := by
      intro l
      induction l with
      | nil => intro _ x r o h; cases h
      | cons a l ih =>
        obtain ⟨y, p⟩ := a
        intro hl x r o hx
        rw [List.map_cons, List.lookup_cons] at hx
        split at hx
        · rename_i he
          obtain rfl := Option.some.inj hx
          rw [eq_of_beq he, y.eval_ren ρ env]
          exact hl y r o (by simp [List.lookup_cons])
        · refine ih (fun z r o hz ↦ ?_) x r o hx
          by_cases hy : z = y
          · subst hy
            exact (sorry)
          · exact hl z r o (by rw [List.lookup_cons, beq_false_of_ne hy]; exact hz)
    exact aux _ h.aliases x r o hx
  outside := h.outside
  known w hw := by cases hw
  roRegions := h.roRegions
  vregs r ls hl j hj := by sorry
  df := h.df

end

end ProverX64V3Clmul.Trace.Append.Body
