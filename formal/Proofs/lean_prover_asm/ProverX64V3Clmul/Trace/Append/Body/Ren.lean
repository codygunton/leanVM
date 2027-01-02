module

public import ProverX64V3Clmul.Trace.Append.Leaves
public import Elf.X64.Sym.Walk
public import ProverAsm.Heavy

/-!
# A walk whose registers are renamed (x86-64)

rustc compiles the same loop for each table of `RowSet::append`. The `KECCAK` table's copy is the other tables' with its registers
permuted, and a few sums added in another order. A proof of the other tables' code serves it if the proof reads each machine
through a renaming `ρ` (`RegRen`): `ρ.view d` is the machine `d` with, as its register `r`, `d`'s register `ρ r`.

`WalksAs ρi code i S0 Ls` is what such a proof takes of a walk: `walk_then` for the start state `S0` and the leaves `Ls`, the
machine read through `ρi` at the start and through its own renaming at each leaf (`WalkAs`: one renaming `ρo` at all the leaves).
`WalkAs.of_run` gives it from a walk itself, for no renaming (`RegRen.id`, whose view is the machine by `rfl`). `WalksAs.of_ren`
gives it from the walk of the renamed code: its start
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
  roBytes := S.roBytes

/-! ## Leaves -/

/-- A leaf without its flags, aliases, bounds and vector registers. -/
def _root_.NativeRustcX64.Sym.Leaf.plain (lf : Leaf) : Leaf :=
  { lf with S := { lf.S with flags := ⟨none, none, none, none⟩, bounds := [], aliases := [], vregs := [] } }

/-- The leaf `lf` with only the registers `rs`; R12 only if `b`. -/
def _root_.NativeRustcX64.Sym.Leaf.only (lf : Leaf) (rs : List Reg64) (b : Bool := false) : Leaf :=
  { lf with S := { lf.S with regs := allRegs.map fun r ↦
      if r == .r12 then (if b then lf.S.reg r else none) else if rs.contains r then lf.S.reg r else none } }

/-- `Ls'` are the leaves `Ls`, each with only some of its registers (`Leaf.only`), up to what a proof does not read
(`Leaf.plain`). -/
def OnlyOf : List (RegRen × Leaf) → List (RegRen × Leaf) → Prop
  | [], [] => True
  | l :: ls, l' :: ls' => (l'.1 = l.1 ∧ ∃ rs b, l'.2.plain = (l.2.only rs b).plain) ∧ OnlyOf ls ls'
  | _, _ => False

variable [Host]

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
  roBytes : lf'.S.roBytes = lf.S.roBytes
  stop : ∀ env : Env, StopAs ρi env lf.stop lf'.stop

/-- Each leaf of `Ls'` says what the leaf of `Ls` at its place says, read through that leaf's renaming. -/
def LeavesAs (ρi : RegRen) : List (RegRen × Leaf) → List Leaf → Prop
  | [], [] => True
  | l :: ls, l' :: ls' => LeafAs ρi l.1 l.2 l' ∧ LeavesAs ρi ls ls'
  | _, _ => False

end

@[expose] public section

variable [Host]

/-- **What a proof takes of a walk, its registers read through `ρi` at the start and through its own renaming at each leaf**:
`walk_then` for the start state `S0` and the leaves `Ls` (`Leaf.plain`). -/
def WalksAs (ρi : RegRen) (code : List Directive) (i : Nat) (S0 : SState) (Ls : List (RegRen × Leaf)) : Prop :=
  ∀ {env : Env} {k : Nat}, Placed code k → env.WFRo → AllOf (fun l ↦ l.2.stop.RetOk env k) Ls → ∀ {st : MachineState},
    st.pc = Host.addrOf (k + i) → Match env S0 (ρi.view st.data) → ∀ {R : MachineState → Prop},
    AllOf (fun l ↦ ∀ st', Match env l.2.plain.S (l.1.view st'.data) ∧ CondsOk env l.2.conds ∧
      l.2.stop.Ok env k { st' with data := l.1.view st'.data } → Eventually (step1 Host.exe) R st') Ls →
    Eventually (step1 Host.exe) R st

/-- `WalksAs` with one renaming `ρo` at all the leaves. -/
def WalkAs (ρi ρo : RegRen) (code : List Directive) (i : Nat) (S0 : SState) (Ls : List Leaf) : Prop :=
  WalksAs ρi code i S0 (Ls.map (ρo, ·))

end

public section

/-! ## Reading through a renaming -/

section

theorem plain_writesIn (rs : List Nat) (lf : Leaf) : writesIn rs lf.plain.S = writesIn rs lf.S := rfl

theorem plain_mem (lf : Leaf) : lf.plain.S.mem = lf.S.mem := rfl

theorem plain_reg (lf : Leaf) (r : Reg64) : lf.plain.S.reg r = lf.S.reg r := rfl

theorem RegRen.view_reg (ρ : RegRen) (d : MachineData) (r : Reg64) : reg (ρ.view d) r = reg d (ρ.f r) := by
  cases r <;> rfl

theorem RegRen.view_dmem (ρ : RegRen) (d : MachineData) : (ρ.view d).dmem = d.dmem := rfl

theorem RegRen.view_df (ρ : RegRen) (d : MachineData) : (ρ.view d).df = d.df := rfl

theorem RegRen.view_id (d : MachineData) : RegRen.id.view d = d := rfl

theorem RegRen.view_rsp (ρ : RegRen) (d : MachineData) : reg (ρ.view d) .rsp = reg d .rsp := by rw [ρ.view_reg, ρ.rsp]

/-- **A renaming the calls keep**: callee-saved registers go to callee-saved ones, the others stay. -/
structure RegRen.Abi (ρ : RegRen) : Prop where
  saved : ∀ r, calleeSaved r = true → calleeSaved (ρ.f r) = true
  fixed : ∀ r, calleeSaved r = false → ρ.f r = r

theorem RegRen.id_abi : RegRen.id.Abi := ⟨fun _ h ↦ h, fun _ _ ↦ rfl⟩

/-- A register that a call may change is not renamed. -/
theorem RegRen.Abi.view_reg {ρ : RegRen} (h : ρ.Abi) (d : MachineData) {r : Reg64} (hr : calleeSaved r = false) :
    reg (ρ.view d) r = reg d r := by rw [ρ.view_reg, h.fixed r hr]

/-- A call keeps the callee-saved registers, read through `ρ`. -/
theorem RegRen.Abi.view_saved {ρ : RegRen} (h : ρ.Abi) {d d' : MachineData}
    (hs : ∀ r, calleeSaved r = true → d'.regs.get64 r = d.regs.get64 r) {r : Reg64}
    (hr : calleeSaved r = true) : reg (ρ.view d') r = reg (ρ.view d) r := by
  rw [ρ.view_reg, ρ.view_reg]
  exact hs _ (h.saved r hr)

theorem RegRen.view_retOf (ρ : RegRen) (d : MachineData) : retOf (ρ.view d) = retOf d := by
  have h : rspOf (ρ.view d) = rspOf d := ρ.view_rsp d
  unfold retOf
  rw [h, ρ.view_dmem]

end

variable [Host]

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

omit [Host] in
theorem allRegs_get {α : Type} (f : Reg64 → Option α) (r : Reg64) : ((allRegs.map f)[r.idx]?).getD none = f r := by
  cases r <;> rfl

omit [Host] in
theorem lookup_ren {α : Type} (ρ : RegRen) : ∀ (l : List (NativeRustcX64.Sym × α)) (x : NativeRustcX64.Sym) (p : α),
    (l.map fun a ↦ (a.1.ren ρ.f, a.2)).lookup x = some p → ∃ x0, l.lookup x0 = some p ∧ x = x0.ren ρ.f
  | [], _, _, h => by cases h
  | (y, q) :: l, x, p, h => by
    rw [List.map_cons, List.lookup_cons] at h
    by_cases hy : x = y.ren ρ.f
    · subst hy
      simp only [beq_self_eq_true] at h
      exact ⟨y, by rw [List.lookup_cons, beq_self_eq_true]; exact h, rfl⟩
    · simp only [beq_false_of_ne hy] at h
      obtain ⟨x0, h0, rfl⟩ := lookup_ren ρ l x p h
      exact ⟨x0, by rw [List.lookup_cons, beq_false_of_ne fun e ↦ hy (by rw [e])]; exact h0, rfl⟩

omit [Host] in
theorem vlookup_ren (ρ : RegRen) (r : RegMm) : ∀ (l : List (RegMm × List NativeRustcX64.Sym)) (ls : List NativeRustcX64.Sym),
    vlookup r (l.map fun v ↦ (v.1, v.2.map (·.ren ρ.f))) = some ls → ∃ ls0, vlookup r l = some ls0 ∧ ls = ls0.map (·.ren ρ.f)
  | [], _, h => by cases h
  | (r', ls') :: l, ls, h => by
    simp only [List.map_cons, vlookup] at h ⊢
    split at h
    · rename_i e
      exact ⟨ls', by simp only [e, ↓reduceIte], (Option.some.inj h).symm⟩
    · rename_i e
      simp only [e, ↓reduceIte]
      exact vlookup_ren ρ r l ls h

/-- **A start state read through `ρ` describes the machine by its renaming.** -/
theorem _root_.NativeRustcX64.Sym.Match.ren {ρ : RegRen} {env : Env} {S : SState} {m : MachineData}
    (h : Match (env.ren ρ) S (ρ.view m)) (hmem : S.mem = []) : Match env (S.ren ρ) m where
  regs r v hv := by
    rw [show (S.ren ρ).reg r = (S.reg (ρ.g r)).map (·.ren ρ.f) from
      allRegs_get (fun r ↦ (S.reg (ρ.g r)).map (NativeRustcX64.Sym.ren ρ.f)) r] at hv
    obtain ⟨v0, h0, rfl⟩ := Option.map_eq_some_iff.mp hv
    rw [v0.eval_ren ρ env, ← h.regs _ _ h0]
    exact ((ρ.view_reg m _).trans (by rw [ρ.fg])).symm
  flags := ⟨fun _ h ↦ (by cases h), fun _ h ↦ (by cases h), fun _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩
  regions := h.regions
  mem r b n hb i hi := by
    have := h.mem r b n hb i hi
    rw [hmem] at this
    exact this
  labels := h.labels
  bounds x n hx := by cases hx
  aliases x r o hx := by
    obtain ⟨x0, h0, rfl⟩ := lookup_ren ρ S.aliases x (r, o) hx
    exact (x0.eval_ren ρ env).trans (h.aliases x0 r o h0)
  outside := h.outside
  known w hw := by cases hw
  roRegions := h.roRegions
  vregs r ls hl := by
    obtain ⟨ls0, h0, rfl⟩ := vlookup_ren ρ r S.vregs ls hl
    intro j hj
    refine (h.vregs r ls0 h0 j hj).trans ?_
    rw [← NativeRustcX64.Sym.eval_ren ρ env]
    congr 1
    unfold vlaneAt
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases ls0[j]? <;> rfl
  df := h.df
  roBytes := h.roBytes

/-! ## The leaves -/

/-- The byte that the writes `ws'` give is the one that `ws` give, read through `ρ`. -/
theorem WritesAs.memByte {ρ : RegRen} {env : Env} {r : Nat} {b : BitVec 64} {i : Nat} :
    ∀ {ws ws' : List Write}, WritesAs ρ env ws ws' →
      NativeRustcX64.Sym.memByte env ws' r b i = NativeRustcX64.Sym.memByte (env.ren ρ) ws r b i
  | [], [], _ => rfl
  | w :: ws, w' :: ws', ⟨h1, h2, h3, h4, h5⟩ => by
    have ih := WritesAs.memByte (r := r) (b := b) (i := i) h5
    unfold NativeRustcX64.Sym.memByte at ih ⊢
    simp only [findWrite, h1, h2, h3]
    by_cases hc : w.r = r ∧ w.off ≤ i ∧ i < w.off + w.n
    · simp [hc, h4]
    · simp only [hc, ↓reduceIte]
      exact ih

end

public section

variable [Host]

/-- **At a leaf of the renamed code the machine, read through `ρo`, is at the leaf it stands for.** -/
theorem LeafAs.holds {ρi ρo : RegRen} {lf lf' : Leaf} (h : LeafAs ρi ρo lf lf') {env : Env} {k : Nat}
    {st : MachineState} (hs : lf'.Holds env k st) :
    lf.plain.Holds (env.ren ρi) k { st with data := ρo.view st.data } := by
  obtain ⟨hm, hc, hp⟩ := hs
  refine ⟨?_, h.conds env hc, ?_⟩
  · exact
      { regs := fun r v hv ↦ by
          have hr := h.regs env r
          rw [show lf.S.reg r = some v from hv] at hr
          obtain ⟨v', h1, h2⟩ := hr
          exact (ρo.view_reg _ r).trans ((hm.regs _ _ h1).trans h2)
        flags := ⟨fun _ h ↦ (by cases h), fun _ h ↦ (by cases h), fun _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩
        regions := fun r n hr ↦ hm.regions r n (by rw [h.regions]; exact hr)
        mem := fun r b n hb i hi ↦ (hm.mem r b n hb i hi).trans (h.mem env).memByte
        labels := fun l r hr ↦ hm.labels l r (by rw [h.labels]; exact hr)
        bounds := fun _ _ hx ↦ by cases hx
        aliases := fun _ _ _ hx ↦ by cases hx
        outside := hm.outside
        known := fun w hw ↦ by rw [show lf.plain.S.known = [] from h.known] at hw; cases hw
        roRegions := h.roRegions.symm.trans hm.roRegions
        vregs := fun _ _ hl ↦ by cases hl
        df := hm.df
        roBytes := h.roBytes.symm.trans hm.roBytes }
  · have hst := h.stop env
    show Stop.Ok _ k _ lf.stop
    revert hp hst
    cases lf.stop <;> cases lf'.stop <;> intro hp hst <;> simp only [StopAs] at hst <;>
      simp only [Stop.Ok, ρo.view_retOf] at hp ⊢
    · rw [← hst]; exact hp
    · rw [← hst.1, ← hst.2]; exact hp
    · rw [← hst.1, ← hst.2]; exact hp
    · rw [← hst]; exact hp

theorem StopAs.retOk {ρ : RegRen} {env : Env} {k : Nat} {s s' : Stop} (h : StopAs ρ env s s')
    (hr : s.RetOk (env.ren ρ) k) : s'.RetOk env k := by
  revert h hr
  cases s <;> cases s' <;> intro h hr <;> simp only [StopAs] at h <;> simp only [Stop.RetOk] at hr ⊢
  · rw [h.2]; exact hr
  · rw [h.2]; exact hr

/-- A leaf holds without its flags, aliases, bounds and vector registers. -/
theorem holds_plain {lf : Leaf} {env : Env} {k : Nat} {st : MachineState} (h : lf.Holds env k st) :
    lf.plain.Holds env k st :=
  ⟨{ h.1 with
      flags := ⟨fun _ h ↦ (by cases h), fun _ h ↦ (by cases h), fun _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩
      bounds := fun _ _ hx ↦ (by cases hx)
      aliases := fun _ _ _ hx ↦ (by cases hx)
      vregs := fun _ _ hl ↦ (by cases hl) }, h.2⟩

omit [Host] in
theorem allOf_of_mem {α : Type} {P : α → Prop} : ∀ {l : List α}, (∀ a ∈ l, P a) → AllOf P l
  | [], _ => trivial
  | _ :: _, h => ⟨h _ List.mem_cons_self, allOf_of_mem fun a ha ↦ h a (List.mem_cons_of_mem _ ha)⟩

/-- `WalkAs` with the continuation given for every leaf at once (`walk_cases`). -/
theorem WalkAs.cases {ρi ρo : RegRen} {code : List Directive} {i : Nat} {S0 : SState} {Ls : List Leaf}
    (h : WalkAs ρi ρo code i S0 Ls) {env : Env} {k : Nat} (hp : Placed code k) (hwf : env.WFRo)
    (hret : ∀ lf ∈ Ls, lf.stop.RetOk env k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i))
    (hm : Match env S0 (ρi.view st.data)) {R : MachineState → Prop}
    (cont : ∀ lf ∈ Ls, ∀ st', Match env lf.plain.S (ρo.view st'.data) ∧ CondsOk env lf.conds ∧
      lf.stop.Ok env k { st' with data := ρo.view st'.data } → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  h hp hwf (allOf_of_mem fun l hl ↦ by obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp hl; exact hret lf hlf) hpc hm
    (allOf_of_mem fun l hl ↦ by obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp hl; exact cont lf hlf)

/-- **A walk, no register renamed.** -/
theorem WalkAs.of_run {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {i : Nat} {S0 : SState}
    {Ls : List Leaf} (hw : run code jt cuts i S0 = some Ls) : WalkAs .id .id code i S0 Ls :=
  fun hp hwf hret _ hpc hm _ cont ↦ walk_cases hp hw hwf
    (fun _ h ↦ mem_of_allOf hret (List.mem_map.mpr ⟨_, h, rfl⟩)) hpc hm
    fun _ hlf st' h ↦ mem_of_allOf cont (List.mem_map.mpr ⟨_, hlf, rfl⟩) st' (holds_plain h)

omit [Host] in
theorem only_reg (lf : Leaf) (rs : List Reg64) (b : Bool) (r : Reg64) {v : NativeRustcX64.Sym}
    (h : (lf.only rs b).S.reg r = some v) : lf.S.reg r = some v := by
  rw [show (lf.only rs b).S.reg r = _ from allRegs_get (fun r ↦
    if r == .r12 then (if b then lf.S.reg r else none) else if rs.contains r then lf.S.reg r else none) r] at h
  split at h
  · split at h
    · exact h
    · cases h
  · split at h
    · exact h
    · cases h

/-- **A walk's leaves with fewer registers.** -/
theorem WalksAs.only {ρi : RegRen} {code : List Directive} {i : Nat} {S0 : SState} {Ls Ls' : List (RegRen × Leaf)}
    (h : WalksAs ρi code i S0 Ls) (hL : OnlyOf Ls Ls') : WalksAs ρi code i S0 Ls' := by
  intro env k hp hwf hret st hpc hm R cont
  have key : ∀ {Ls Ls' : List (RegRen × Leaf)}, OnlyOf Ls Ls' → AllOf (fun l ↦ l.2.stop.RetOk env k) Ls' →
      AllOf (fun l ↦ ∀ st', Match env l.2.plain.S (l.1.view st'.data) ∧ CondsOk env l.2.conds ∧
        l.2.stop.Ok env k { st' with data := l.1.view st'.data } → Eventually (step1 Host.exe) R st') Ls' →
      AllOf (fun l ↦ l.2.stop.RetOk env k) Ls ∧
      AllOf (fun l ↦ ∀ st', Match env l.2.plain.S (l.1.view st'.data) ∧ CondsOk env l.2.conds ∧
        l.2.stop.Ok env k { st' with data := l.1.view st'.data } → Eventually (step1 Host.exe) R st') Ls := by
    intro Ls
    induction Ls with
    | nil => intro Ls' _ _ _; exact ⟨trivial, trivial⟩
    | cons l Ls ih => intro Ls' h hr hc; cases Ls' with
      | nil => exact h.elim
      | cons l' Ls' =>
        obtain ⟨⟨h1, rs, b, h2⟩, h3⟩ := h
        obtain ⟨r1, c1⟩ := ih h3 hr.2 hc.2
        have hr1 : l'.2.plain.stop.RetOk env k := hr.1
        have hc1 : ∀ st', Match env l'.2.plain.S (l'.1.view st'.data) ∧ CondsOk env l'.2.plain.conds ∧
          l'.2.plain.stop.Ok env k { st' with data := l'.1.view st'.data } → Eventually (step1 Host.exe) R st' := hc.1
        rw [h2] at hr1
        rw [h1, h2] at hc1
        refine ⟨⟨hr1, r1⟩, ⟨fun st' ⟨g1, g2⟩ ↦ hc1 st' ⟨?_, g2⟩, c1⟩⟩
        exact
          { regs := fun r v hv ↦ g1.regs r v (only_reg _ rs b r hv)
            flags := g1.flags
            regions := g1.regions
            mem := g1.mem
            labels := g1.labels
            bounds := g1.bounds
            aliases := g1.aliases
            outside := g1.outside
            known := g1.known
            roRegions := g1.roRegions
            vregs := g1.vregs
            df := g1.df
            roBytes := g1.roBytes }
  have k0 := key hL hret cont
  exact h hp hwf k0.1 hpc hm k0.2

/-- **The renamed code's walk serves the proof of the code it renames**: its start state is `S0`'s renamed by `ρi`, and its leaves
say what `Ls` say. -/
theorem WalksAs.of_ren {ρi : RegRen} {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {i : Nat}
    {S0 : SState} {Ls : List (RegRen × Leaf)} {Ls' : List Leaf} (hw : run code jt cuts i (S0.ren ρi) = some Ls')
    (hL : LeavesAs ρi Ls Ls') (hmem : S0.mem = []) : WalksAs ρi code i S0 Ls := by
  intro env k hp hwf hret st hpc hm R cont
  obtain ⟨env0, rfl⟩ : ∃ env0 : Env, env0.ren ρi = env :=
    ⟨{ env with regs := fun r ↦ env.regs (ρi.g r) }, by unfold Env.ren; simp only [ρi.gf]⟩
  have hwf0 : env0.WFRo := ⟨hwf.noWrap, hwf.mapped, hwf.disjointOf⟩
  have key : ∀ {Ls : List (RegRen × Leaf)} {Ls' : List Leaf}, LeavesAs ρi Ls Ls' →
      AllOf (fun l ↦ l.2.stop.RetOk (env0.ren ρi) k) Ls →
      AllOf (fun l ↦ ∀ st', Match (env0.ren ρi) l.2.plain.S (l.1.view st'.data) ∧ CondsOk (env0.ren ρi) l.2.conds ∧
        l.2.stop.Ok (env0.ren ρi) k { st' with data := l.1.view st'.data } → Eventually (step1 Host.exe) R st') Ls →
      ∀ lf' ∈ Ls', lf'.stop.RetOk env0 k ∧ ∀ st', lf'.Holds env0 k st' → Eventually (step1 Host.exe) R st' := by
    intro Ls
    induction Ls with
    | nil => intro Ls' h _ _ lf' hlf'; cases Ls' with
      | nil => cases hlf'
      | cons => exact h.elim
    | cons l Ls ih => intro Ls' h hr hc lf' hlf'; cases Ls' with
      | nil => exact h.elim
      | cons l' Ls' =>
        rcases List.mem_cons.mp hlf' with rfl | hlf'
        · exact ⟨(h.1.stop env0).retOk hr.1, fun st' hs ↦ hc.1 st' (h.1.holds hs)⟩
        · exact ih h.2 hr.2 hc.2 lf' hlf'
  have k0 := key hL hret cont
  exact walk_cases hp hw hwf0 (fun lf' h ↦ (k0 lf' h).1) hpc (Match.ren hm hmem) fun lf' h ↦ (k0 lf' h).2

end

/-! ## The checks of a leaf -/

public theorem WritesAs.cons [Host] {ρ : RegRen} {env : Env} {w w' : Write} {ws ws' : List Write} (h1 : w'.r = w.r)
    (h2 : w'.off = w.off) (h3 : w'.n = w.n) (h4 : w'.v.eval env = w.v.eval (env.ren ρ)) (h : WritesAs ρ env ws ws') :
    WritesAs ρ env (w :: ws) (w' :: ws') := ⟨h1, h2, h3, h4, h⟩

/-- `LeafAs` for a leaf of a walk here, given its conditions and registers: the other clauses by evaluation. -/
macro "leaf_as_of " c:term ", " r:term : tactic => `(tactic| exact
  { conds := $c
    regs := $r
    mem := fun env ↦ by repeat (first | exact trivial | refine WritesAs.cons rfl rfl rfl rfl ?_)
    regions := rfl
    labels := rfl
    known := rfl
    roRegions := rfl
    roBytes := rfl
    stop := fun env ↦ by first | exact rfl | exact ⟨rfl, rfl⟩ })

/-- `LeafAs` for a leaf whose conditions and registers are the renamed leaf's terms. -/
macro "leaf_as" : tactic => `(tactic| leaf_as_of (fun env h ↦ h),
  (fun env r ↦ by cases r <;> first | exact trivial | exact ⟨_, rfl, rfl⟩))

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.WalkAs.of_run
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.WalksAs.of_ren
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.WalksAs.only
