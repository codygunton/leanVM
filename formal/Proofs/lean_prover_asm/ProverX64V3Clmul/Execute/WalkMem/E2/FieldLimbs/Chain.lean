module

public import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.Limbs

/-!
# `walk::<Mem>`'s `FieldLimbs` handler (x86-64): the limbs' chain

From `GotWord` at 1781 (the run within `MAX_CELLS`) to `HintPost`, limb by limb:

- `limb0_step`: `s0W` (1781): `len = 0`, the hint loop (242); else the word `(limb 0, 0, 0)` at
  `1024(%rsp)`, the word's lane `1` at `96(%rsp)`, `put0`, then `c0a` / `c0b`: `len = 1`, 242;
  else `LimbInv` at 1827.
- `limb1_step`: `s1W` (1827), `put1`, `c1a` / `c1b`: `len = 2`, 242; else `LimbInv` at 1870.
- `limb2_step`: `s2W` (1870), `put2`, `c2W` (`c2_step`): `len = 3`, 242 (`hintWF`: at most three limbs, so no bounds panic).

`PutSt.start` is `PutSt` at a limb's start, `PutSt.restart` moves it past a limb's start walk.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (WordE)
open ProverAsm.Model.Execute (maxCells putEach)
open LeanVM.Parameters (E)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData}

/-! ## `PutSt` at a limb's start -/

/-- **`PutSt` at a limb's start**: the loop still at the entry's `s` at `m'`, a step from the
entry `m`, the locals kept; the put starts at `m'`. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.E2.PutSt.start {m' : MachineData}
    {rs : List Reg64} (h0 : On c s L m) (h : On c s L m')
    (hst : Step c s s [] m m') (kl : KeepsLocals c true m m') : PutSt c true s L m rs m' s m' :=
  ⟨h0, h, hst, kl, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- **`PutSt` past a limb's start walk**: a leaf from `m` at the loop's state `s` (`On.leaf`); the
next put starts at the leaf's `m'`. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.E2.PutSt.restart {hl : Bool} {s0 s' : LS}
    {m0 m1 m' m'' : MachineData} {rs rs' : List Reg64}
    (h : PutSt c hl s0 L m0 rs m1 s' m') (hon : On c s' L m'') (kl : KeepsLocals c hl m' m'')
    (hst : Step c s' s' [] m' m'') : PutSt c hl s0 L m0 rs' m'' s' m'' :=
  ⟨h.on0, hon, Step.trans h.on0 h.on h.step hst, h.keeps.trans kl, h.same, fun _ _ ↦ rfl,
    fun _ _ _ ↦ rfl⟩

/-- `PutSt` with the put's start moved to the current machine. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.E2.PutSt.rebase {hl : Bool} {s0 s' : LS}
    {m0 m1 m' : MachineData} {rs : List Reg64}
    (h : PutSt c hl s0 L m0 rs m1 s' m') : PutSt c hl s0 L m0 [] m' s' m' :=
  ⟨h.on0, h.on, h.step, h.keeps, h.same, fun _ hx ↦ absurd hx List.not_mem_nil, fun _ _ _ ↦ rfl⟩

/-! ## The walks' values -/

omit [Host] in
/-- Region `2`'s pointer is the `Mem`'s. -/
theorem ptr2_eval [Kraken.Labels] {m' : MachineData} {ex : List Region} {ro : List Nat}
    {ret : BitVec 64} : (Sym.ptr 2 0).eval (c.env m' ex ro ret) = c.ma := by
  have hb2 : (c.env m' ex ro ret).regions[2]? = some (c.ma, memBytes) := rfl
  exact (eval_ptr hb2 0).trans (BitVec.add_zero _)

omit [Host] in
/-- A slot moved by `n` bytes. -/
theorem slot_plus (c : Ctx) (o n : Nat) : c.slot o + BitVec.ofNat 64 n = c.slot (o + n) := by
  unfold Ctx.slot
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **A limb's word at `1024(%rsp)`**: the start's leaf wrote `(e, 0, 0)` there, `e` the limb. -/
theorem start_word {env : Env} {S : SState} {m' : MachineData} (hm : Match env S m')
    (hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes)) {lim : List (Nat × Nat × Nat)}
    {e : Sym} (hS : StartLeaf S lim e) {w : E} (he : (e.eval env).toNat = w.c0.lane.toNat)
    (h1 : w.c1.lane.toNat = 0) (h2 : w.c2.lane.toNat = 0) : WordE m'.dmem (c.slot 1024) w := by
  obtain ⟨-, -, hw0, hw8, hw16, -⟩ := hS
  refine ⟨?_, ?_, ?_⟩
  · have := Match.slotWord hm hb0 (o := 1024) (by decide) hw0
    rwa [he] at this
  · have := Match.slotWord hm hb0 (o := 1032) (by decide) hw8
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, slot_plus c 1024 8, h1]
    exact this
  · have := Match.slotWord hm hb0 (o := 1040) (by decide) hw16
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, slot_plus c 1024 16, h2]
    exact this

omit [Host] in
/-- A limb's word's lane `1` is `0`. -/
theorem lit0_c1 [Kraken.Labels] {env : Env} (s : LS) (value j : Nat) :
    (Sym.lit 0).eval env = BitVec.ofNat 64 (fl s value j).c1.lane.toNat := by
  rw [show (fl s value j).c1.lane.toNat = 0 from rfl]; rfl

omit [Host] in
/-- A limb's word's lane `2` is `0`. -/
theorem lit0_c2 [Kraken.Labels] {env : Env} (s : LS) (value j : Nat) :
    (Sym.lit 0).eval env = BitVec.ofNat 64 (fl s value j).c2.lane.toNat := by
  rw [show (fl s value j).c2.lane.toNat = 0 from rfl]; rfl

/-- The handler's state at limb `1`'s and `2`'s start (`sLimb`): RBP the `Mem`. -/
theorem limb_match {s' : LS} {m' : MachineData} (h : On c s' L m') (hrbp : reg m' .rbp = c.ma) :
    Match (c.env m' [] [] 0) sLimb m' :=
  h.handler_match (regs := [(.rbp, .ptr 2 0)]) (ws := []) (al := []) (labs := []) (bd := [])
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp
      subst hp
      exact hrbp.trans ptr2_eval.symm)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)

/-- The handler's state with no extra region (`putS0`). -/
theorem putS0_match {s' : LS} {m' : MachineData} (h : On c s' L m') {ret : BitVec 64} :
    Match (c.env m' [] [] ret) putS0 m' :=
  h.handler_match (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil)

/-! ## The continuations -/

/-- **A limb's continuation** (`c0a`, `c0b`, `c1a`, `c1b`): from `PutSt` after `j` limbs at its
directive `i0`, a walk that writes nothing and keeps `rk`: `len = j`, `HintPost` at 242; else on at
`nxt`, `PutSt` kept and the registers `rk`. -/
theorem cont_step (hpl : Placed ExecuteMem.code k) {value base len j i0 nxt : Nat} {S : SState}
    {rk : List Reg64}
    (hw : run code jt [242, nxt] i0 putS0 =
      some [⟨[(eqC .r14 j, true)], S, .at 242⟩, ⟨[(eqC .r14 j, false)], S, .at nxt⟩])
    (hq : quietLeaf rk S = true) (hv1 : s.r.fp + value < maxCells)
    (hle : s.r.fp + base + len ≤ maxCells) (hj : j < 2 ^ 32) {s' : LS} {st : MachineState}
    (h : PutSt c true s L m [] st.data s' st.data)
    (hpe : putEach s.mem (s.r.fp + base) j (fl s value) = .ok s'.mem)
    (h14 : reg st.data .r14 = BitVec.ofNat 64 len) (hpc : st.pc = Host.addrOf (k + i0))
    (next : ∀ st' : MachineState, st'.pc = Host.addrOf (k + nxt) →
      PutSt c true s L m [] st.data s' st'.data → Match (c.env st.data [] [] 0) S st'.data →
      (∀ x ∈ rk, reg st'.data x = reg st.data x) → len ≠ j →
      Eventually (step1 Host.exe) (HintPost c k s L (.fieldLimbs value base len) sid m) st') :
    Eventually (step1 Host.exe) (HintPost c k s L (.fieldLimbs value base len) sid m) st := by
  have hwf : (c.env st.data [] [] 0).WFRo := h.on.env_wf (by simp) (by simp) (by simp)
  have hlen : len < 2 ^ 32 := by have : maxCells = 268435456 := rfl; omega
  have hc := eqC_eval (env := c.env st.data [] [] 0) (r := .r14) h14 hlen hj
  refine walk_then hpl hw hwf ⟨trivial, trivial, trivial⟩ hpc (putS0_match h.on)
    ⟨fun st' ⟨hm', ⟨hc', _⟩, hpc'⟩ ↦ ?_, fun st' ⟨hm', ⟨hc', _⟩, hpc'⟩ ↦ ?_, trivial⟩
  · have e : (eqC .r14 j).eval (c.env st.data [] [] 0) = true := hc'
    rw [hc] at e
    obtain rfl : len = j := of_decide_eq_true e
    obtain ⟨h', -⟩ := h.quiet hwf hm' hq (fun _ hx ↦ absurd hx List.not_mem_nil)
    exact .done _ (limb_done hv1 hle h' hpe hpc')
  · have e : (eqC .r14 j).eval (c.env st.data [] [] 0) = false := hc'
    rw [hc] at e
    obtain ⟨h', hk⟩ := h.quiet hwf hm' hq (fun _ hx ↦ absurd hx List.not_mem_nil)
    exact next st' hpc' h' hm' hk (of_decide_eq_false e)

/-- **After limb `2`** (1911, `c2W`): `len = 3` (`hintWF`: no more limbs, and not one or two), `HintPost` at 242. -/
theorem c2_step (hpl : Placed ExecuteMem.code k) {value base len : Nat}
    (hv1 : s.r.fp + value < maxCells) (hle : s.r.fp + base + len ≤ maxCells) {s' : LS}
    {st : MachineState} (h : PutSt c true s L m [] st.data s' st.data)
    (hpe : putEach s.mem (s.r.fp + base) 3 (fl s value) = .ok s'.mem)
    (h14 : reg st.data .r14 = BitVec.ofNat 64 len) (hl3 : len = 3) (hpc : st.pc = Host.addrOf (k + 1911)) :
    Eventually (step1 Host.exe) (HintPost c k s L (.fieldLimbs value base len) sid m) st := by
  have hwf : (c.env st.data [] [] (Host.addrOf (k + 8339)).toBitVec).WFRo :=
    h.on.env_wf (by simp) (by simp) (by simp)
  have hlen : len < 2 ^ 32 := by have : maxCells = 268435456 := rfl; omega
  have hc := eqC_eval (env := c.env st.data [] [] (Host.addrOf (k + 8339)).toBitVec) (r := .r14)
    (j := 3) h14 hlen (by decide)
  refine walk_then hpl c2W hwf ⟨trivial, rfl, trivial⟩ hpc (putS0_match h.on)
    ⟨fun st' ⟨hm', ⟨hc', _⟩, hpc'⟩ ↦ ?_,
      fun st' ⟨_, ⟨hc', _⟩, _⟩ ↦ absurd hl3 (of_decide_eq_false (hc.symm.trans hc')), trivial⟩
  have e : (eqC .r14 3).eval (c.env st.data [] [] (Host.addrOf (k + 8339)).toBitVec) = true := hc'
  rw [hc] at e
  obtain rfl : len = 3 := of_decide_eq_true e
  obtain ⟨h', -⟩ := h.quiet hwf hm' conts_quiet.2.2.2.2.2 (fun _ hx ↦ absurd hx List.not_mem_nil)
  exact .done _ (limb_done hv1 hle h' hpe hpc')

/-! ## The limbs -/

/-- **Limb `2`** from its start (1870, `LimbInv` after two limbs): `HintPost`. -/
theorem limb2_step (hpl : Placed ExecuteMem.code k) (hG : MemGrowSpec c.rt c.S)
    (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S) {value base len : Nat}
    {s' : LS} {st : MachineState} (I : LimbInv c s L m value base len 2 s' st.data)
    (hpc : st.pc = Host.addrOf (k + 1870)) :
    Eventually (step1 Host.exe) (HintPost c k s L (.fieldLimbs value base len) sid m) st := by
  have hon := I.put.on
  have hwf : (c.env st.data [] [] 0).WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hb0 : (c.env st.data [] [] 0).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb32 : s.r.fp + base + 2 < 2 ^ 32 := by
    have := I.le; have := I.lt; have : maxCells = 268435456 := rfl; omega
  have hcell := add32_eval (env := c.env st.data [] [] 0) (e := .reg .r15) (j := 2) I.r15 hb32
  have Hh := hon.held
  have hul : s'.mem.used < 2 ^ 64 := by have := lt_of_wordAt Hh.mem.mem.used; simpa using this
  have hgrow := usedLe_eval (E3.mem_load (o := 736) Hh.mem.mem.used) hul hcell (by omega)
  obtain ⟨hS, hr15, hrbp, hr14⟩ := s2W_leaves
  -- At the put's start (1879 or 3233).
  have key : ∀ st1 : MachineState, Match (c.env st.data [] [] 0) s2W.S0 st1.data →
      ((st1.pc = Host.addrOf (k + put2.iL) ∧ s.r.fp + base + 2 < s'.mem.used) ∨
        (st1.pc = Host.addrOf (k + put2.iG) ∧ s'.mem.used ≤ s.r.fp + base + 2)) →
      Eventually (step1 Host.exe) (HintPost c k s L (.fieldLimbs value base len) sid m) st1 := by
    intro st1 hm1 hi
    obtain ⟨hww, hff, -, -, -, hrsp⟩ := id hS
    obtain ⟨hon1, kl1, hst1⟩ := hon.leaf hwf hm1 hrsp hww hff
    have hPS : PutSt c true s L m put2.rs st1.data s' st1.data := I.put.restart hon1 kl1 hst1
    have k112 := hon.slot_kept hwf hm1 hww (by simp) (o := 112) (n := 8) (by decide) (by decide)
      (by decide) I.w112
    have hv : WordE st1.data.dmem (c.slot put2.q) (fl s value 2) :=
      start_word hm1 hb0 hS (by
        rw [show (Sym.load 0 120 8).eval (c.env st.data [] [] 0) = _ from E3.slot_load I.w112,
          E1.toNat_ofNat_lt (UInt64.toNat_lt _)]
        rfl) rfl rfl
    have hr : reg st1.data .r15 = BitVec.ofNat 64 (s.r.fp + base + 2) :=
      (hm1.regs .r15 _ hr15).trans hcell
    have hmr : reg st1.data .rbp = c.ma := (hm1.regs .rbp _ hrbp).trans ptr2_eval
    have h14 : reg st1.data .r14 = BitVec.ofNat 64 len := (hm1.regs .r14 _ hr14).trans I.r14
    obtain ⟨i1, hpc1, hi1⟩ : ∃ i1, st1.pc = Host.addrOf (k + i1) ∧
        ((i1 = put2.iL ∧ s.r.fp + base + 2 < s'.mem.used) ∨
          (i1 = put2.iG ∧ s'.mem.used ≤ s.r.fp + base + 2)) := by
      rcases hi with ⟨h, hlt⟩ | ⟨h, hge⟩
      exacts [⟨_, h, .inl ⟨rfl, hlt⟩⟩, ⟨_, h, .inr ⟨rfl, hge⟩⟩]
    refine ev_at hpc1 ((limb_put (sid := sid) hpl hG hC hSp I.v1 I.le put2_walks (j := 2) I.lt hPS
        I.each rfl hr hr hmr hv (E3.slot_load k112) (lit0_c1 s value 2)
        (lit0_c2 s value 2) hi1).bind fun st2 h2 ↦ ?_)
    rcases h2 with hpost | ⟨hpc2, s'', hPS2, hpe2, -⟩
    · exact .done _ hpost
    have hpc2' : st2.pc = Host.addrOf (k + 1911) := by rcases hpc2 with h | h <;> exact h
    exact c2_step hpl I.v1 I.le hPS2.rebase hpe2 ((hPS2.regs .r14 (by simp [put2])).trans h14)
      (Nat.le_antisymm I.lenLe I.lt) hpc2'
  refine walk_then hpl s2W hwf ⟨trivial, trivial, trivial⟩ hpc (limb_match hon I.rbp)
    ⟨fun st1 ⟨hm1, ⟨hc, _⟩, hpc1⟩ ↦ key st1 hm1 (.inr ⟨hpc1, ?_⟩),
      fun st1 ⟨hm1, ⟨hc, _⟩, hpc1⟩ ↦ key st1 hm1 (.inl ⟨hpc1, ?_⟩), trivial⟩
  · have e : (usedLe (.bin .add .W32 (.lit 2) (.reg .r15))).eval (c.env st.data [] [] 0) = true :=
      hc
    rw [hgrow] at e
    exact of_decide_eq_true e
  · have e : (usedLe (.bin .add .W32 (.lit 2) (.reg .r15))).eval (c.env st.data [] [] 0) = false :=
      hc
    rw [hgrow] at e
    exact Nat.lt_of_not_le (of_decide_eq_false e)

/-- **Limb `1`** from its start (1827, `LimbInv` after one limb): `HintPost`. -/
theorem limb1_step (hpl : Placed ExecuteMem.code k) (hG : MemGrowSpec c.rt c.S)
    (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S) {value base len : Nat}
    {s' : LS} {st : MachineState} (I : LimbInv c s L m value base len 1 s' st.data)
    (hpc : st.pc = Host.addrOf (k + 1827)) :
    Eventually (step1 Host.exe) (HintPost c k s L (.fieldLimbs value base len) sid m) st := by
  have hon := I.put.on
  have hnw := hon.frame_noWrap
  have hwf : (c.env st.data [] [] 0).WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hb0 : (c.env st.data [] [] 0).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb32 : s.r.fp + base + 1 < 2 ^ 32 := by
    have := I.le; have := I.lt; have : maxCells = 268435456 := rfl; omega
  have hcell : (Sym.un .trunc .W32 (.bin .add .W64 (.reg .r15) (.lit 1))).eval
      (c.env st.data [] [] 0) = BitVec.ofNat 64 (s.r.fp + base + 1) :=
    trunc_eval (addLit_eval (e := .reg .r15) I.r15) hb32
  have Hh := hon.held
  have hul : s'.mem.used < 2 ^ 64 := by have := lt_of_wordAt Hh.mem.mem.used; simpa using this
  have hgrow := usedLe_eval (E3.mem_load (o := 736) Hh.mem.mem.used) hul hcell (by omega)
  obtain ⟨hS, hrbx, hrbp, hr14, hr15⟩ := s1W_leaves
  -- At the put's start (1836 or 3194).
  have key : ∀ st1 : MachineState, Match (c.env st.data [] [] 0) s1W.S0 st1.data →
      ((st1.pc = Host.addrOf (k + put1.iL) ∧ s.r.fp + base + 1 < s'.mem.used) ∨
        (st1.pc = Host.addrOf (k + put1.iG) ∧ s'.mem.used ≤ s.r.fp + base + 1)) →
      Eventually (step1 Host.exe) (HintPost c k s L (.fieldLimbs value base len) sid m) st1 := by
    intro st1 hm1 hi
    obtain ⟨hww, hff, -, -, -, hrsp⟩ := id hS
    obtain ⟨hon1, kl1, hst1⟩ := hon.leaf hwf hm1 hrsp hww hff
    have hPS : PutSt c true s L m put1.rs st1.data s' st1.data := I.put.restart hon1 kl1 hst1
    have k96 := hon.slot_kept hwf hm1 hww (by simp) (o := 96) (n := 8) (by decide) (by decide)
      (by decide) I.w96
    have k112 := hon.slot_kept hwf hm1 hww (by simp) (o := 112) (n := 8) (by decide) (by decide)
      (by decide) I.w112
    have hv : WordE st1.data.dmem (c.slot put1.q) (fl s value 1) :=
      start_word hm1 hb0 hS (by
        rw [show (Sym.load 0 104 8).eval (c.env st.data [] [] 0) = _ from E3.slot_load I.w96,
          E1.toNat_ofNat_lt (UInt64.toNat_lt _)]
        rfl) rfl rfl
    have hr : reg st1.data .rbx = BitVec.ofNat 64 (s.r.fp + base + 1) :=
      (hm1.regs .rbx _ hrbx).trans hcell
    have hmr : reg st1.data .rbp = c.ma := (hm1.regs .rbp _ hrbp).trans ptr2_eval
    have h14 : reg st1.data .r14 = BitVec.ofNat 64 len := (hm1.regs .r14 _ hr14).trans I.r14
    have h15 : reg st1.data .r15 = BitVec.ofNat 64 (s.r.fp + base) :=
      (hm1.regs .r15 _ hr15).trans I.r15
    obtain ⟨i1, hpc1, hi1⟩ : ∃ i1, st1.pc = Host.addrOf (k + i1) ∧
        ((i1 = put1.iL ∧ s.r.fp + base + 1 < s'.mem.used) ∨
          (i1 = put1.iG ∧ s'.mem.used ≤ s.r.fp + base + 1)) := by
      rcases hi with ⟨h, hlt⟩ | ⟨h, hge⟩
      exacts [⟨_, h, .inl ⟨rfl, hlt⟩⟩, ⟨_, h, .inr ⟨rfl, hge⟩⟩]
    refine ev_at hpc1 ((limb_put (sid := sid) hpl hG hC hSp I.v1 I.le put1_walks (j := 1) I.lt hPS
        I.each rfl hr hr hmr hv (E3.slot_load k96) (lit0_c1 s value 1)
        (lit0_c2 s value 1) hi1).bind fun st2 h2 ↦ ?_)
    rcases h2 with hpost | ⟨hpc2, s'', hPS2, hpe2, hrm⟩
    · exact .done _ hpost
    -- After the put: R14, R15 and the word's lanes kept, RBP the `Mem`.
    have h14' : reg st2.data .r14 = BitVec.ofNat 64 len :=
      (hPS2.regs .r14 (by simp [put1])).trans h14
    have h15' : reg st2.data .r15 = BitVec.ofNat 64 (s.r.fp + base) :=
      (hPS2.regs .r15 (by simp [put1])).trans h15
    have hrbp' : reg st2.data .rbp = c.ma := hrm .rbp (by simp [put1])
    have w96 := hPS2.frame.wordAt hnw (o := 96) (by decide) (by decide) k96
    have w112 := hPS2.frame.wordAt hnw (o := 112) (by decide) (by decide) k112
    have go : ∀ {i0 : Nat} {S : SState} {rk : List Reg64},
        run code jt [242, 1870] i0 putS0 =
          some [⟨[(eqC .r14 2, true)], S, .at 242⟩, ⟨[(eqC .r14 2, false)], S, .at 1870⟩] →
        quietLeaf rk S = true → Reg64.r14 ∈ rk → Reg64.r15 ∈ rk →
        (∀ m', Match (c.env st2.data [] [] 0) S m' → (∀ x ∈ rk, reg m' x = reg st2.data x) →
          reg m' .rbp = c.ma) → st2.pc = Host.addrOf (k + i0) →
        Eventually (step1 Host.exe) (HintPost c k s L (.fieldLimbs value base len) sid m) st2 := by
      intro i0 S rk hw hq h14r h15r hrbpf hpc'
      refine cont_step hpl hw hq I.v1 I.le (by decide) hPS2.rebase hpe2 h14' hpc'
        fun st3 hpc3 h3 hm3 hk3 hne ↦ ?_
      exact limb2_step hpl hG hC hSp ⟨h3.rebase, hpe2, I.v1, I.le, by have := I.lt; omega,
        I.lenLe, (hk3 _ h14r).trans h14', (hk3 _ h15r).trans h15', hrbpf _ hm3 hk3,
        h3.frame.wordAt hnw (by decide) (by decide) w96,
        h3.frame.wordAt hnw (by decide) (by decide) w112⟩ hpc3
    rcases hpc2 with hpc2 | hpc2
    · exact go c1a conts_quiet.2.2.1 (by simp) (by simp)
        (fun _ _ hk ↦ (hk .rbp (by simp)).trans hrbp') hpc2
    · exact go c1b conts_quiet.2.2.2.1 (by simp) (by simp)
        (fun _ hm' _ ↦ (hm'.regs .rbp _ conts_quiet.2.2.2.2.1).trans ptr2_eval) hpc2
  refine walk_then hpl s1W hwf ⟨trivial, trivial, trivial⟩ hpc (limb_match hon I.rbp)
    ⟨fun st1 ⟨hm1, ⟨hc, _⟩, hpc1⟩ ↦ key st1 hm1 (.inr ⟨hpc1, ?_⟩),
      fun st1 ⟨hm1, ⟨hc, _⟩, hpc1⟩ ↦ key st1 hm1 (.inl ⟨hpc1, ?_⟩), trivial⟩
  · have e : (usedLe (.un .trunc .W32 (.bin .add .W64 (.reg .r15) (.lit 1)))).eval
        (c.env st.data [] [] 0) = true := hc
    rw [hgrow] at e
    exact of_decide_eq_true e
  · have e : (usedLe (.un .trunc .W32 (.bin .add .W64 (.reg .r15) (.lit 1)))).eval
        (c.env st.data [] [] 0) = false := hc
    rw [hgrow] at e
    exact Nat.lt_of_not_le (of_decide_eq_false e)

/-- **Limb `0`** from `GotWord` at 1781 (the run within `MAX_CELLS`): `HintPost`. -/
theorem limb0_step (hpl : Placed ExecuteMem.code k) (hG : MemGrowSpec c.rt c.S)
    (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S) {value base len : Nat}
    (H : On c s L m) (hv1 : s.r.fp + value < maxCells) {st : MachineState}
    (hW : GotWord c k s L m s.r.fp base len (s.mem.word (s.r.fp + value)) st)
    (hpc : st.pc = Host.addrOf (k + 1781)) (hle : s.r.fp + base + len ≤ maxCells) (hl3 : len ≤ 3) :
    Eventually (step1 Host.exe) (HintPost c k s L (.fieldLimbs value base len) sid m) st := by
  obtain ⟨hon, kl0, hst0, h15, h14, hbp, hbx, h112, -⟩ := hW
  have P0 : PutSt c true s L m [] st.data s st.data := PutSt.start H hon hst0 kl0
  have hnw := hon.frame_noWrap
  have hwf : (c.env st.data [] [] 0).WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hb0 : (c.env st.data [] [] 0).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hmc : maxCells = 268435456 := rfl
  have hlen : len < 2 ^ 32 := by omega
  have hb32 : s.r.fp + base < 2 ^ 32 := by omega
  have hz := zeroC_eval (env := c.env st.data [] [] 0) (r := .r14) h14 hlen
  have hcell := trunc_eval (env := c.env st.data [] [] 0) (e := .reg .r15) h15 hb32
  have Hh := hon.held
  have hul : s.mem.used < 2 ^ 64 := by have := lt_of_wordAt Hh.mem.mem.used; simpa using this
  have hgrow := usedLe_eval (E3.mem_load (o := 736) Hh.mem.mem.used) hul hcell (by omega)
  obtain ⟨hmem0, hrsp0, hS, h104, hrbx, hr13, hrbp, hr14, hr15⟩ := s0W_leaves
  -- At the put's start (1793 or 3155), `len ≠ 0`.
  have key : ∀ st1 : MachineState, Match (c.env st.data [] [] 0) s0W.S1 st1.data → len ≠ 0 →
      ((st1.pc = Host.addrOf (k + put0.iL) ∧ s.r.fp + base < s.mem.used) ∨
        (st1.pc = Host.addrOf (k + put0.iG) ∧ s.mem.used ≤ s.r.fp + base)) →
      Eventually (step1 Host.exe) (HintPost c k s L (.fieldLimbs value base len) sid m) st1 := by
    intro st1 hm1 hne hi
    obtain ⟨hww, hff, -, -, -, hrsp⟩ := id hS
    obtain ⟨hon1, kl1, hst1⟩ := hon.leaf hwf hm1 hrsp hww hff
    have hPS : PutSt c true s L m put0.rs st1.data s st1.data := P0.restart hon1 kl1 hst1
    have k96 : WordAt st1.data.dmem (c.slot 96) 8 (s.mem.word (s.r.fp + value)).c1.lane.toNat := by
      have := Match.slotWord hm1 hb0 (o := 96) (by decide) h104
      rwa [show ((Sym.reg .rbx).eval (c.env st.data [] [] 0)).toNat = _ from hbx] at this
    have k112 := hon.slot_kept hwf hm1 hww (by simp) (o := 112) (n := 8) (by decide) (by decide)
      (by decide) h112
    have hv : WordE st1.data.dmem (c.slot put0.q) (fl s value 0) :=
      start_word hm1 hb0 hS hbp rfl rfl
    have hr : reg st1.data .rbx = BitVec.ofNat 64 (s.r.fp + base) :=
      (hm1.regs .rbx _ hrbx).trans hcell
    have hrr : reg st1.data .r15 = BitVec.ofNat 64 (s.r.fp + base) :=
      (hm1.regs .r15 _ hr15).trans h15
    have hmr : reg st1.data .r13 = c.ma := (hm1.regs .r13 _ hr13).trans ptr2_eval
    have h14' : reg st1.data .r14 = BitVec.ofNat 64 len := (hm1.regs .r14 _ hr14).trans h14
    have he0 : reg st1.data .rbp = BitVec.ofNat 64 (fl s value 0).c0.lane.toNat :=
      (hm1.regs .rbp _ hrbp).trans (reg_of_toNat hbp)
    obtain ⟨i1, hpc1, hi1⟩ : ∃ i1, st1.pc = Host.addrOf (k + i1) ∧
        ((i1 = put0.iL ∧ s.r.fp + base < s.mem.used) ∨
          (i1 = put0.iG ∧ s.mem.used ≤ s.r.fp + base)) := by
      rcases hi with ⟨h, hlt⟩ | ⟨h, hge⟩
      exacts [⟨_, h, .inl ⟨rfl, hlt⟩⟩, ⟨_, h, .inr ⟨rfl, hge⟩⟩]
    refine ev_at hpc1 ((limb_put (sid := sid) hpl hG hC hSp hv1 hle put0_walks (j := 0) (by omega)
        hPS rfl (a := s.r.fp + base) rfl hr hrr hmr hv he0
        (lit0_c1 s value 0)
        (lit0_c2 s value 0) hi1).bind fun st2 h2 ↦ ?_)
    rcases h2 with hpost | ⟨hpc2, s'', hPS2, hpe2, hrm⟩
    · exact .done _ hpost
    -- After the put: R14, R15 and the word's lanes kept, RBP the `Mem`.
    have h14'' : reg st2.data .r14 = BitVec.ofNat 64 len :=
      (hPS2.regs .r14 (by simp [put0])).trans h14'
    have h15' : reg st2.data .r15 = BitVec.ofNat 64 (s.r.fp + base) :=
      (hPS2.regs .r15 (by simp [put0])).trans hrr
    have hrbp' : reg st2.data .rbp = c.ma := hrm .rbp (by simp [put0])
    have w96 := hPS2.frame.wordAt hnw (o := 96) (by decide) (by decide) k96
    have w112 := hPS2.frame.wordAt hnw (o := 112) (by decide) (by decide) k112
    have go : ∀ {i0 : Nat} {S : SState},
        run code jt [242, 1827] i0 putS0 =
          some [⟨[(eqC .r14 1, true)], S, .at 242⟩, ⟨[(eqC .r14 1, false)], S, .at 1827⟩] →
        quietLeaf [.r14, .r15, .rbp] S = true → st2.pc = Host.addrOf (k + i0) →
        Eventually (step1 Host.exe) (HintPost c k s L (.fieldLimbs value base len) sid m) st2 := by
      intro i0 S hw hq hpc'
      refine cont_step hpl hw hq hv1 hle (by decide) hPS2.rebase hpe2 h14'' hpc'
        fun st3 hpc3 h3 _ hk3 hne1 ↦ ?_
      exact limb1_step hpl hG hC hSp ⟨h3.rebase, hpe2, hv1, hle, by omega, hl3,
        (hk3 .r14 (by simp)).trans h14'', (hk3 .r15 (by simp)).trans h15',
        (hk3 .rbp (by simp)).trans hrbp', h3.frame.wordAt hnw (by decide) (by decide) w96,
        h3.frame.wordAt hnw (by decide) (by decide) w112⟩ hpc3
    rcases hpc2 with hpc2 | hpc2
    · exact go c0a conts_quiet.1 hpc2
    · exact go c0b conts_quiet.2.1 hpc2
  refine walk_then hpl s0W hwf ⟨trivial, trivial, trivial, trivial⟩ hpc (putS0_match hon)
    ⟨fun st1 ⟨hm1, ⟨hc, _⟩, hpc1⟩ ↦ ?_,
      fun st1 ⟨hm1, ⟨hc1, hc2, _⟩, hpc1⟩ ↦ key st1 hm1 ?_ (.inr ⟨hpc1, ?_⟩),
      fun st1 ⟨hm1, ⟨hc1, hc2, _⟩, hpc1⟩ ↦ key st1 hm1 ?_ (.inl ⟨hpc1, ?_⟩), trivial⟩
  · -- `len = 0`: no limb.
    have e : (zeroC .r14).eval (c.env st.data [] [] 0) = true := hc
    rw [hz] at e
    obtain rfl : len = 0 := of_decide_eq_true e
    obtain ⟨hd, -, -, hon1⟩ := hon.leaf_quiet hwf hm1 hmem0 hrsp0
    have hst1 : Step c s s [] st.data st1.data :=
      Step.of_fixed hon (fun p hp ↦ by rw [hd]; exact hp) (W := fun _ ↦ False)
        (fun p _ ↦ by rw [hd]) (fun _ hp ↦ hp.elim)
    exact .done _ (limb_done hv1 hle (P0.restart (rs' := []) hon1 (fun p _ ↦ by rw [hd]) hst1)
      rfl hpc1)
  · have e : (zeroC .r14).eval (c.env st.data [] [] 0) = false := hc2
    rw [hz] at e
    exact of_decide_eq_false e
  · have e : (usedLe (.un .trunc .W32 (.reg .r15))).eval (c.env st.data [] [] 0) = true := hc1
    rw [hgrow] at e
    exact of_decide_eq_true e
  · have e : (zeroC .r14).eval (c.env st.data [] [] 0) = false := hc2
    rw [hz] at e
    exact of_decide_eq_false e
  · have e : (usedLe (.un .trunc .W32 (.reg .r15))).eval (c.env st.data [] [] 0) = false := hc1
    rw [hgrow] at e
    exact Nat.lt_of_not_le (of_decide_eq_false e)

end

end ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs
