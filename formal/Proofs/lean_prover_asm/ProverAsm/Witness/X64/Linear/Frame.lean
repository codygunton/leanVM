module

public import ProverAsm.Witness.X64.Linear.Walks
public import ProverAsm.Witness.X64.Tramp.Round.Words
public import ProverAsm.Witness.X64.Confined

/-!
# `positions::linear`'s frame and its walks on the machine

From the entry state `m0` (`LinearPre`): `a` (RDI), `out` (RSI) and the frame `frameOf m0`, the
40984 bytes below RSP (`stackOf m0 linearStack`): the 40960 bytes of `c` (`[0, 20480)`) and `d`
(`[20480, 40960)`), then the three pushes.

- `Pre`: the entry's facts;
- `Base m0 d`: the facts every state from the entry's end on keeps: RSP the frame, the kept registers,
  memory changed only in `out` and the stack (`W`), the pushes;
- `FrameW`: words of the frame;
- `frame_walk`: a walk from a frame template (`frameT`) whose registers hold reaches its leaf;
  `frame_base`: the leaf keeps `Base` and the frame's words outside its writes;
- `count_loop`: a loop of `N` iterations, each from its invariant to the next's or out.
-/

namespace ProverAsm.Witness.X64.Linear

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Witness.X64.Lanes
open ProverX64V3Clmul.Keccak.WitnessXor
open ProverAsm.Witness.X64.Transpose (Keeps keeps_get)
open ProverAsm.Witness.X64.Tramp.Round (WordBytes load_of_wordBytes)
open ProverAsm.Statement.Keccak (LinearPre linearStack linearTables positionsBytes)
open ProverAsm.Statement (stackOf TablesAt BufAt)

@[expose] public section

section
variable [Kraken.Labels]

/-- The frame's base: the entry's RSP less the 40984 bytes `linear` uses below it. -/
def frameOf (m0 : MachineData) : BitVec 64 := stackOf m0 linearStack

/-- The bytes `linear` may change: `out` and the stack below the entry's RSP. -/
def W (m0 : MachineData) (p : BitVec 64) : Prop :=
  InRange (reg m0 .rsi) positionsBytes p ∨ InRange (frameOf m0) linearStack p

/-- **The bytes that a run entered at `m0` writes**: `out` and its stack with the return address. -/
def LinWr (m0 : MachineData) (q : BitVec 64) : Prop :=
  InRange (reg m0 .rsi) positionsBytes q ∨ ProverAsm.Runtime.scratchRet m0 linearStack q

/-- **The bytes that it reads**: `a`, the tables, and those that it writes. -/
def LinRd (m0 : MachineData) (q : BitVec 64) : Prop :=
  InRange (reg m0 .rdi) positionsBytes q ∨ (∃ t ∈ linearTables, InRange (Kraken.label! t.1).toBitVec t.2.length q) ∨
      LinWr m0 q

/-- The bytes of `F` at offsets `[lo, hi)`. -/
def Within (F : BitVec 64) (lo hi : Nat) (p : BitVec 64) : Prop :=
  F.toNat + lo ≤ p.toNat ∧ p.toNat < F.toNat + hi

/-- The `n` words of `V` at offset `off` of `F`. -/
def FrameW (d : DataMem) (F : BitVec 64) (off n : Nat) (V : Nat → BitVec 64) : Prop :=
  ∀ k < n, WordBytes d (F + BitVec.ofNat 64 (off + 8 * k)) (V k)

/-- **What every state from the entry's end on keeps**: RSP the frame, the registers `keepRegs`,
memory changed only in `W`, the pushed RBX, R14, R15. -/
structure Base (m0 d : MachineData) : Prop where
  rsp : rspOf d = frameOf m0
  keep : ∀ r ∈ keepRegs, reg d r = reg m0 r
  same : SameOutside m0.dmem d.dmem (W m0)
  kept : Kept m0.dmem d.dmem
  df : d.df = false
  rbx : WordBytes d.dmem (frameOf m0 + BitVec.ofNat 64 40960) (reg m0 .rbx)
  r14 : WordBytes d.dmem (frameOf m0 + BitVec.ofNat 64 40968) (reg m0 .r14)
  r15 : WordBytes d.dmem (frameOf m0 + BitVec.ofNat 64 40976) (reg m0 .r15)

/-- A frame template's environment at `d`, the frame at `F`. -/
def fEnv (t : Tpl) (d : MachineData) (F : BitVec 64) : Env := t.env d [(F, frameSize)] fun _ ↦ 0

end

end

public section

/-! ## Addresses -/

theorem toNat_off {x : BitVec 64} {n o : Nat} (hx : x.toNat + n ≤ 2 ^ 64) (ho : o < n) :
    (x + BitVec.ofNat 64 o).toNat = x.toNat + o :=
  toNat_add_ofNat _ _ (by omega)

/-- A byte at an offset below `n` of a range of `n` that does not wrap is in it. -/
theorem inRange_off {x : BitVec 64} {n o : Nat} (hx : x.toNat + n ≤ 2 ^ 64) (ho : o < n) :
    InRange x n (x + BitVec.ofNat 64 o) := by
  rw [inRange_iff hx, toNat_off hx ho]
  omega

/-- **A word stays** under writes that avoid its bytes. -/
theorem wordBytes_keep {d d' : DataMem} {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    {a x : BitVec 64} (h : WordBytes d a x) (hn : ∀ t < 8, ¬ R (a + BitVec.ofNat 64 t)) :
    WordBytes d' a x := fun t ht ↦ (hs _ (hn t ht)).trans (h t ht)

/-- Frame words stay under writes that avoid them. -/
theorem FrameW.keep {d d' : DataMem} {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    {F : BitVec 64} {off n : Nat} {V : Nat → BitVec 64} (h : FrameW d F off n V)
    (hn : ∀ k < n, ∀ t < 8, ¬ R (F + BitVec.ofNat 64 (off + 8 * k) + BitVec.ofNat 64 t)) :
    FrameW d' F off n V := fun k hk ↦ wordBytes_keep hs (h k hk) (hn k hk)

theorem FrameW.mono {d : DataMem} {F : BitVec 64} {off n n' : Nat} {V : Nat → BitVec 64}
    (h : FrameW d F off n V) (hn : n' ≤ n) : FrameW d F off n' V := fun k hk ↦ h k (by omega)

/-- `Within` the frame's bytes `[lo, hi)`, a word at offset `o` outside them is not. -/
theorem not_within {F : BitVec 64} {lo hi o t : Nat} (hF : F.toNat + 40992 ≤ 2 ^ 64)
    (ho : o + 8 ≤ 40992) (ht : t < 8) (h : o + 8 ≤ lo ∨ hi ≤ o) :
    ¬ Within F lo hi (F + BitVec.ofNat 64 o + BitVec.ofNat 64 t) := by
  rw [addr_add, Within, toNat_off hF (by omega)]
  omega

/-! ## A loop of `N` iterations -/

section
variable {R : MachineState → (MachineState → Prop) → Prop}

/-- **A loop of `N` iterations**: from iteration `n`'s invariant, each reaches the next one's, or
`Q` after the last. -/
theorem count_loop {N : Nat} {P : Nat → MachineState → Prop} {Q : MachineState → Prop}
    (step : ∀ n st, n < N → P n st →
      Eventually R (fun s ↦ (n + 1 < N ∧ P (n + 1) s) ∨ (n + 1 = N ∧ Q s)) st) :
    ∀ m n st, n + m + 1 = N → P n st → Eventually R Q st := by
  intro m
  induction m with
  | zero =>
    intro n st hn h
    refine (step n st (by omega) h).monoR fun s hs ↦ ?_
    rcases hs with ⟨hlt, -⟩ | ⟨-, hq⟩
    · omega
    · exact hq
  | succ m ih =>
    intro n st hn h
    refine (step n st (by omega) h).bindR fun s hs ↦ ?_
    rcases hs with ⟨-, hp⟩ | ⟨heq, -⟩
    · exact ih (n + 1) s (by omega) hp
    · omega

end

/-! ## Walks from a frame template -/

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem fEnv_base (t : Tpl) (d : MachineData) (F : BitVec 64) : (fEnv t d F).base 0 = F := rfl

theorem eval_ptr0 (t : Tpl) (d : MachineData) (F : BitVec 64) (o : Int) :
    (Sym.ptr 0 o).eval (fEnv t d F) = F + BitVec.ofInt 64 o := rfl

theorem eval_lit (env : Env) (n : Nat) : (Sym.lit n).eval env = BitVec.ofNat 64 n := rfl

theorem eval_reg (t : Tpl) (d : MachineData) (F : BitVec 64) (r : Reg64) :
    (Sym.reg r).eval (fEnv t d F) = reg d r := rfl

omit [Kraken.Labels] in
/-- A word of the frame, as a walk's load reads it. -/
theorem fEnv_load {t : Tpl} {d : MachineData} {F : BitVec 64} {o : Nat} {x : BitVec 64}
    (h : WordBytes d.dmem (F + BitVec.ofNat 64 o) x) : (fEnv t d F).load 0 o 8 = x :=
  load_of_wordBytes fun i hi ↦ by
    show d.dmem.get? (F + BitVec.ofNat 64 (o + i)) = _
    rw [← addr_add]
    exact h i hi

omit [Kraken.Labels] in
/-- The frame template's environment is well formed. -/
theorem fEnv_wf {regs : List (Reg64 × Sym)} {vregs : List (RegMm × List Sym)} {d : MachineData}
    {F : BitVec 64} (hmap : Mapped d.dmem F frameSize) (hnw : NoWrap F frameSize) :
    (fEnv (frameT regs vregs) d F).WFRo :=
  Tpl.wf_of (fun e he ↦ by
      simp only [List.mem_singleton] at he
      subst he
      exact ⟨hmap, hnw⟩)
    (fun r r' b b' n n' _ hne hb hb' ↦ by
      rcases r with _ | r
      · rcases r' with _ | r'
        · exact absurd rfl hne
        · simp at hb'
      · simp at hb)

/-- The frame template describes `d`. -/
theorem fEnv_match {regs : List (Reg64 × Sym)} {vregs : List (RegMm × List Sym)} {d : MachineData}
    {F : BitVec 64} (hrsp : rspOf d = F)
    (hregs : ∀ p ∈ regs, reg d p.1 = p.2.eval (fEnv (frameT regs vregs) d F))
    (hv : ∀ p ∈ vregs, VecOk (fEnv (frameT regs vregs) d F) p.2 (d.zmms.get512 p.1)) :
    Match (fEnv (frameT regs vregs) d F) (frameT regs vregs).S d :=
  Tpl.match_of (by simp [RegionsOk, frameT, frameSize]) (fun p hp ↦ by
      simp only [frameT, List.mem_cons] at hp
      rcases hp with rfl | hp
      · show rspOf d = F + BitVec.ofInt 64 0
        rw [hrsp]
        simp
      · exact hregs p hp)
    (by simp [frameT]) (by simp [frameT]) (by simp [frameT]) (by simp [frameT]) hv

omit [Kraken.Labels] in
/-- `litOk`'s leaf. -/
theorem litOk_spec {o : Option (List Leaf)} {j : Nat} {regs' : List (Reg64 × Sym)} {keep : List Reg64}
    {lim : List (Nat × Nat × Nat)} {extra : SState → Bool} (h : litOk o j regs' keep lim extra = true) :
    ∃ S, o = some [⟨[], S, .at j⟩] ∧ S.reg .rsp = some (.ptr 0 0) ∧
      (∀ p ∈ regs', S.reg p.1 = some p.2) ∧ Keeps S keep = true ∧ writesWithin S lim = true ∧
      extra S = true := by
  unfold litOk at h
  split at h
  · rename_i S j'
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hj, hr⟩, hregs⟩, hk⟩, hw⟩, he⟩ := h
    subst hj
    exact ⟨S, rfl, hr, hregs, hk, hw, he⟩
  · cases h

/-- A leaf's writes `[lo, hi)` of the frame region: memory outside them as it was. -/
theorem frame_within {t : Tpl} {d d' : MachineData} {F : BitVec 64} {S : SState}
    (hm : Match (fEnv t d F) S d') (hwf : (fEnv t d F).WFRo) {lo hi : Nat}
    (h : writesWithin S [(0, lo, hi)] = true) : SameOutside d.dmem d'.dmem (Within F lo hi) :=
  (hm.sameOutside_within hwf h).mono fun p ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ by
    simp only [List.mem_singleton] at hq
    subst hq
    simp only [fEnv, Tpl.env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨h1, h2⟩

/-- **A leaf's word**: where the newest writes of `v` cover the 8 bytes at offset `o` of region `r`,
they are `v`'s. -/
theorem wordBytes_of_findWrite {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    {r : Nat} {b : BitVec 64} {sz o : Nat} (hb : env.regions[r]? = some (b, sz)) (ho : o + 8 ≤ sz)
    {v : Sym} (hw : ∀ t < 8, findWrite r (o + t) S.mem = some (v, t)) :
    WordBytes d.dmem (b + BitVec.ofNat 64 o) (v.eval env) := fun t ht ↦ by
  rw [addr_add, hm.mem r b sz hb (o + t) (by omega)]
  unfold memByte
  rw [hw t ht]

end

section
variable [Host]

/-- **A walk from a frame template**: from `i`, its registers and vector registers holding, the
machine reaches its one leaf. -/
theorem frame_walk {Rd Wr : BitVec 64 → Prop} {k : Nat} (hp : Placed code k) {cuts : List Nat} {i j : Nat}
    {regs : List (Reg64 × Sym)} {vregs : List (RegMm × List Sym)} {S : SState}
    (hw : run code (jumpTable code) cuts i (frameT regs vregs).S = some [⟨[], S, .at j⟩])
    {d : MachineData} {F : BitVec 64} (hmap : Mapped d.dmem F frameSize) (hnw : NoWrap F frameSize)
    (hin : ∀ i < frameSize, Rd (F + BitVec.ofNat 64 i) ∧ Wr (F + BitVec.ofNat 64 i))
    (hrsp : rspOf d = F) (hregs : ∀ p ∈ regs, reg d p.1 = p.2.eval (fEnv (frameT regs vregs) d F))
    (hv : ∀ p ∈ vregs, VecOk (fEnv (frameT regs vregs) d F) p.2 (d.zmms.get512 p.1)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun s ↦ s.pc = Host.addrOf (k + j) ∧
      Match (fEnv (frameT regs vregs) d F) S s.data) ⟨d, Host.addrOf (k + i)⟩ :=
  ProverAsm.Runtime.walk_thenIn hp hw (fEnv_wf (regs := regs) (vregs := vregs) hmap hnw)
    (.of ⟨ProverAsm.Runtime.rwIn hin, trivial⟩) ⟨trivial, trivial⟩ rfl
    (fEnv_match hrsp hregs hv) ⟨fun _ hl ↦ .done _ ⟨hl.2.2, hl.1⟩, trivial⟩

end

/-! ## `Base` across a frame walk -/

section
variable [Kraken.Labels]

/-- The entry's stack: the frame, the pushes and the return address, data memory that does not
wrap. -/
structure Pre (m0 : MachineData) : Prop where
  pre : LinearPre m0
  top : (frameOf m0).toNat + 40992 ≤ 2 ^ 64
  rsp0 : (rspOf m0).toNat = (frameOf m0).toNat + 40984
  map : Mapped m0.dmem (frameOf m0) 40992

theorem pre_of {m0 : MachineData} (h : LinearPre m0) : Pre m0 := by
  obtain ⟨h1, h2, h3⟩ := h.2.1
  unfold linearStack at h1 h3
  have e : (frameOf m0).toNat = (rspOf m0).toNat - 40984 := by
    unfold frameOf stackOf linearStack
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 24 + 40960) (by decide)]
    have := (rspOf m0).isLt
    omega
  exact ⟨h, by rw [e]; omega, by rw [e]; omega, h3⟩

/-- **A part of the frame, the pushes and the return address** is the run's own. -/
theorem stack_in {m0 : MachineData} {o n : Nat} (h : o + n ≤ 40992) :
    ∀ i < n, LinRd m0 (frameOf m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      LinWr m0 (frameOf m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦
  have : LinWr m0 (frameOf m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    .inr (inRange_sub (a := frameOf m0) (N := 40992) h (by decide) hi)
  ⟨.inr (.inr this), this⟩

/-- `stack_in` from the frame's first byte. -/
theorem stack0_in {m0 : MachineData} {n : Nat} (h : n ≤ 40992) :
    ∀ i < n, LinRd m0 (frameOf m0 + BitVec.ofNat 64 i) ∧ LinWr m0 (frameOf m0 + BitVec.ofNat 64 i) := fun i hi ↦ by
  have := stack_in (m0 := m0) (o := 0) (n := n) (by omega) i hi
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

/-- A part of `a` is read. -/
theorem a_in {m0 : MachineData} {o n : Nat} (h : o + n ≤ 102400) :
    ∀ i < n, LinRd m0 (reg m0 .rdi + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun _ hi ↦
  .inl (inRange_sub (N := positionsBytes) h (by decide) hi)

/-- A part of `out` is read and written. -/
theorem out_in {m0 : MachineData} {o n : Nat} (h : o + n ≤ 102400) :
    ∀ i < n, LinRd m0 (reg m0 .rsi + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      LinWr m0 (reg m0 .rsi + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun _ hi ↦
  have : LinWr m0 _ := .inl (inRange_sub (N := positionsBytes) h (by decide) hi)
  ⟨.inr (.inr this), this⟩

/-- **`Base` after writes in the frame's bytes `[lo, hi)`**, `hi ≤ 40960`: RSP the frame,
`keepRegs` kept. -/
theorem base_of_within {m0 d d' : MachineData} (hpre : Pre m0) (hB : Base m0 d) {lo hi : Nat}
    (hhi : hi ≤ 40960) (hs : SameOutside d.dmem d'.dmem (Within (frameOf m0) lo hi))
    (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) (hrsp : rspOf d' = frameOf m0)
    (hkeep : ∀ r ∈ keepRegs, reg d' r = reg d r) : Base m0 d' := by
  have hF := hpre.top
  have pushOk : ∀ o, 40960 ≤ o → o + 8 ≤ 40984 → ∀ t < 8,
      ¬ Within (frameOf m0) lo hi (frameOf m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 t) :=
    fun o h1 h2 t ht ↦ not_within hF (by omega) ht (.inr (by omega))
  refine ⟨hrsp, fun r hr ↦ (hkeep r hr).trans (hB.keep r hr),
    (hB.same.trans hs).mono fun p hp ↦ hp.elim id fun h ↦ ?_, fun p hp ↦ hk p (hB.kept p hp),
    hdf.trans hB.df, wordBytes_keep hs hB.rbx (pushOk 40960 (by decide) (by decide)),
    wordBytes_keep hs hB.r14 (pushOk 40968 (by decide) (by decide)),
    wordBytes_keep hs hB.r15 (pushOk 40976 (by decide) (by decide))⟩
  refine .inr ?_
  obtain ⟨h1, h2⟩ := h
  rw [inRange_iff (by unfold linearStack; omega)]
  unfold linearStack
  omega

/-- **`Base` after a frame walk** whose writes are in the frame's bytes `[lo, hi)`, `hi ≤ 40960`,
RSP the frame, `keepRegs` kept. -/
theorem frame_base {m0 d d' : MachineData} (hpre : Pre m0) (hB : Base m0 d)
    {regs : List (Reg64 × Sym)} {vregs : List (RegMm × List Sym)} {S : SState}
    (hm : Match (fEnv (frameT regs vregs) d (frameOf m0)) S d') {lo hi : Nat} (hhi : hi ≤ 40960)
    (hw : writesWithin S [(0, lo, hi)] = true) (hrsp : S.reg .rsp = some (.ptr 0 0))
    (hk : Keeps S keepRegs = true) :
    Base m0 d' ∧ SameOutside d.dmem d'.dmem (Within (frameOf m0) lo hi) := by
  have hmap : Mapped d.dmem (frameOf m0) frameSize := fun i hi ↦
    hB.kept _ (hpre.map i (by unfold frameSize at hi; omega))
  have hwf := fEnv_wf (regs := regs) (vregs := vregs) hmap
    (show (frameOf m0).toNat + 40960 ≤ 2 ^ 64 by have := hpre.top; omega)
  have hs := frame_within hm hwf hw
  refine ⟨base_of_within hpre hB hhi hs (hm.kept_ro hwf) hm.df ?_
    fun r hr ↦ hm.regs _ _ (keeps_get hk hr), hs⟩
  rw [rspOf, hm.regs _ _ hrsp]
  show frameOf m0 + BitVec.ofInt 64 0 = _
  simp

end

end

end ProverAsm.Witness.X64.Linear
