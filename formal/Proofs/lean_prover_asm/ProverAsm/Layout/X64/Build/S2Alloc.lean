module

public import ProverAsm.Layout.X64.Build.S2Start
public import ProverAsm.Layout.X64.Build.S2AWalks
public import ProverAsm.Layout.X64.Build.S2AWalksLA
public import ProverAsm.Layout.X64.Build.S2AWalksUA
public import ProverAsm.Layout.X64.Build.WalkOk

/-!
# `split_stack` (S2): the allocations' facts

From `c574` (`q` allocated, `QAt`) to `c829` the allocations hand out the output words' `Vec` buffer (ghost 98,
`864` bytes), the `36` output blocks (ghosts 101 to 136), the input words' `Vec` buffer (ghost 99, `648` bytes)
and the `27` input blocks (ghosts 137 to 163), `8 · 2^steps` bytes each, `steps` the `Layout`'s `taus[KECCAK]`
(ghost 49, `start_taus`). The facts carry the blocks handed out so far, each with some byte a block handed out along
the fragment, pairwise apart (`Blks`), and `steps`' ghosts (`StepsG`).

A walk's leaves, besides `walkOkS`'s check, pass `leafA` (`S2AWalksA`, `S2AWalksLA`, `S2AWalksUA`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution
open LeanVM.Protocol.Verifier (opKeccak)

set_option Elab.async false

@[expose] public section

/-! ## Reading the checks -/

/-- A walk whose leaves pass `walkOkS` and `f`. -/
theorem walkA_and {A : Cut2} {tgt : Nat → Option Cut2} {res : Nat} (h1 : walkOkS A tgt res = true)
    {f : Leaf → Bool} (h2 : walkA A f = true) :
    (match run code jt cutsS2 A.i A.S with
      | some lv => lv.all fun lf => leafOkS A tgt res (limS2 A) lf && f lf
      | none => false) = true := by
  unfold walkOkS at h1
  unfold walkA at h2
  split at h1
  · rename_i lv hlv
    rw [hlv] at h2 ⊢
    simp only [List.all_eq_true, Bool.and_eq_true] at h1 h2 ⊢
    exact fun lf hl => ⟨h1 lf hl, h2 lf hl⟩
  · cases h1

/-- **A leaf `leafP` accepts** is a failed allocation's call after the null check `nul`, a panic's call, or the way
on. -/
theorem leafA_cases {nul : Option Nat} {rf : List (SBool × Bool) → Bool} {stop : Stop} {B : Cut2} {ex : List Nat}
    {chk : List (Nat × Sym) → List (SBool × Bool) → SState → Bool} {lf : Leaf}
    (h : leafP nul rf stop B ex chk lf = true) :
    ((failLf lf = true ∧ nullIs nul lf.conds = true) ∨
      (∃ i, lf.stop = .at i ∧ stopSites.contains i = true) ∧ rf lf.conds = true) ∨
      (lf.stop = stop ∧ chk (σOfX ex B lf.S) lf.conds lf.S = true) := by
  unfold leafP at h
  rw [Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact .inl (.inl (Bool.and_eq_true _ _ |>.mp h))
  · split at h
    · rename_i i hs
      rw [Bool.and_eq_true] at h
      exact .inl (.inr ⟨⟨i, hs, h.1⟩, h.2⟩)
    · cases h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact .inr h

theorem allOf_mem {α : Type} {P : α → Prop} {l : List α} (h : AllOf P l) {x : α} (hx : x ∈ l) : P x := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih h.2 hx

section
variable [Kraken.Labels] {env : Env}

/-- **A failed null check**: the block's ghost is not `0`. -/
theorem null_ne {cs : List (SBool × Bool)} (hc : CondsOk env cs) {j : Nat}
    (h : cs.contains (nullC j, false) = true) : env.vars j ≠ 0 := by
  have := allOf_mem hc (List.contains_iff_mem.mp h)
  exact ne_zero_of (show (!(nullC j).eval env) = true by rw [this]; rfl)

/-- **The block of the null check `nul`** (`NullG`): ghost `j`'s block null, for `some j`; none for `none`. -/
def NullG (nul : Option Nat) (g : Nat → BitVec 64) : Prop :=
  match nul with
  | some j => g j = 0
  | none => False

/-- **A taken null check** (`nullIs`): the block is null. -/
theorem nullIs_g {cs : List (SBool × Bool)} (hc : CondsOk env cs) {nul : Option Nat} (h : nullIs nul cs = true) :
    NullG nul env.vars := by
  cases nul with
  | none => cases h
  | some j =>
    have h1 : (nullC j).eval env = true := allOf_mem hc (List.contains_iff_mem.mp h)
    simp only [nullC, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
      beq_iff_eq] at h1
    exact h1

/-- **Ghosts kept**: `σ`'s entries the ghosts themselves. -/
theorem gOf_id {σ : List (Nat × Sym)} (h : σId σ = true) (j : Nat) : gOf σ env j = env.vars j := by
  have hl : ∀ s, σ.lookup j = some s → s = .var j := by
    intro s hs
    induction σ with
    | nil => cases hs
    | cons q σ ih =>
      simp only [σId, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
      simp only [List.lookup] at hs
      split at hs
      · rename_i he
        cases hs
        rw [h.1, show j = q.1 from (beq_iff_eq.mp he)]
      · exact ih h.2 hs
  unfold gOf sv
  cases hj : σ.lookup j with
  | none => rfl
  | some s => rw [Option.getD_some, hl s hj]; rfl

/-- **A call's ghosts with none from its leaf**: its result, else the source's. -/
theorem gC_nil (r : Reg64) (res : Nat) (d2 : MachineData) (j : Nat) :
    gC [] [(r, res)] [] env d2 j = if j = res then reg d2 r else env.vars j := by
  unfold gC
  by_cases hj : j = res
  · subst hj
    simp
  · have : ([(r, res)].find? fun q => q.2 == j) = none := by simp [Ne.symm hj]
    rw [this]
    simp only [List.find?_nil, hj, ↓reduceIte, sv, List.lookup_nil, Option.getD_none]
    rfl

end

/-! ## The `Layout`'s `taus[KECCAK]` -/

/-- `taus[KECCAK]`, the log of `build`'s steps. -/
abbrev stepsLog (a : BuildArgs) : Nat := a.layout.taus.toList.getD opKeccak 0

theorem stepsOf_eq (a : BuildArgs) : stepsOf a = 2 ^ stepsLog a := rfl

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Stp : MachineState → Prop} [StopOk Stp a]

/-- **The `Layout`'s `taus[KECCAK]`** (ghost 49), the start's word. -/
theorem start_taus (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) {it : BitVec 64}
    {g : Nat → BitVec 64} {d : MachineData} (hB : PB k it m0 g d) :
    g 49 = BitVec.ofNat 64 (stepsLog a) := by
  obtain ⟨-, -, -, -, hσ, -⟩ := hB
  have hb : (c0.envAt k (startG it m0) m0).base 0 = rspOf m0 - BitVec.ofNat 64 8 := by
    show ((c0.regions (startG it m0))[0]?.map (·.1)).getD 0 = _
    rw [c0_regions]
    rfl
  have ha : ∀ o, (c0.envAt k (startG it m0) m0).base 0 + BitVec.ofNat 64 (2440 + o) =
      off (proveBuildLoc.layout m0) o := fun o => by
    rw [hb, Fragment.fragBase_add m0 (by omega), show 2440 + o - 8 = 2432 + o by omega, BitVec.ofNat_add,
      ← BitVec.add_assoc]
    rfl
  have h152 : off (off (proveBuildLoc.layout m0) 112) (8 * 5) = off (proveBuildLoc.layout m0) 152 := by
    unfold off
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, htau, -⟩ := h.args
  rw [hσ 49 (by omega) (by omega), show sv σ0 49 = .load 0 2592 8 from rfl]
  refine (NativeRustcProverX64.Transcript.load_word (w := (a.layout.taus[5]).toUInt64) ?_).trans ?_
  · rw [show (2592 : Nat) = 2440 + 152 from rfl, ha, ← h152]
    exact (htau 5 (by omega)).2
  · simp [stepsLog, opKeccak, Vector.getElem_toList]
    rfl

end

/-! ## The arithmetic of `steps` -/

theorem and63 : ∀ s < 64, BinOp.apply .and .W32 (BitVec.ofNat 64 s) (BitVec.ofNat 64 63) = BitVec.ofNat 64 s := by
  decide +kernel

theorem shl1 : ∀ s < 64, BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 s) = BitVec.ofNat 64 (2 ^ s) := by
  decide +kernel

theorem shl8 : ∀ s < 61, BinOp.apply .shl .W64 (BitVec.ofNat 64 8) (BitVec.ofNat 64 s) =
    BitVec.ofNat 64 (8 * 2 ^ s) := by
  decide +kernel

/-- A byte written over a register's low byte is its low byte. -/
theorem low8_replaceLow (x : BitVec 64) (v : BitVec 8) : low .W8 (x.replaceLow v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e : ∀ n (y : BitVec n) (z : BitVec 8), y.append z = y ++ z := fun _ _ _ => rfl
  have hi' : i < 8 := hi
  simp only [low, Width.bits, BitVec.getLsbD_setWidth, BitVec.replaceLow, BitVec.drop, e, BitVec.getLsbD_append]
  simp [show i < 64 by omega, hi']

/-- `or` of bytes reads the low byte a `merge` wrote. -/
theorem or_merge (x y z : BitVec 64) :
    BinOp.apply .or .W8 (BinOp.apply .merge .W8 x y) z = BinOp.apply .or .W8 y z := by
  simp only [BinOp.apply, low8_replaceLow]

section
variable [Kraken.Labels] {env : Env}

theorem s49_eval {s : Nat} (hs : s < 64) (h49 : env.vars 49 = BitVec.ofNat 64 s) :
    s49.eval env = BitVec.ofNat 64 s := by
  show BinOp.apply .and .W32 (env.vars 49) (BitVec.ofNat 64 63) = _
  rw [h49, and63 s hs]

/-- **`w580`'s condition**: `steps < 61`. -/
theorem cond580_lt {s : Nat} (hs : s < 64) (h49 : env.vars 49 = BitVec.ofNat 64 s)
    (h : cond580.eval env = true) : s < 61 := by
  simp only [cond580, SBool.eval, Sym.eval, s49_eval hs h49, or_merge] at h
  revert h
  clear h49
  revert hs
  revert s
  decide +kernel

/-- **`w580`'s panic** needs `steps` of `61` or more. -/
theorem cond580_ge {s : Nat} (hs : s < 60) (h49 : env.vars 49 = BitVec.ofNat 64 s)
    (h : cond580.eval env = false) : False := by
  simp only [cond580, SBool.eval, Sym.eval, s49_eval (Nat.lt_trans hs (by decide)) h49, or_merge] at h
  revert h
  clear h49
  revert hs
  revert s
  decide +kernel

/-- **`w625`'s panic** needs `steps` of `60` or more. -/
theorem cond625_ge {s : Nat} (hs : s < 60) (h93 : env.vars 93 = BitVec.ofNat 64 s)
    (h : cond625.eval env = false) : False := by
  simp only [cond625, SBool.eval, Sym.eval, h93] at h
  revert h
  clear h93
  revert hs
  revert s
  decide +kernel

end

/-! ## The facts -/

section

/-- The stack `q`'s block: ghost 95, `8 · qLen` bytes. -/
def qB (g : Nat → BitVec 64) : BitVec 64 × Nat := (g 95, 8 * (g 94).toNat)

/-- `q`'s length (`QLen`), the dangling `8` with no slot. -/
def XQ (g : Nat → BitVec 64) : Prop := QLen g ∧ (g 94 = 0 → g 95 = 8)

/-- `build`'s steps' ghosts: `steps` (93), `2^steps` (96), `8 · 2^steps` (97), `steps < 61`; and the memory's length's
trailing zeros (100). -/
def StepsG (a : BuildArgs) (g : Nat → BitVec 64) : Prop :=
  g 93 = BitVec.ofNat 64 (stepsLog a) ∧ g 96 = BitVec.ofNat 64 (stepsOf a) ∧
    g 97 = BitVec.ofNat 64 (8 * stepsOf a) ∧ stepsLog a < 61 ∧ g 100 = UnOp.apply .ctz .W64 (g 24)

/-- The output blocks `0` to `k - 1` (ghosts from 101), `8 · 2^steps` bytes each. -/
def outs (a : BuildArgs) (g : Nat → BitVec 64) (k : Nat) : List (BitVec 64 × Nat) :=
  (List.range k).map fun w => (g (101 + w), 8 * stepsOf a)

/-- The input blocks `0` to `j - 1` (ghosts from 137). -/
def ins (a : BuildArgs) (g : Nat → BitVec 64) (j : Nat) : List (BitVec 64 × Nat) :=
  (List.range j).map fun v => (g (137 + v), 8 * stepsOf a)

/-- **A block `malloc` returned**, null or handed out along the fragment, none of `L`. -/
def NewB (σs : RtState) (m0 : MachineData) (gb : BitVec 64 × Nat) (x : BitVec 64 × Nat)
    (L : List (BitVec 64 × Nat)) (σ : RtState) (d : MachineData) : Prop :=
  x.1 = 0 ∨ Blk σs m0 gb x σ d ∧ ∀ y ∈ L, 0 < y.2 → y ≠ x

/-- **At `c574`**: `q` allocated. -/
def X574 (σs : RtState) (m0 : MachineData) (g : Nat → BitVec 64) (σ : RtState)
    (d : MachineData) : Prop :=
  XQ g ∧ Blks σs m0 (gbOf g) [qB g] σ d

/-- **At `c578`**: the output words' `Vec` buffer's `malloc` returned. -/
def X578 (σs : RtState) (m0 : MachineData) (g : Nat → BitVec 64) (σ : RtState)
    (d : MachineData) : Prop :=
  XQ g ∧ Blks σs m0 (gbOf g) [qB g] σ d ∧ NewB σs m0 (gbOf g) (g 98, 864) [qB g] σ d ∧ LiveApart σ d.dmem

/-- `q` and the output words' `Vec` buffer. -/
def L1 (g : Nat → BitVec 64) : List (BitVec 64 × Nat) := [qB g, (g 98, 864)]

/-- **At `c580`**: the output words' `Vec` buffer not null. -/
def X580 (σs : RtState) (m0 : MachineData) (g : Nat → BitVec 64) (σ : RtState)
    (d : MachineData) : Prop :=
  XQ g ∧ Blks σs m0 (gbOf g) (L1 g) σ d

variable {σs : RtState} {m0 : MachineData} {gb : BitVec 64 × Nat}

/-- `QAt` is `c574`'s facts. -/
theorem X574.of_qAt {g : Nat → BitVec 64} {σ : RtState} {d : MachineData} (h : QAt σs m0 g σ d) :
    X574 σs m0 g σ d := by
  obtain ⟨hq, h0 | ⟨hpos, hb⟩⟩ := h
  · refine ⟨⟨hq, fun _ => h0.2⟩, fun x hx hp => ?_, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton.mp hx] at hp
    simp [qB, h0.1] at hp
  · refine ⟨⟨hq, fun h0 => by rw [h0] at hpos; exact absurd hpos (by decide)⟩, fun x hx _ => ?_,
      List.pairwise_singleton _ _⟩
    rw [List.mem_singleton.mp hx]
    exact hb

/-- **`malloc`'s result** is `NewB` of the blocks before it. -/
theorem NewB.of_malloc {L : List (BitVec 64 × Nat)} {σ σ' : RtState} {d d' : MachineData}
    (hL : Blks σs m0 gb L σ d) {x : BitVec 64 × Nat}
    (h : x.1 = 0 ∨ (Blk σs m0 gb x σ' d' ∧ x ∉ σ.live)) : NewB σs m0 gb x L σ' d' :=
  h.imp id fun ⟨hb, hn⟩ => ⟨hb, fun y hy hp hxy => hn (hxy ▸ (hL.1 y hy hp).1.1.1)⟩

/-- `NewB` across a step that keeps the live blocks and the blocks handed out. -/
theorem NewB.keep {x : BitVec 64 × Nat} {L : List (BitVec 64 × Nat)} {σ σ' : RtState} {d d' : MachineData}
    (h : NewB σs m0 gb x L σ d) (hkb : KeepsB σs m0 σ σ' d d') (hl : ∀ y ∈ σ.live,
        y ∈ σ'.live) : NewB σs m0 gb x L σ' d' :=
  h.imp id fun ⟨hb, hn⟩ => ⟨hb.keep hkb (hl _ hb.1.1.1), hn⟩

/-- **A block not null** joins the blocks before it. -/
theorem NewB.add {x : BitVec 64 × Nat} {L : List (BitVec 64 × Nat)} {σ : RtState} {d : MachineData}
    (h : NewB σs m0 gb x L σ d) (hL : Blks σs m0 gb L σ d) (hx : x.1 ≠ 0) (hla : LiveApart σ d.dmem) :
    Blks σs m0 gb (L ++ [x]) σ d := by
  rcases h with h | ⟨hb, hn⟩
  · exact absurd h hx
  · exact hL.snoc hla hb hn

/-- `LiveApart` across a step that keeps data memory. -/
theorem LiveApart.keep {σ : RtState} {d d' : DataMem} (h : LiveApart σ d) (hk : Kept d d') : LiveApart σ d' :=
  ⟨h.1, h.2.1, fun b hb => ⟨fun i hi => hk _ ((h.2.2 b hb).1 i hi), (h.2.2 b hb).2⟩⟩

end

/-! ## Ghosts that agree -/

theorem XQ.congr {g g' : Nat → BitVec 64} (h : XQ g) (he : ∀ j < 96, g' j = g j) : XQ g' := by
  unfold XQ QLen qLenV at *
  rw [he 94 (by omega), he 95 (by omega), he 42 (by omega), he 43 (by omega)]
  exact h

theorem qB_congr {g g' : Nat → BitVec 64} (he : ∀ j < 96, g' j = g j) : qB g' = qB g := by
  unfold qB
  rw [he 94 (by omega), he 95 (by omega)]

theorem StepsG.congr {a : BuildArgs} {g g' : Nat → BitVec 64} (h : StepsG a g)
    (he : ∀ j, j < 98 ∨ j = 100 → g' j = g j) : StepsG a g' := by
  unfold StepsG at *
  rw [he 93 (by omega), he 96 (by omega), he 97 (by omega), he 100 (by omega), he 24 (by omega)]
  exact h

theorem ins_congr {a : BuildArgs} {g g' : Nat → BitVec 64} {j : Nat} (he : ∀ i < 137 + j, g' i = g i) :
    ins a g' j = ins a g j :=
  List.map_congr_left fun v hv => by rw [he (137 + v) (by have := List.mem_range.mp hv; omega)]

/-! ## The steps -/

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S Sr : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Stp : MachineState → Prop} [StopOk Stp a]

/-- **A walk of the allocations** whose leaves pass `walkOkS` and `f`. -/
theorem walkS2 (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 Out H A P g st rel) {tgt : Nat → Option Cut2} {res : Nat}
        (h1 : walkOkS A tgt res = true)
    {f : Leaf → Bool} (h2 : walkA A f = true) {Q : MachineState → Prop}
    (cont : ∀ lf, leafOkS A tgt res (limS2 A) lf = true → f lf = true → ∀ st',
      lf.Holds (A.envAt k g st.data) k st' → Eventually (step1 Host.exe) Q st')
    (hi : A.i ∉ (fenceS2).B := by first | decide +kernel | exact of_decide_eq_true rfl) :
    Eventually (step1 Host.exe) Q st :=
  At2.walkOk (hp.walkFrom hi) hA (walkA_and h1 h2) (fun _ hl => leafOkS_ret (Bool.and_eq_true _ _ |>.mp hl).1)
    fun lf hl => cont lf (Bool.and_eq_true _ _ |>.mp hl).1 (Bool.and_eq_true _ _ |>.mp hl).2

omit [StopOk Stp a] in
/-- **A leaf at a stop's call** in a walk of the allocations: a failed allocation (`FailStop`, with what the leaf
gives of it, `F`), or the run is in `Stp`, a panic's conditions `rf` refuted by the arguments' facts. -/
theorem stop_leafAC [PanicOk Stp a] (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 Out H A P g st rel) (hrs : A.rs[0]? = some (17, 2896))
    {tgt : Nat → Option Cut2} {res : Nat} {lim : List (Nat × Nat × Nat)} {lf : Leaf}
        (hl : leafOkS A tgt res lim lf = true)
    {rf : List (SBool × Bool) → Bool} {F : Prop}
    (hs : (failLf lf = true ∧ F) ∨ (∃ i, lf.stop = .at i ∧ stopSites.contains i = true) ∧ rf lf.conds = true)
    (hrf : ∀ cs, rf cs = true → CondsOk (A.envAt k g st.data) cs → StopFacts a → False)
    (hh : lf.Holds (A.envAt k g st.data) k st1) :
    Eventually (step1 Host.exe) (fun s => Stp s ∨ (FailStop s ∧ F)) st1 := by
  obtain ⟨hm, hc, hpc⟩ := hh
  obtain ⟨d, hd, hi⟩ : ∃ i, lf.stop = .at i ∧ stopSites.contains i = true := hs.elim (failLf_at ·.1) (·.1)
  have hrsp : lf.S.reg .rsp = some (.ptr 0 8) := by
    rcases leafOkS_cases hl with ⟨i, hs', -, hrsp⟩ | ⟨i, B, hs', hi', -⟩ | ⟨B, hs', -⟩
    · exact hrsp
    · rw [hd] at hs'
      cases hs'
      rw [hi] at hi'
      cases hi'
    · rw [hd] at hs'
      cases hs'
  rw [hd] at hpc
  rcases hs with ⟨hs, hF⟩ | ⟨-, hs⟩
  · exact (fail_leaf_rawB hp hA hrs hm hrsp hs hd hpc).mono fun _ h => .inr ⟨h, hF⟩
  · exact (panic_leafB hp hA hrs hm hrsp (List.contains_iff_mem.mp hi) hpc (hrf _ hs hc)).mono fun _ h => .inl h

/-- **A leaf at a stop's call** in a walk of the allocations: the run is in `Stp`, a panic's conditions `rf` refuted
by the arguments' facts. -/
theorem stop_leafA (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 Out H A P g st rel) (hrs : A.rs[0]? = some (17, 2896))
    {tgt : Nat → Option Cut2} {res : Nat} {lim : List (Nat × Nat × Nat)} {lf : Leaf}
        (hl : leafOkS A tgt res lim lf = true)
    {rf : List (SBool × Bool) → Bool}
    (hs : failLf lf = true ∨ (∃ i, lf.stop = .at i ∧ stopSites.contains i = true) ∧ rf lf.conds = true)
    (hrf : ∀ cs, rf cs = true → CondsOk (A.envAt k g st.data) cs → StopFacts a → False)
    (hh : lf.Holds (A.envAt k g st.data) k st1) : Eventually (step1 Host.exe) Stp st1 :=
  (stop_leafAC (Stp := Stp) (a := a) hp hA hrs hl (hs.imp_left (⟨·, trivial⟩)) hrf hh).mono fun s h =>
    h.elim id fun h => StopOk.fail (a := a) s h.1

/-- The register a `malloc` leaf names, its value. -/
theorem mallocA_regs {env : Env} {S' : SState} {d : MachineData} (hm : Match env S' d) {rdi : Sym}
    (h : mallocA rdi S' = true) : reg d .rdi = rdi.eval env ∧ S'.reg .rsp = some (.ptr 0 0) := by
  simp only [mallocA, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨hm.regs _ _ h.1, h.2⟩

end

end

end ProverAsm.Layout.X64.Build
