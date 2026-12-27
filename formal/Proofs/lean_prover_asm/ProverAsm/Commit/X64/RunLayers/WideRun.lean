module

public import ProverAsm.Commit.X64.Merkle.Eval
public import ProverAsm.Commit.X64.RunLayers.WideCalls
public import ProverAsm.Runtime.X64.ClaimConf
public import ProverAsm.Runtime.Word
public import ProverAsm.Witness.X64.Tramp.Stream
import all ProverX64V3Clmul.Ntt.GatheredRun.BlockWalks
import all ProverAsm.Commit.X64.RunLayers.WideWalks
import ProverAsm.Heavy

/-!
# `run_layers` with a table of its own dimension: `RunLayersWide`

`run_layers_wide` proves the open input `RunLayersWide` of the closure in `GatheredPass::run`, from the placed code and
the contracts of the three leaves. Its parts:

- `AtSweep L o`: at the head of the loop over the sweeps (44), before layer `L`, with the source `o`.
- `AtBlk r L b o`: at the head of the loop over a sweep's blocks, with `b` blocks done.
- `AtEnd`: at the return (286), with the layers done.
- `enter`: from the entry to 27, with the copy of the source by `memcpy` if there is no layer. `begin_run`: from 27 to
  the first sweep, or to the return.
- `sweep_head`, `blk_call`, `blk_next`: the head of a sweep, a block's call, and its return, with no list of live rows.
  `sweep_end` and `sweep_more`: the end of a sweep. `blks_run`, `sweeps_run`: the two loops. `exit_run`: the return.
- `call_run`: the whole call, from the run of a sweep (`SweepRun`). `sweep_all` gives it with no list, and
  `RunLayers/LiveRun.lean` with a list.
-/

namespace ProverAsm.Commit.X64.RunLayers.Wide

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Model.Ntt
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.GatheredRun (RunLayersWide RunLayersWidePre RunLayersWidePost LayersRd apart_of regsOk
  leaf_reg toRun add_ev sub_ev lt_ev eq_ev pow_eval slab_eval octL quadL loneL OctIn QuadIn LoneIn
  lanesOf layersWide bytes_of_kAt)
open ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers (code)

set_option Elab.async false

@[expose] public section

/-- The head of the loop over the blocks of a sweep of `r` layers, and the return of its call. -/
def headR : Nat → Nat
  | 3 => 250
  | 2 => 261
  | _ => 275
def retR : Nat → Nat
  | 3 => 254
  | 2 => 265
  | _ => 279

namespace WCx

/-- The arguments and the return address, as the caller writes them. -/
def argW (X : WCx) : List (Nat × BitVec 64) :=
  [(232, BitVec.ofNat 64 X.a.numNtts), (240, BitVec.ofNat 64 X.a.first), (248, BitVec.ofNat 64 X.a.outer),
    (256, BitVec.ofNat 64 X.a.sub), (264, BitVec.ofNat 64 (stackArg X.m0 5)),
    (272, BitVec.ofNat 64 (stackArg X.m0 6)), (224, BitVec.ofNat 64 (wordOf X.m0.dmem (rspOf X.m0) 8))]

/-- The words that the prologue writes. -/
def saveW (X : WCx) : List (Nat × BitVec 64) :=
  [(216, reg X.m0 .rbp), (208, reg X.m0 .r15), (200, reg X.m0 .r14), (192, reg X.m0 .r13), (184, reg X.m0 .r12),
    (176, reg X.m0 .rbx), (32, X.a.bufPtr), (40, reg X.m0 .rdi), (128, reg X.m0 .rcx), (136, reg X.m0 .r8)]

/-- The words after the prologue: the source of the call, and those that hold to the return. -/
def startW (X : WCx) : List (Nat × BitVec 64) := (128, (X.src.map (·.1)).getD 0) :: (X.baseW ++ srcW X.src)

/-- **At the head of the loop over the sweeps**, before layer `L`, with the source `o`. -/
structure AtSweep [Host] (X : WCx) (k L : Nat) (o : Option (BitVec 64 × Nat)) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 44)
  rsp : rspOf st.data = fw X.m0 8
  ins : X.InW (X.runW L o) st.data
  r13 : reg st.data .r13 = fw X.m0 56
  r14 : reg st.data .r14 = BitVec.ofNat 64 X.a.N
  rbp : reg st.data .rbp = BitVec.ofNat 64 L
  rbx : reg st.data .rbx = BitVec.ofNat 64 X.a.buf.length
  rows : RowsAt X.D X.a (X.ip o) L 0 st.data.dmem
  src : o = none ∨ o = X.src
  lo : X.a.first ≤ L
  hi : L < X.a.N

/-- **In a sweep of `r` layers from `L`** at directive `i`, with `b` blocks done, a number that `g` has, in the turn of
block `c`. -/
structure AtBlk [Host] (X : WCx) (k i r L b c : Nat) (g : Reg64) (o : Option (BitVec 64 × Nat)) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + i)
  rsp : rspOf st.data = fw X.m0 8
  ins : X.InW (X.blockW L r o) st.data
  r12 : reg st.data .r12 = BitVec.ofNat 64 (2 ^ (L - X.a.outer))
  r13 : reg st.data .r13 = fw X.m0 56
  r14 : reg st.data .r14 = BitVec.ofNat 64 X.a.N
  cnt : reg st.data g = BitVec.ofNat 64 b
  rows : RowsAt X.D X.a (X.ip o) L b st.data.dmem
  src : o = none ∨ o = X.src
  num : X.Sweep r L c

/-- **At the return**: the layers are done. -/
structure AtEnd [Host] (X : WCx) (k : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 286)
  rsp : rspOf st.data = fw X.m0 8
  ins : X.InW X.baseW st.data
  rows : RowsAt X.D X.a X.a.bufPtr X.a.N 0 st.data.dmem

/-- **After the prologue** (27). The rows are at `X.ip o`, or the copy is made: then there is no layer. -/
structure AtBegin [Host] (X : WCx) (k : Nat) (o : Option (BitVec 64 × Nat)) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 27)
  rsp : rspOf st.data = fw X.m0 8
  ins : X.InW X.startW st.data
  r14 : reg st.data .r14 = BitVec.ofNat 64 X.a.N
  rbp : reg st.data .rbp = BitVec.ofNat 64 X.a.first
  rbx : reg st.data .rbx = BitVec.ofNat 64 X.a.buf.length
  rows : RowsAt X.D X.a (X.ip o) X.a.first 0 st.data.dmem
  src : (o = X.src ∧ (X.src = none ∨ X.a.first < X.a.N)) ∨ (o = none ∧ X.a.N ≤ X.a.first)

end WCx

end

public section

/-! ## The values -/

section
variable [Kraken.Labels] {env : Env}

theorem leftW_ev {n l : Nat} (h14 : env.regs .r14 = BitVec.ofNat 64 n) (hbp : env.regs .rbp = BitVec.ofNat 64 l)
    (h : l ≤ n) : leftW.eval env = BitVec.ofNat 64 (n - l) := sub_ev (a := .reg .r14) (b := .reg .rbp) h14 hbp h

/-- The shift count is the number of the layers left. -/
theorem cntW_ev {n : Nat} (h : leftW.eval env = BitVec.ofNat 64 n) (hn : n < 64) :
    cntW.eval env = BitVec.ofNat 64 n := by
  have key : ∀ n < 64, BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 n)) (BitVec.ofNat 64 63) =
      BitVec.ofNat 64 n := by decide +kernel
  refine Eq.trans ?_ (key n hn)
  rw [← h]
  rfl

/-- **The code's choice of a sweep's layers is the model's**, as `radS_eval`. -/
theorem radW_ev {n : Nat} (h : leftW.eval env = BitVec.ofNat 64 n) (hn : n < 64) :
    radW.eval env = BitVec.ofNat 64 (radixLayers n) := by
  have key : ∀ n < 64, (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 4) = true then
        (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 3) = true then BitVec.ofNat 64 n
          else BitVec.ofNat 64 3)
      else if CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 6148914691236517205)
          (BinOp.apply .mul .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 12297829382473034411)))
          (BitVec.ofNat 64 6148914691236517205) = true then BitVec.ofNat 64 2
        else (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 3) = true then BitVec.ofNat 64 n
          else BitVec.ofNat 64 3)) = BitVec.ofNat 64 (radixLayers n) := by decide +kernel
  refine Eq.trans ?_ (key n hn)
  rw [← h]
  rfl

/-- **The blocks of a sweep.** -/
theorem blocksW_ev {l u : Nat} (hbp : env.regs .rbp = BitVec.ofNat 64 l) (hu : env.load 1 24 8 = BitVec.ofNat 64 u)
    (h : u ≤ l) (hl : l < 64) : blocksW.eval env = BitVec.ofNat 64 (2 ^ (l - u)) := by
  have key : ∀ l < 64, ∀ u < 64, u ≤ l → BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BinOp.apply .sub .W32
      (UnOp.apply .trunc .W32 (BitVec.ofNat 64 l)) (BitVec.ofNat 64 u)) = BitVec.ofNat 64 (2 ^ (l - u)) := by
    decide +kernel
  refine Eq.trans ?_ (key l hl u (by omega) h)
  rw [← hbp, ← hu]
  rfl

omit [Kraken.Labels] in
/-- A block's words: `w << n`. -/
theorem shl_ev {w n : Nat} (hn : n < 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 w) (BitVec.ofNat 64 n) = BitVec.ofNat 64 (2 ^ n * w) := by
  have key : ∀ n < 64, shiftCount .W64 (BitVec.ofNat 64 n) = n := by decide +kernel
  simp only [BinOp.apply, low_W64, ext_W64, key n hn]
  change BitVec.ofNat 64 w <<< n = _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod, Nat.mul_comm]

omit [Kraken.Labels] in
/-- The low byte of a register whose low byte is `v`'s. -/
theorem low_merge (x v : BitVec 64) : low .W8 (BinOp.apply .merge .W8 x v) = low .W8 v := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_low]
  show (x.replaceLow (low .W8 v)).toNat % 2 ^ Width.W8.bits = _
  rw [ProverAsm.Commit.X64.Merkle.toNat_replaceLow8]
  have h := (low .W8 v).isLt
  simp only [Width.bits] at h ⊢
  omega

omit [Kraken.Labels] in
/-- The code's test of two flags: each is a byte of a register that the code sets, and their `or` is not 0. -/
theorem flags_ev (x y : BitVec 64) (p q : Bool) :
    (!CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (BinOp.apply .merge .W8 x (if p then BitVec.ofNat 64 1 else
      BitVec.ofNat 64 0)) (BinOp.apply .merge .W8 y (if q then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
      (BitVec.ofNat 64 0)) = (p || q) := by
  show (!(low .W8 (ext .W8 (low .W8 (BinOp.apply .merge .W8 x (if p then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) |||
    low .W8 (BinOp.apply .merge .W8 y (if q then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))) ==
      low .W8 (BitVec.ofNat 64 0))) = _
  rw [low_merge, low_merge]
  cases p <;> cases q <;> decide

/-- **There is no copy at the entry**: no source, or a layer. -/
theorem skip_ev {n f : Nat} (h9 : env.regs .r9 = BitVec.ofNat 64 n) (hf : env.load 1 16 8 = BitVec.ofNat 64 f)
    (hn : n < 2 ^ 64) (hf' : f < 2 ^ 64) : cSkip.eval env = true ↔ env.regs .rcx = 0 ∨ f < n := by
  have e : cSkip.eval env = (cBelow.eval env || cNull.eval env) := flags_ev _ _ _ _
  rw [e, Bool.or_eq_true]
  have h1 : cBelow.eval env = true ↔ f < n := by
    show (low .W64 (env.load 1 16 8)).ult (low .W64 (env.regs .r9)) = true ↔ _
    rw [low_W64, low_W64, hf, h9]
    show decide ((BitVec.ofNat 64 f).toNat < (BitVec.ofNat 64 n).toNat) = true ↔ _
    rw [decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf', Nat.mod_eq_of_lt hn]
  have h2 : cNull.eval env = true ↔ env.regs .rcx = 0 := by
    show (low .W64 (BinOp.apply .and .W64 (env.regs .rcx) (env.regs .rcx)) == low .W64 (BitVec.ofNat 64 0)) = true ↔ _
    simp only [BinOp.apply, low_W64, ext_W64, beq_iff_eq]
    change env.regs .rcx &&& env.regs .rcx = 0 ↔ _
    rw [BitVec.and_self]
  rw [h1, h2]
  exact Or.comm

/-- The next layer. -/
theorem nextW_ev {r L : Nat} (h : (Sym.load 0 16 8).eval env = BitVec.ofNat 64 L) :
    (nextW r).eval env = BitVec.ofNat 64 (L + r) := by
  unfold nextW
  split
  next h1 =>
    subst h1
    exact add_ev h rfl
  next => exact (add_ev (a := .lit r) (m := r) rfl h).trans (by rw [Nat.add_comm])

end

/-- A test that is negated. -/
theorem neg_ev [Kraken.Labels] {env : Env} {c : SBool} {P : Prop} (h : c.eval env = true ↔ P) :
    (SBool.not c).eval env = true ↔ ¬ P := by
  rw [← h]
  show (!c.eval env) = true ↔ _
  cases c.eval env <;> decide

/-- Leaves that end a run. -/
theorem allOf_done {R : MachineState → (MachineState → Prop) → Prop} {H : Leaf → MachineState → Prop}
    {P : MachineState → Prop} : ∀ {lv : List Leaf}, AllOf (fun lf => ∀ st', H lf st' → P st') lv →
      AllOf (fun lf => ∀ st', H lf st' → Eventually R P st') lv
  | [], _ => trivial
  | _ :: _, h => ⟨fun st' hs => .done _ (h.1 st' hs), allOf_done h.2⟩

/-- A test that a leaf takes the other way. -/
theorem ne_of_false {c : Bool} {P : Prop} (h : c = true ↔ P) (hc : c = false) : ¬ P := fun hp => by
  rw [h.mpr hp] at hc
  exact Bool.false_ne_true hc.symm

namespace WCx

section
variable [Host] {X : WCx} {k N : Nat} {st : MachineState}

omit [Host] in
theorem ptr_ev (d : MachineData) (ret : BitVec 64) (o : Nat) :
    (envW X.m0 d ret).base 0 + BitVec.ofInt 64 (o : Int) = fw X.m0 o := by
  rw [BitVec.ofInt_natCast]
  exact fw_base X.m0 o

/-- A word of the frame, as a walk loads it. -/
theorem load0 {ws : List (Nat × BitVec 64)} {d : MachineData} {ret : BitVec 64} (W : Cells X.m0 ws d.dmem) {o : Nat}
    {v : BitVec 64} (h : (o, v) ∈ ws) : (envW X.m0 d ret).load 0 o 8 = v :=
  load_at (x := fw X.m0 0) rfl (by
    rw [fw_base]
    exact W (o, v) h)

/-- An argument, as a walk loads it. -/
theorem load1 {ws : List (Nat × BitVec 64)} {d : MachineData} {ret : BitVec 64} (W : Cells X.m0 ws d.dmem) {o : Nat}
    {v : BitVec 64} (h : (224 + o, v) ∈ ws) : (envW X.m0 d ret).load 1 o 8 = v :=
  load_at (x := fw X.m0 224) rfl (by
    rw [fw_add]
    exact W (224 + o, v) h)

/-- **A walk from a cut of the loops**, then a continuation for each of its leaves. -/
theorem Ok.walk (C : X.Ok N) (hk : NativeRustcX64.Placed code k) {i : Nat} {S : SState} {lv : List Leaf}
    {ws : List (Nat × BitVec 64)} (Q : X.InW ws st.data) {ret : BitVec 64} (hw : run code jtW cutsW i S = some lv)
    (hret : AllOf (fun lf => lf.stop.RetOk (envW X.m0 st.data ret) k) lv) (hpc : st.pc = Host.addrOf (k + i))
    (hm : Match (envW X.m0 st.data ret) S st.data) {P : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (envW X.m0 st.data ret) k st' → P st') lv) : X.Run P st :=
  toRun (walk_thenAcc hk hw (C.wf Q.kept) hret C.rdW C.wrW hpc hm (allOf_done cont))

/-! ## The return -/

omit [Host] in
/-- A row that the call must leave right is in the sub-block, and in a block that the last sweep does. -/
theorem out_alive [Kraken.Labels] (P : RunLayersLivePre X.S X.D X.ev X.tb X.a X.m0) {q : Nat} (h : q ∈ X.a.rowsOut)
    (L : Nat) : q < 2 ^ (X.a.N - X.a.outer) ∧ Alive X.a L q := by
  unfold RunLayersArgs.rowsOut at h
  have hp := P.live
  cases hl : X.a.live with
  | none =>
    rw [hl] at h
    exact ⟨List.mem_range.mp h, alive_none hl L q⟩
  | some s =>
    rw [hl] at h hp
    exact ⟨hp.2.2.2.2.2.1 q h, (alive_some (x := s.1) (rs := s.2) hl).mpr ⟨q, h, rfl⟩⟩

/-- **From 286 to the caller.** -/
theorem exit_run (C : X.Ok N) (hk : NativeRustcX64.Placed code k) (O : X.AtEnd k st) :
    X.Run (fun s => s.pc = retOf X.m0 ∧ rspOf s.data = rspOf X.m0 + 8#64 ∧
      RunLayersLivePost X.S X.D X.a X.m0 s.data) st := by
  obtain ⟨S, hw, hmem, hr⟩ := wX_run
  have Q := O.ins
  have W := Q.words
  refine C.walk hk Q (ret := 0) hw ⟨trivial, trivial⟩ O.pc (matB O.rsp) ⟨fun s hs => ?_, trivial⟩
  have hm : Match (envW X.m0 st.data 0) S s.data := hs.1
  have hd : s.data.dmem = st.data.dmem := hm.dmem_eq_ro (C.wf Q.kept) hmem
  have hpc : s.pc = Int64.ofBitVec ((envW X.m0 st.data 0).load 1 0 8) := hs.2.2
  -- the caller's registers
  have pop : ∀ (n : Nat) {g : Reg64} {o : Nat} {v : BitVec 64}, exitRs[n]? = some (g, .load 0 o 8) →
      (o, v) ∈ X.baseW → reg s.data g = v := fun n _ _ _ hi hv => (leaf_reg hm hr n hi).trans (load0 W hv)
  have hret : (envW X.m0 st.data 0).load 1 0 8 = BitVec.ofNat 64 (wordOf X.m0.dmem (rspOf X.m0) 8) :=
    load1 W (by simp [baseW])
  have hmap : Mapped X.m0.dmem (rspOf X.m0) 8 := fun i hi => by
    have h := C.frame_map (d := X.m0.dmem) (fun _ h => h) (o := 224 + i) (by omega)
    rwa [← fw_add, fw_top] at h
  refine ⟨?_, ?_, ?_, ?_, ⟨fun q hq => ?_, ?_⟩, ?_⟩
  · rw [hpc, hret, retOf_eq_word, word_of_wordAt ⟨hmap, rfl⟩]
  · have e : rspOf s.data = fw X.m0 232 := (leaf_reg hm hr 0 rfl).trans (ptr_ev st.data 0 232)
    exact e.trans ((fw_add X.m0 224 8).symm.trans (congrArg (· + 8#64) (fw_top X.m0)))
  · -- the rows
    intro r hr' l hl
    obtain ⟨hr', ha⟩ := out_alive C.pre hr' X.a.N
    have hlt := word_lt hr' hl
    have h := (O.rows r hr' l hl ha).2 (Nat.not_lt_zero _)
    rw [stage_last C.pre.layers.2.2.1 C.pre.layers.1] at h
    rw [hd]
    refine bytes_of_kAt (fun i hi => ?_) h
    show (st.data.dmem.get? (X.a.bufPtr + BitVec.ofNat 64 (8 * (r * X.a.numNtts + l)) + BitVec.ofNat 64 i)).isSome
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Q.kept _ (ks_mapped C.pre.buf _ (by rw [C.pre.len]; omega))
  · rw [hd]
    exact Q.same
  · revert hq
    cases q <;> intro hq <;> first
      | exact absurd hq (by decide)
      | exact pop 1 rfl (by simp [baseW])
      | exact pop 2 rfl (by simp [baseW])
      | exact pop 3 rfl (by simp [baseW])
      | exact pop 4 rfl (by simp [baseW])
      | exact pop 5 rfl (by simp [baseW])
      | exact pop 6 rfl (by simp [baseW])
  · rw [hd]
    exact Q.kept
  · exact hm.df.trans Q.df

/-! ## The entry -/

/-- An argument of the call. -/
theorem Ok.arg (C : X.Ok N) {i v : Nat} (hi : 1 ≤ i ∧ i ≤ 6) (h : stackArg X.m0 i = v) :
    WordAt X.m0.dmem (fw X.m0 (224 + 8 * i)) 8 (BitVec.ofNat 64 v).toNat := by
  have e : fw X.m0 (224 + 8 * i) = off (rspOf X.m0) (8 * i) := by
    rw [← fw_add, fw_top]
  have hw : WordAt X.m0.dmem (fw X.m0 (224 + 8 * i)) 8 v := by
    refine ⟨fun j hj => ?_, by rw [e]; exact h⟩
    rw [fw_add]
    exact C.frame_map (d := X.m0.dmem) (fun _ h => h) (by omega)
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ProverX64V3Clmul.Trace.lt_of_wordAt hw)]

/-- **The state at the entry.** -/
theorem Ok.start (C : X.Ok N) : X.InW X.argW X.m0 := by
  obtain ⟨a1, a2, a3, a4⟩ := C.pre.args
  refine ⟨C.pre.df, fun _ h => h, fun _ _ => rfl, fun w hw => ?_⟩
  simp only [argW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C.arg (i := 1) (by decide) a1
  · exact C.arg (i := 2) (by decide) a2
  · exact C.arg (i := 3) (by decide) a3
  · exact C.arg (i := 4) (by decide) a4
  · exact C.arg (i := 5) (by decide) rfl
  · exact C.arg (i := 6) (by decide) rfl
  · have hw : WordAt X.m0.dmem (fw X.m0 224) 8 (wordOf X.m0.dmem (rspOf X.m0) 8) := by
      refine ⟨fun j hj => ?_, by rw [fw_top]⟩
      rw [fw_add]
      exact C.frame_map (d := X.m0.dmem) (fun _ h => h) (by omega)
    show WordAt X.m0.dmem (fw X.m0 224) 8 (BitVec.ofNat 64 (wordOf X.m0.dmem (rspOf X.m0) 8)).toNat
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ProverX64V3Clmul.Trace.lt_of_wordAt hw)]

/-- The registers of the source. -/
theorem Ok.srcRegs (C : X.Ok N) : reg X.m0 .rcx = (X.src.map (·.1)).getD 0 ∧ (reg X.m0 .rcx = 0 → X.src = none) ∧
    ∀ s, X.src = some s → reg X.m0 .r8 = BitVec.ofNat 64 s.2 ∧ reg X.m0 .rdx = reg X.m0 .r8 := by
  have hp := C.pre.src
  have hd := C.pre.rdx
  unfold src
  cases ha : X.a.src with
  | none =>
    rw [ha] at hp
    exact ⟨hp, fun _ => rfl, fun s hs => absurd hs.symm (Option.some_ne_none s)⟩
  | some x =>
    obtain ⟨p, xs⟩ := x
    rw [ha] at hp
    obtain ⟨h1, h2, h3, h4, -⟩ := hp
    refine ⟨h1, fun h => absurd (h1.symm.trans h) h2, fun s hs => ?_⟩
    have hs' : some (p, xs.length) = some s := hs
    cases hs'
    refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq (by rw [hd, h3, h4])⟩
    rw [BitVec.toNat_ofNat, ← h3]
    exact (Nat.mod_eq_of_lt (reg X.m0 .r8).isLt).symm

/-- The words after the prologue, from those that it writes. -/
theorem Ok.startWords (C : X.Ok N) {d : DataMem} (W : Cells X.m0 (X.saveW ++ X.argW) d) : Cells X.m0 X.startW d := by
  obtain ⟨h1, -, h2⟩ := C.srcRegs
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · have h := W (128, reg X.m0 .rcx) (by simp [saveW])
    rw [h1] at h
    exact h
  · rcases List.mem_append.mp hw with hw | hw
    · refine W w ?_
      simp only [baseW, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [saveW, argW]
    · cases hs : X.src with
      | none =>
        rw [hs] at hw
        exact absurd hw List.not_mem_nil
      | some s =>
        rw [hs] at hw
        obtain rfl := List.mem_singleton.mp hw
        have h := W (136, reg X.m0 .r8) (by simp [saveW])
        rw [(h2 s hs).1] at h
        exact h

/-- **The rows at the entry**: the input is the stage before the first layer. -/
theorem Ok.rows0 (C : X.Ok N) : RowsAt X.D X.a (X.ip X.src) X.a.first 0 X.m0.dmem := fun p hp l hl _ => by
  refine ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => ?_⟩
  unfold stageA
  rw [stage_first]
  have hs := C.pre.src
  unfold input ip src
  cases ha : X.a.src with
  | none => exact lanes_at C.pre.buf C.pre.len hp hl
  | some x =>
    obtain ⟨q, xs⟩ := x
    rw [ha] at hs
    obtain ⟨-, -, -, h1, h2, -⟩ := hs
    exact lanes_at h2 (h1.trans C.pre.len) hp hl

/-- The environment of the prologue is well formed. -/
theorem Ok.wfG (C : X.Ok N) {ret : BitVec 64} : (envG X.m0 X.m0 ret).WFRo := by
  have hr := C.room'
  have w := C.wf (d := X.m0) (ret := ret) (fun _ h => h)
  have g0 : (envW X.m0 X.m0 ret).regions[0]? = some (fw X.m0 0, 224) := rfl
  have g1 : (envW X.m0 X.m0 ret).regions[1]? = some (fw X.m0 224, 56) := rfl
  refine Env.wf_of_ro ⟨⟨w.mapped 0 _ _ g0, w.noWrap 0 _ _ g0⟩, ⟨w.mapped 1 _ _ g1, w.noWrap 1 _ _ g1⟩,
    ⟨C.pre.got.1.1, C.pre.got.2⟩, trivial⟩ fun r r' x x' n n' hro hne e1 e2 => ?_
  have h4 : r < 3 := (List.getElem?_eq_some_iff.mp e1).1
  have h5 : r' < 3 := (List.getElem?_eq_some_iff.mp e2).1
  rcases (show r = 1 ∨ r = 2 ∨ (r = 0 ∧ r' = 1) ∨ (r = 0 ∧ r' = 2) by omega) with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd (by simp [envG]) hro
  · exact absurd (by simp [envG]) hro
  · cases e1
    cases e2
    exact w.disjointOf 0 1 _ _ _ _ (by simp [envW]) (by decide) g0 g1
  · cases e1
    cases e2
    refine apart_of (by decide) (by decide) fun q hq hq' => (C.pre.gotOff q hq').1 (BarFix.toRet ?_)
    have hlt : (q - fw X.m0 0).toNat < 224 := hq
    rw [← BarFix.at_off (fw X.m0 0) q, fw_base]
    exact fw_scratch hr hlt

/-- **From the entry to 27**: with a source and no layer, the code copies the source by `memcpy`. -/
theorem enter (C : X.Ok N) (hk : NativeRustcX64.Placed code k) :
    X.Run (fun s => ∃ o, X.AtBegin k o s) ⟨X.m0, Kraken.label! runLayersLabel⟩ := by
  obtain ⟨S0, S1, S2, hw, ⟨ok0, hr0⟩, ok2, hr2⟩ := wE_run
  have P := C.pre
  have hr := C.room'
  have hroom := C.room
  have hfr := C.frame
  have Q0 := C.start
  obtain ⟨c1, c2, c3⟩ := C.srcRegs
  have hF : X.a.first < 2 ^ 64 := by
    obtain ⟨-, h2, h3, h4, -⟩ := P.layers
    omega
  have hN : X.a.N < 2 ^ 64 := by
    obtain ⟨-, -, h3, h4, -⟩ := P.layers
    omega
  have h9 : reg X.m0 .r9 = BitVec.ofNat 64 X.a.N :=
    BitVec.eq_of_toNat_eq (by rw [P.r9, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN])
  have hdx : reg X.m0 .rdx = BitVec.ofNat 64 X.a.buf.length :=
    BitVec.eq_of_toNat_eq (by rw [P.rdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := C.bufLt; omega)])
  have hpc : (Kraken.label! runLayersLabel : Int64) = Host.addrOf (k + 0) := hk.label (j := 0) rfl
  let ret := (Host.addrOf (k + 27)).toBitVec
  have hf1 : (envG X.m0 X.m0 ret).load 1 16 8 = BitVec.ofNat 64 X.a.first :=
    load_at (x := fw X.m0 224) rfl (by
      rw [fw_add]
      exact Q0.words (240, BitVec.ofNat 64 X.a.first) (by simp [argW]))
  have hsk : cSkip.eval (envG X.m0 X.m0 ret) = true ↔ reg X.m0 .rcx = 0 ∨ X.a.first < X.a.N := skip_ev h9 hf1 hN hF
  have hm0 : Match (envG X.m0 X.m0 ret) sE X.m0 :=
    match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨(fw_top X.m0).symm.trans (fw_base X.m0 224).symm, trivial⟩
      ⟨rfl, trivial⟩ trivial (up_ok X.m0 rfl rfl)
  have hv : List.Forall₂ (fun v w => v.1 = w.1 ∧ v.2.eval (envG X.m0 X.m0 ret) = w.2) saveWs X.saveW :=
    .cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩
      (.cons ⟨rfl, P.rsi⟩ (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ .nil)))))))))
  -- a leaf: the prologue's words, and the input
  have leaf : ∀ {S : SState} {s : MachineState}, Match (envG X.m0 X.m0 ret) S s.data → frameOk saveWs S = true →
      X.InW X.startW s.data ∧ SameOutside X.m0.dmem s.data.dmem (scratch X.m0 X.S) := fun hm ok => by
    obtain ⟨I, hs⟩ := Q0.leaf C C.wfG rfl rfl rfl hm ok rfl hv (fun _ h => h) rfl
    exact ⟨⟨I.df, I.kept, I.same, C.startWords I.words⟩, hs⟩
  refine Eventually.bindR (P := fun s => X.AtBegin k X.src s ∨
      (¬ (reg X.m0 .rcx = 0 ∨ X.a.first < X.a.N) ∧ Match (envG X.m0 X.m0 ret) S2 s.data ∧
        s.pc = Kraken.label! "memcpy" ∧ retOf s.data = Host.addrOf (k + 27)))
    (toRun (walk_thenAcc (env := envG X.m0 X.m0 ret) (st := ⟨X.m0, Kraken.label! runLayersLabel⟩) hk hw C.wfG
      ⟨trivial, trivial, rfl, trivial⟩ (fun r x n hb i hi => ?_)
      (fun r x n hb hro i hi => ?_) hpc hm0 (allOf_done ⟨fun s hs => .inl ?_, fun s hs => ?_, fun s hs => .inr ?_,
        trivial⟩))) fun s1 h => ?_
  · rcases r with _ | _ | _ | r
    · cases hb
      exact C.rdW (d := X.m0) (ret := ret) 0 _ _ rfl i hi
    · cases hb
      exact C.rdW (d := X.m0) (ret := ret) 1 _ _ rfl i hi
    · cases hb
      exact C.rd _ (.inr (.inr (.inl (inRange_ofLt hi))))
    · simp [envG, Env.ofMachine] at hb
  · rcases r with _ | _ | _ | r
    · cases hb
      exact C.wrW (d := X.m0) (ret := ret) 0 _ _ rfl (by simp [envW]) i hi
    · exact absurd (by simp [envG]) hro
    · exact absurd (by simp [envG]) hro
    · simp [envG, Env.ofMachine] at hb
  · -- no copy
    have hm : Match (envG X.m0 X.m0 ret) S0 s.data := hs.1
    obtain ⟨I, hs'⟩ := leaf hm ok0
    refine ⟨hs.2.2, leaf_sp rfl hm (o := 8) (of_decide_eq_true (List.all_eq_true.mp hr0 _ List.mem_cons_self)), I,
      (leaf_reg hm hr0 1 rfl).trans h9, (leaf_reg hm hr0 3 rfl).trans hf1, (leaf_reg hm hr0 2 rfl).trans hdx,
      C.rows (.inr rfl) C.rows0 hs', .inl ⟨rfl, (hsk.mp hs.2.1.1).imp_left c2⟩⟩
  · -- the lengths are equal
    exfalso
    have hn := ne_of_false hsk hs.2.1.2.1
    have hne : ¬ reg X.m0 .rdx = reg X.m0 .r8 := (neg_ev (c := .cmp .eq .W64 (.reg .rdx) (.reg .r8))
      (P := reg X.m0 .rdx = reg X.m0 .r8) (by
        show (low .W64 (reg X.m0 .rdx) == low .W64 (reg X.m0 .r8)) = true ↔ _
        rw [low_W64, low_W64, beq_iff_eq])).mp hs.2.1.1
    cases h : X.src with
    | none => exact hn (.inl (by rw [c1, h]; rfl))
    | some x => exact hne (c3 x h).2
  · -- the call of `memcpy`
    refine ⟨ne_of_false hsk hs.2.1.2.1, hs.1, ?_, hs.2.2.2⟩
    have hgot : (envG X.m0 X.m0 ret).load 2 0 8 = (Kraken.label! "memcpy").toBitVec :=
      load_at (x := gotAddr "memcpy") rfl (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact P.got.1)
    have e : s.pc = Int64.ofBitVec ((envG X.m0 X.m0 ret).load 2 0 8) := hs.2.2.1
    rw [e, hgot]
    exact Int64.ofBitVec_toBitVec _
  rcases h with h | ⟨hn, hm, hpc1, hret⟩
  · exact .done _ ⟨_, h⟩
  -- the copy
  obtain ⟨I, hs1⟩ := leaf hm ok2
  have hnf : X.a.N ≤ X.a.first := Nat.le_of_not_lt fun h => hn (.inr h)
  obtain ⟨x, hx⟩ : ∃ x, X.src = some x := by
    cases h : X.src with
    | none => exact absurd (.inl (by rw [c1, h]; rfl)) hn
    | some x => exact ⟨x, rfl⟩
  obtain ⟨p, n⟩ := x
  obtain ⟨xs, -, -, -, hlen, hks, hpo, hpa⟩ := C.srcOk (o := X.src) (.inr rfl) hx
  subst hlen
  have hcx : reg X.m0 .rcx = p := by
    rw [c1, hx]
    rfl
  have hS : X.rt.budget + 224 ≤ X.S := by omega
  have hsp : rspOf s1.data = fw X.m0 0 := leaf_sp rfl hm (o := 0)
    (of_decide_eq_true (List.all_eq_true.mp hr2 _ List.mem_cons_self))
  have r1 : reg s1.data .rdi = X.a.bufPtr := (leaf_reg hm hr2 1 rfl).trans P.rsi
  have r2 : reg s1.data .rsi = p := (leaf_reg hm hr2 2 rfl).trans hcx
  have r3 : reg s1.data .rdx = BitVec.ofNat 64 (X.a.buf.length * 8) := by
    refine (leaf_reg hm hr2 3 rfl).trans ?_
    show BinOp.apply .mul .W64 (reg X.m0 .rdx) (BitVec.ofNat 64 8) = _
    rw [hdx]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_mul]
  have r3' : (reg s1.data .rdx).toNat = 8 * X.a.buf.length := by
    have := C.bufLt
    rw [r3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  have hpos := C.pos
  have A := C.leafAt I hS hsp (u := 0) (n := 8 * X.a.buf.length) (by omega) (by omega)
  have eb : X.a.bufPtr + BitVec.ofNat 64 0 = X.a.bufPtr := BitVec.add_zero _
  rw [eb] at A
  have hsrc : Mapped s1.data.dmem p (8 * X.a.buf.length) := fun i hi => by
    obtain ⟨xs', hxs, hl, -, -, hk', -, -⟩ := C.srcOk (o := X.src) (.inr rfl) hx
    exact I.kept _ (ks_mapped hk' i (by rw [hl]; exact hi))
  have hpre : MemcpyPre s1.data ∧ StackOk s1.data X.rt.budget ∧ s1.data.df = false ∧
      (∀ q, InRange (reg s1.data .rsi) (reg s1.data .rdx).toNat q ∨ scratchRet s1.data X.rt.budget q → X.Rd q) ∧
      ∀ q, InRange (reg s1.data .rdi) (reg s1.data .rdx).toNat q ∨ scratch s1.data X.rt.budget q → X.Wr q := by
    refine ⟨⟨ProverX64V3Clmul.Runtime.StackOk.mono A.stack (Nat.zero_le _), ?_, ?_, ?_, ?_, ?_, ?_⟩, A.stack, I.df,
      fun q hq => ?_, fun q hq => ?_⟩
    · show Mapped s1.data.dmem (reg s1.data .rdi) (reg s1.data .rdx).toNat
      rw [r1, r3']
      exact A.map
    · show Mapped s1.data.dmem (reg s1.data .rsi) (reg s1.data .rdx).toNat
      rw [r2, r3']
      exact hsrc
    · show NoWrap (reg s1.data .rdi) (reg s1.data .rdx).toNat
      rw [r1, r3']
      exact C.bufNw
    · show NoWrap (reg s1.data .rsi) (reg s1.data .rdx).toNat
      rw [r2, r3']
      exact hpo.1
    · show Apart (reg s1.data .rdi) (reg s1.data .rdx).toNat (reg s1.data .rsi) (reg s1.data .rdx).toNat
      rw [r1, r2, r3']
      exact Or.symm hpa
    · show Apart (reg s1.data .rdi) (reg s1.data .rdx).toNat (rspOf s1.data) 8
      rw [r1, r3', hsp]
      have h1 := C.bufOff
      have h2 := fw_toNat hr (o := 0) (by decide)
      have h3 := hr.low
      unfold Apart
      omega
    · rw [r2, r3'] at hq
      rcases hq with hq | hq
      · obtain ⟨xs', hxs, hl, -⟩ := C.srcOk (o := X.src) (.inr rfl) hx
        refine C.rd q (.inr (.inl ⟨(p, xs'), hxs, ?_⟩))
        show InRange p (8 * xs'.length) q
        rw [hl]
        exact hq
      · exact C.rd q (.inr (.inr (.inr (.inr (.inl (BarFix.toRet (callee_ret hr hS hsp hq)))))))
    · rw [r1, r3'] at hq
      exact C.wr q (hq.imp_right fun hq => callee_ret hr hS hsp (BarFix.toRet hq))
  have hcall := ProverAsm.Runtime.X64.memcpyR_claim (rt := X.rt) (Rd := X.Rd) (Wr := X.Wr) (Nat.le_refl _) s1.data hpre
  have es : (⟨s1.data, Kraken.label! "memcpy"⟩ : MachineState) = s1 := by
    show _ = (⟨s1.data, s1.pc⟩ : MachineState)
    rw [hpc1]
  rw [es] at hcall
  refine Eventually.monoR hcall fun s2 h => ?_
  obtain ⟨hpc2, hsp2, hU, hdf2⟩ := h
  have hoff : ∀ i < 8 * X.a.buf.length, ¬ scratch s1.data X.rt.budget (X.a.bufPtr + BitVec.ofNat 64 i) :=
    fun i hi h => C.buf_stk (inRange_ofLt hi) (callee_ret hr hS hsp (BarFix.toRet h))
  obtain ⟨hcp, hso, hk2, hsv⟩ := ProverAsm.Witness.X64.Tramp.Copied.of_memcpy hU (by rw [r2, r3']; exact hsrc)
    (by rw [r1, r3']; exact hoff)
  rw [r1, r2, r3'] at hcp
  rw [r1, r3'] at hso
  have R1 := C.rows (.inr rfl) C.rows0 hs1
  have hip : X.ip X.src = p := by
    rw [hx]
    rfl
  rw [hip] at R1
  refine ⟨none, hpc2.trans hret, ?_, ⟨hdf2, fun q hq => hk2 q (I.kept q hq), fun q hq => (hso q fun h => hq ?_).trans
    (I.same q hq), I.words.callee hr hS hsp C.bufNw C.bufOff hso ?_⟩,
    (hsv .r14 rfl).trans ((leaf_reg hm hr2 4 rfl).trans h9), (hsv .rbp rfl).trans ((leaf_reg hm hr2 6 rfl).trans hf1),
    (hsv .rbx rfl).trans ((leaf_reg hm hr2 5 rfl).trans hdx), fun q hq l hl ha => ?_, .inr ⟨rfl, hnf⟩⟩
  · rw [hsp2, hsp]
    exact fw_add X.m0 0 8
  · exact h.imp_right fun h => callee_ret hr hS hsp (BarFix.toRet h)
  · unfold startW
    rw [hx]
    rfl
  · -- a word of the buffer is a word of the source
    refine ⟨fun h => absurd h (Nat.not_lt_zero _), fun h => Eq.trans ?_ ((R1 q hq l hl ha).2 h)⟩
    have hlt := word_lt hq hl
    rw [← P.len] at hlt
    refine congrArg (fun n => K.ofLane (UInt64.ofNat n)) ?_
    unfold wordOf
    refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    have hi' := List.mem_range.mp hi
    show ((s2.data.dmem.get? (X.a.bufPtr + BitVec.ofNat 64 (8 * (q * X.a.numNtts + l)) + BitVec.ofNat 64 i)).getD
      0).toNat * 256 ^ i = _
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, hcp _ (by omega)]

/-! ## From 27 to the sweeps -/

/-- **From 27 to the first sweep**, or to the return if there is no layer. -/
theorem begin_run (C : X.Ok N) (hk : NativeRustcX64.Placed code k) {o : Option (BitVec 64 × Nat)}
    (O : X.AtBegin k o st) : X.Run (fun s => X.AtEnd k s ∨ ∃ o, X.AtSweep k X.a.first o s) st := by
  obtain ⟨S0, S1, hw, ⟨ok0, hr0⟩, ok1, hr1⟩ := wB_run
  obtain ⟨l1, l2, l3, l4, -⟩ := C.pre.layers
  have Q := O.ins
  have hc : cNone.eval (envW X.m0 st.data 0) = true ↔ X.a.N ≤ X.a.first :=
    lt_ev (a := .reg .rbp) (b := .reg .r14) O.rbp O.r14 (by omega) (by omega)
  refine C.walk hk Q (ret := 0) hw ⟨trivial, trivial, trivial⟩ O.pc (matB O.rsp) ⟨fun s hs => .inl ?_,
    fun s hs => .inr ?_, trivial⟩
  · have hm : Match (envW X.m0 st.data 0) S0 s.data := hs.1
    have hle := hc.mp hs.2.1.1
    have eN : X.a.first = X.a.N := Nat.le_antisymm l2 hle
    obtain ⟨I, hs'⟩ := Q.leaf C (C.wf Q.kept) rfl rfl rfl hm ok0 rfl
      (.cons ⟨rfl, O.rbp⟩ .nil : List.Forall₂ _ _ [(16, BitVec.ofNat 64 X.a.first)]) (ws' := X.baseW)
      (fun w h => List.mem_cons_of_mem _ (List.mem_append_left _ h)) rfl
    refine ⟨hs.2.2, leaf_sp rfl hm (o := 8) (of_decide_eq_true (List.all_eq_true.mp hr0 _ List.mem_cons_self)),
      I.sub fun w h => List.mem_append_right _ h, ?_⟩
    have ho : o = none := by
      rcases O.src with ⟨h1, h2⟩ | ⟨h1, -⟩
      · rcases h2 with h2 | h2
        · exact h1.trans h2
        · exact absurd h2 (Nat.not_lt.mpr hle)
      · exact h1
    subst ho
    have R := C.rows (.inl rfl) O.rows hs'
    rw [eN] at R
    exact R
  · have hm : Match (envW X.m0 st.data 0) S1 s.data := hs.1
    have hlt : X.a.first < X.a.N := Nat.lt_of_not_le (ne_of_false hc hs.2.1.1)
    have ho : o = X.src := by
      rcases O.src with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact h1
      · exact absurd hlt (Nat.not_lt.mpr h2)
    subst ho
    obtain ⟨I, hs'⟩ := Q.leaf C (C.wf Q.kept) rfl rfl rfl hm ok1 rfl
      (.cons ⟨rfl, O.rbp⟩ (.cons ⟨rfl, O.rbx⟩ .nil) : List.Forall₂ _ _
        [(16, BitVec.ofNat 64 X.a.first), (160, BitVec.ofNat 64 X.a.buf.length)]) (ws' := X.startW) (fun _ h => h) (by
          unfold startW
          cases X.src <;> rfl)
    exact ⟨X.src, hs.2.2, leaf_sp rfl hm (o := 8)
      (of_decide_eq_true (List.all_eq_true.mp hr1 _ List.mem_cons_self)), I,
      (leaf_reg hm hr1 1 rfl).trans (ptr_ev st.data 0 56), (leaf_reg hm hr1 2 rfl).trans O.r14,
      (leaf_reg hm hr1 3 rfl).trans O.rbp, (leaf_reg hm hr1 4 rfl).trans O.rbx, C.rows (.inr rfl) O.rows hs',
      .inr rfl, Nat.le_refl _, hlt⟩

/-! ## The head of a sweep -/

omit [Host] in
/-- A word that holds to the return is one between the sweeps. -/
theorem base_run {L : Nat} {o : Option (BitVec 64 × Nat)} {w : Nat × BitVec 64} (h : w ∈ X.baseW) : w ∈ X.runW L o :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h)))

/-- **The words of a sweep and its captures**, as the head writes them. -/
theorem sweep_vals {L r : Nat} {o : Option (BitVec 64 × Nat)} {d : MachineData} (C : X.Ok N)
    (W : Cells X.m0 (X.runW L o) d.dmem) (hlo : X.a.first ≤ L) (hL : L < 64)
    (hbp : reg d .rbp = BitVec.ofNat 64 L) (hbx : reg d .rbx = BitVec.ofNat 64 X.a.buf.length)
    (hleft : leftW.eval (envW X.m0 d 0) = BitVec.ofNat 64 (X.a.N - L)) (hn : X.a.N - L < 64)
    (hr : r = 1 ∨ r = 2 ∨ r = 3) (hrl : r ≤ X.a.N - L) :
    List.Forall₂ (fun v w => v.1 = w.1 ∧ v.2.eval (envW X.m0 d 0) = w.2) (headWs r ++ capS r)
      (X.sweepW L r ++ X.capW r) := by
  have p := ptr_ev (X := X) d 0
  have e8 : (envW X.m0 d 0).load 1 8 8 = BitVec.ofNat 64 X.a.numNtts := load1 W (by simp [runW, baseW])
  have e24 : (envW X.m0 d 0).load 1 24 8 = BitVec.ofNat 64 X.a.outer := load1 W (by simp [runW, baseW])
  have e32 : (envW X.m0 d 0).load 0 32 8 = X.a.bufPtr := load0 W (by simp [runW, baseW])
  have e40 : (envW X.m0 d 0).load 0 40 8 = reg X.m0 .rdi := load0 W (by simp [runW, baseW])
  have hc := cntW_ev hleft hn
  have h48 : (Sym.bin .shl .W64 (.load 1 8 8) cntW).eval (envW X.m0 d 0) = BitVec.ofNat 64 (X.wid L) := by
    show BinOp.apply .shl .W64 ((envW X.m0 d 0).load 1 8 8) (cntW.eval (envW X.m0 d 0)) = _
    rw [e8, hc]
    exact shl_ev hn
  have h24 : (Sym.bin .shr .W64 (.bin .shl .W64 (.lit 1) cntW) (.lit r)).eval (envW X.m0 d 0) =
      BitVec.ofNat 64 (2 ^ (X.a.N - L - r)) := by
    show BinOp.apply .shr .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (cntW.eval (envW X.m0 d 0)))
      (BitVec.ofNat 64 r) = _
    rw [hc]
    exact slab_eval hn hrl (by omega)
  have hcap : List.Forall₂ (fun v w => v.1 = w.1 ∧ v.2.eval (envW X.m0 d 0) = w.2) (capS r) (X.capW r) := by
    rcases hr with rfl | rfl | rfl
    · exact .cons ⟨rfl, e40⟩ (.cons ⟨rfl, p 16⟩ (.cons ⟨rfl, p 144⟩ (.cons ⟨rfl, p 48⟩ (.cons ⟨rfl, p 128⟩
        (.cons ⟨rfl, e32⟩ (.cons ⟨rfl, hbx⟩ (.cons ⟨rfl, p 24⟩ (.cons ⟨rfl, p 232⟩ .nil))))))))
    · exact .cons ⟨rfl, p 144⟩ (.cons ⟨rfl, e40⟩ (.cons ⟨rfl, p 16⟩ (.cons ⟨rfl, p 48⟩ (.cons ⟨rfl, e32⟩
        (.cons ⟨rfl, hbx⟩ (.cons ⟨rfl, p 128⟩ (.cons ⟨rfl, p 24⟩ (.cons ⟨rfl, p 232⟩ .nil))))))))
    · exact .cons ⟨rfl, e40⟩ (.cons ⟨rfl, p 16⟩ (.cons ⟨rfl, p 144⟩ (.cons ⟨rfl, p 48⟩ (.cons ⟨rfl, e32⟩
        (.cons ⟨rfl, hbx⟩ (.cons ⟨rfl, p 128⟩ (.cons ⟨rfl, p 24⟩ (.cons ⟨rfl, p 232⟩ .nil))))))))
  exact .cons ⟨rfl, blocksW_ev hbp e24 (Nat.le_trans C.pre.layers.1 hlo) hL⟩ (.cons ⟨rfl, h48⟩ (.cons ⟨rfl, p 256⟩
    (.cons ⟨rfl, p 168⟩ (.cons ⟨rfl, h24⟩ hcap))))

/-- **From the head of a sweep to its first block**, with no list of live rows. -/
theorem sweep_head (C : X.Ok N) (hnl : X.a.live = none) (hk : NativeRustcX64.Placed code k)
    {L : Nat} {o : Option (BitVec 64 × Nat)}
    (O : X.AtSweep k L o st) :
    X.Run (fun s => X.AtBlk k (headR (rad X.a L)) (rad X.a L) L 0 0 .rsi o s) st := by
  obtain ⟨S2, S1, S3, hw, ⟨ok2, hr2⟩, ⟨ok1, hr1⟩, ok3, hr3⟩ := wH_run
  obtain ⟨l1, l2, l3, l4, -⟩ := C.pre.layers
  have Q := O.ins
  have hlo := O.lo
  have hhi := O.hi
  have hleft : leftW.eval (envW X.m0 st.data 0) = BitVec.ofNat 64 (X.a.N - L) :=
    leftW_ev O.r14 O.rbp (Nat.le_of_lt hhi)
  have hrad : radW.eval (envW X.m0 st.data 0) = BitVec.ofNat 64 (rad X.a L) := radW_ev hleft (by omega)
  have t1 : 0 < rad X.a L := radixLayers_pos _ (by omega)
  have t2 : rad X.a L ≤ X.a.N - L := radixLayers_le _
  have t3 : rad X.a L ≤ 3 := radixLayers_le_three _
  have hc2 : cTwoW.eval (envW X.m0 st.data 0) = true ↔ rad X.a L = 2 :=
    eq_ev hrad (b := .lit 2) (n := 2) rfl (by omega) (by decide)
  have hc3 : cNot3W.eval (envW X.m0 st.data 0) = true ↔ ¬ rad X.a L = 3 :=
    neg_ev (eq_ev hrad (b := .lit 3) (n := 3) rfl (by omega) (by decide))
  -- a leaf, for the number of the sweep's layers
  have fin : ∀ (r : Nat) (S : SState) (s : MachineState), rad X.a L = r → (r = 1 ∨ r = 2 ∨ r = 3) →
      Match (envW X.m0 st.data 0) S s.data → frameOk (headWs r ++ capS r) S = true → regsOk headRs S = true →
      s.pc = Host.addrOf (k + headR r) → X.AtBlk k (headR r) r L 0 0 .rsi o s := fun r S s er hr hm ok hrs hpc => by
    have hf : inFrame ((headWs r ++ capS r).map Prod.fst) = true := by rcases hr with rfl | rfl | rfl <;> rfl
    have ho : ((X.runW L o).map Prod.fst).all (offSlots ((headWs r ++ capS r).map Prod.fst)) = true := by
      rcases hr with rfl | rfl | rfl <;> cases o <;> rfl
    obtain ⟨I, hs'⟩ := Q.leaf C (C.wf Q.kept) rfl rfl rfl hm ok hf
      (sweep_vals C Q.words hlo (by omega) O.rbp O.rbx hleft (by omega) hr (by omega)) (fun _ h => h) ho
    exact ⟨hpc, leaf_sp rfl hm (o := 8) (of_decide_eq_true (List.all_eq_true.mp hrs _ List.mem_cons_self)), I,
      (leaf_reg hm hrs 1 rfl).trans (blocksW_ev O.rbp (load1 Q.words (by simp [runW, baseW])) (by omega) (by omega)),
      (leaf_reg hm hrs 2 rfl).trans (ptr_ev st.data 0 56), (leaf_reg hm hrs 3 rfl).trans O.r14, leaf_reg hm hrs 4 rfl,
      C.rows O.src O.rows hs', O.src, ⟨hlo, hhi, er, Nat.two_pow_pos _, alive_none hnl L _⟩⟩
  refine C.walk hk Q (ret := 0) hw ⟨trivial, trivial, trivial, trivial⟩ O.pc
    (matW Q O.rsp O.r13 (base_run (C.noLive hnl))) ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, trivial⟩
  · have er := hc2.mp hs.2.1.1
    rw [er]
    exact fin 2 S2 s er (.inr (.inl rfl)) hs.1 ok2 hr2 hs.2.2
  · have h3 := hc3.mp hs.2.1.1
    have h2 := ne_of_false hc2 hs.2.1.2.1
    have er : rad X.a L = 1 := by omega
    rw [er]
    exact fin 1 S1 s er (.inl rfl) hs.1 ok1 hr1 hs.2.2
  · have er : rad X.a L = 3 := Decidable.byContradiction (ne_of_false hc3 hs.2.1.1)
    rw [er]
    exact fin 3 S3 s er (.inr (.inr rfl)) hs.1 ok3 hr3 hs.2.2

/-! ## A block -/

omit [Host] in
/-- The walk to a leaf's call, for each number of layers. -/
theorem call_walk {r : Nat} (hr : r = 1 ∨ r = 2 ∨ r = 3) : ∃ S, run code jtW cutsW (headR r) sW =
    some [⟨[], S, .call (leafW r) (retR r)⟩] ∧ frameOk [] S = true ∧ regsOk callRs S = true := by
  rcases hr with rfl | rfl | rfl
  · exact wK1_run
  · exact wK2_run
  · exact wK3_run

omit [Host] in
/-- The walk from a leaf's return, for each number of layers. -/
theorem back_walk {r : Nat} (hr : r = 1 ∨ r = 2 ∨ r = 3) : ∃ S0 S1 S2, run code jtW cutsW (retR r) sW =
    some [⟨[(cMoreW, true)], S0, .at (headR r)⟩, ⟨[(cEndW r, true), (cMoreW, false)], S1, .at 286⟩,
      ⟨[(cEndW r, false), (cMoreW, false)], S2, .at 44⟩] ∧ backOk r S0 S1 S2 = true := by
  rcases hr with rfl | rfl | rfl
  · exact wN1_run
  · exact wN2_run
  · exact wN3_run

omit [Host] in
/-- A word between the sweeps is one of the loop over a sweep's blocks. -/
theorem runW_blockW {L r : Nat} {o : Option (BitVec 64 × Nat)} {w : Nat × BitVec 64} (h : w ∈ X.runW L o) :
    w ∈ X.blockW L r o := List.mem_append_right _ h

/-- **The call for a block**, back at its return: one block more is done. -/
theorem blk_call (C : X.Ok N) (hnl : X.a.live = none) (hk : NativeRustcX64.Placed code k)
    {r L b : Nat} {o : Option (BitVec 64 × Nat)}
    (hB : X.Call r) (hr : r = 1 ∨ r = 2 ∨ r = 3) (O : X.AtBlk k (headR r) r L b b .rsi o st) :
    X.Run (fun s => AtStop s ∨ X.AtBlk k (retR r) r L (b + 1) b .rbx o s) st := by
  obtain ⟨S, hw, ok, hrs⟩ := call_walk hr
  have Q := O.ins
  let ret := (Host.addrOf (k + retR r)).toBitVec
  refine Eventually.bindR (C.walk hk Q (ret := ret) hw ⟨rfl, trivial⟩ O.pc
    (matW Q O.rsp O.r13 (runW_blockW (base_run (C.noLive hnl)))) (P := fun s =>
      Match (envW X.m0 st.data ret) S s.data ∧ s.pc = Kraken.Labels.label! (leafW r) ∧
        retOf s.data = Host.addrOf (k + retR r)) ⟨fun s hs => ⟨hs.1, hs.2.2.1, hs.2.2.2⟩, trivial⟩)
    fun s ⟨hm, hpc, hret⟩ => ?_
  obtain ⟨I, hs'⟩ := Q.leaf C (C.wf Q.kept) rfl rfl rfl hm ok rfl .nil (fun _ h => h) (blockW_off X L r o)
  rw [List.nil_append] at I
  have hsp : rspOf s.data = fw X.m0 0 :=
    leaf_sp rfl hm (o := 0) (of_decide_eq_true (List.all_eq_true.mp hrs _ List.mem_cons_self))
  refine Eventually.monoR (hB L b o s O.num O.src I (C.rows O.src O.rows hs') hpc hsp
    ((leaf_reg hm hrs 5 rfl).trans (ptr_ev st.data ret 56)) ((leaf_reg hm hrs 6 rfl).trans O.cnt)) fun s' h =>
      h.imp_right fun ⟨p1, p2, p3, p4, p5⟩ => ?_
  refine ⟨p1.trans hret, ?_, p3, (p5 .r12 rfl).trans ((leaf_reg hm hrs 2 rfl).trans O.r12),
    (p5 .r13 rfl).trans ((leaf_reg hm hrs 3 rfl).trans (ptr_ev st.data ret 56)),
    (p5 .r14 rfl).trans ((leaf_reg hm hrs 4 rfl).trans O.r14),
    (p5 .rbx rfl).trans ((leaf_reg hm hrs 1 rfl).trans (add_ev (a := .reg .rsi) (b := .lit 1) O.cnt rfl)), p4, O.src,
    O.num⟩
  rw [p2, hsp]
  exact fw_add X.m0 0 8

/-! ## The end of a sweep -/

/-- The next layer, as the code computes it. -/
theorem next_ev {ws : List (Nat × BitVec 64)} {L : Nat} (Q : X.InW ws st.data) (h : (16, BitVec.ofNat 64 L) ∈ ws)
    (r : Nat) : (nextW r).eval (envW X.m0 st.data 0) = BitVec.ofNat 64 (L + r) := nextW_ev (load0 Q.words h)

section
variable {r L : Nat} {o : Option (BitVec 64 × Nat)} {S : SState} {s : MachineState}

/-- **A leaf that ends a sweep**: the words, and the rows of the next stage. -/
theorem sweep_last (C : X.Ok N) (Q : X.InW (X.blockW L r o) st.data) (ho : o = none ∨ o = X.src) (hlo : X.a.first ≤ L)
    (hhi : L < X.a.N) (hrad : rad X.a L = r) (R : RowsAt X.D X.a (X.ip o) L (2 ^ (L - X.a.outer)) st.data.dmem)
    (hm : Match (envW X.m0 st.data 0) S s.data) (ok : frameOk [(16, nextW r), (128, .lit 0)] S = true) :
    X.InW ([(16, BitVec.ofNat 64 (L + r)), (128, 0#64)] ++ (160, BitVec.ofNat 64 X.a.buf.length) :: X.baseW) s.data ∧
      RowsAt X.D X.a X.a.bufPtr (L + r) 0 s.data.dmem := by
  obtain ⟨I, hs'⟩ := Q.leaf C (C.wf Q.kept) rfl rfl rfl hm ok rfl
    (.cons ⟨rfl, next_ev Q (runW_blockW (by simp [runW])) r⟩ (.cons ⟨rfl, rfl⟩ .nil) :
      List.Forall₂ _ _ [(16, BitVec.ofNat 64 (L + r)), (128, 0#64)])
    (ws' := (160, BitVec.ofNat 64 X.a.buf.length) :: X.baseW) (fun w h => runW_blockW (by
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact base_run h)) rfl
  refine ⟨I, ?_⟩
  have R' := (C.rows ho R hs').done (Nat.le_trans C.pre.layers.1 hlo) (Nat.le_of_lt hhi)
  rwa [hrad] at R'

/-- **The last sweep's end**, at the return. -/
theorem sweep_end (C : X.Ok N) (Q : X.InW (X.blockW L r o) st.data) (ho : o = none ∨ o = X.src) (hlo : X.a.first ≤ L)
    (hhi : L < X.a.N) (hrad : rad X.a L = r) (R : RowsAt X.D X.a (X.ip o) L (2 ^ (L - X.a.outer)) st.data.dmem)
    (hm : Match (envW X.m0 st.data 0) S s.data) (ok : frameOk [(16, nextW r), (128, .lit 0)] S = true)
    (hr : regsOk [(.rsp, .ptr 0 8)] S = true) (hend : X.a.N ≤ L + r) (hpc : s.pc = Host.addrOf (k + 286)) :
    X.AtEnd k s := by
  obtain ⟨I, R⟩ := sweep_last C Q ho hlo hhi hrad R hm ok
  have hrle : r ≤ X.a.N - L := hrad ▸ radixLayers_le (X.a.N - L)
  have e : L + r = X.a.N := by omega
  rw [e] at R
  exact ⟨hpc, leaf_sp rfl hm (o := 8) (of_decide_eq_true (List.all_eq_true.mp hr _ List.mem_cons_self)),
    I.sub fun w h => List.mem_append_right _ (List.mem_cons_of_mem _ h), R⟩

/-- **Another sweep's end**, at the head of the next one. -/
theorem sweep_more (C : X.Ok N) (Q : X.InW (X.blockW L r o) st.data) (ho : o = none ∨ o = X.src) (hlo : X.a.first ≤ L)
    (hrad : rad X.a L = r) (R : RowsAt X.D X.a (X.ip o) L (2 ^ (L - X.a.outer)) st.data.dmem)
    (h14 : reg st.data .r14 = BitVec.ofNat 64 X.a.N) (hm : Match (envW X.m0 st.data 0) S s.data)
    (ok : frameOk [(16, nextW r), (128, .lit 0)] S = true) (hr : regsOk [(.rsp, .ptr 0 8), (.r13, .ptr 0 56),
      (.r14, .reg .r14), (.rbp, nextW r), (.rbx, .load 0 160 8)] S = true) (hlt : L + r < X.a.N)
    (hpc : s.pc = Host.addrOf (k + 44)) : X.AtSweep k (L + r) none s := by
  obtain ⟨I, R⟩ := sweep_last C Q ho hlo (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt) hrad R hm ok
  refine ⟨hpc, leaf_sp rfl hm (o := 8) (of_decide_eq_true (List.all_eq_true.mp hr _ List.mem_cons_self)),
    I.sub fun w h => ?_, (leaf_reg hm hr 1 rfl).trans (ptr_ev st.data 0 56), (leaf_reg hm hr 2 rfl).trans h14,
    (leaf_reg hm hr 3 rfl).trans (next_ev Q (runW_blockW (by simp [runW])) r),
    (leaf_reg hm hr 4 rfl).trans (load0 Q.words (runW_blockW (by simp [runW]))), R, .inl rfl,
    Nat.le_trans hlo (Nat.le_add_right _ _), hlt⟩
  -- the words of `runW` with no source, in another order
  rcases List.mem_cons.mp h with rfl | h
  · exact List.mem_append_left _ List.mem_cons_self
  · rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_append_right _ List.mem_cons_self
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rcases List.mem_append.mp h with h | h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
        · exact absurd h List.not_mem_nil

end

/-- **After a block**: the next block, the next sweep, or the return. -/
theorem blk_next (C : X.Ok N) (hnl : X.a.live = none) (hk : NativeRustcX64.Placed code k)
    {r L b : Nat} {o : Option (BitVec 64 × Nat)}
    (hr : r = 1 ∨ r = 2 ∨ r = 3) (O : X.AtBlk k (retR r) r L (b + 1) b .rbx o st) :
    X.Run (fun s => X.AtBlk k (headR r) r L (b + 1) (b + 1) .rsi o s ∨ X.AtEnd k s ∨
      X.AtSweep k (L + r) none s) st := by
  obtain ⟨S0, S1, S2, hw, ok⟩ := back_walk hr
  simp only [backOk, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨ok0, hr0⟩, ok1, hr1⟩, ok2, hr2⟩ := ok
  obtain ⟨l1, l2, l3, l4, -⟩ := C.pre.layers
  have Q := O.ins
  have F := O.num
  obtain ⟨⟨-, n2⟩, -⟩ := F.nums C
  have hb := F.blk
  have hlo := F.lo
  have hhi := F.hi
  have hrle := F.rle
  have eL : (nextW r).eval (envW X.m0 st.data 0) = BitVec.ofNat 64 (L + r) :=
    next_ev Q (runW_blockW (by simp [runW])) r
  have hm' : cMoreW.eval (envW X.m0 st.data 0) = true ↔ ¬ 2 ^ (L - X.a.outer) = b + 1 :=
    neg_ev (eq_ev (a := .reg .r12) (b := .reg .rbx) O.r12 O.cnt n2 (by omega))
  have he : (cEndW r).eval (envW X.m0 st.data 0) = true ↔ X.a.N ≤ L + r :=
    lt_ev eL (b := .reg .r14) O.r14 (by omega) (by omega)
  have hdone : cMoreW.eval (envW X.m0 st.data 0) = false →
      RowsAt X.D X.a (X.ip o) L (2 ^ (L - X.a.outer)) st.data.dmem := fun hc => by
      have R := O.rows
      rwa [← show 2 ^ (L - X.a.outer) = b + 1 from Decidable.byContradiction (ne_of_false hm' hc)] at R
  refine C.walk hk Q (ret := 0) hw ⟨trivial, trivial, trivial, trivial⟩ O.pc
    (matW Q O.rsp O.r13 (runW_blockW (base_run (C.noLive hnl))))
    ⟨fun s hs => .inl ?_, fun s hs => .inr (.inl ?_), fun s hs => .inr (.inr ?_), trivial⟩
  · have hm : Match (envW X.m0 st.data 0) S0 s.data := hs.1
    have hne := hm'.mp hs.2.1.1
    obtain ⟨I, hs'⟩ := Q.leaf C (C.wf Q.kept) rfl rfl rfl hm ok0 rfl .nil (fun _ h => h) (blockW_off X L r o)
    rw [List.nil_append] at I
    exact ⟨hs.2.2, leaf_sp rfl hm (o := 8) (of_decide_eq_true (List.all_eq_true.mp hr0 _ List.mem_cons_self)), I,
      (leaf_reg hm hr0 1 rfl).trans O.r12, (leaf_reg hm hr0 2 rfl).trans (ptr_ev st.data 0 56),
      (leaf_reg hm hr0 3 rfl).trans O.r14, (leaf_reg hm hr0 4 rfl).trans O.cnt, C.rows O.src O.rows hs', O.src,
      ⟨hlo, hhi, F.rad, by omega, alive_none hnl L _⟩⟩
  · exact sweep_end C Q O.src hlo hhi F.rad (hdone hs.2.1.2.1) hs.1 ok1 hr1 (he.mp hs.2.1.1) hs.2.2
  · exact sweep_more C Q O.src hlo F.rad (hdone hs.2.1.2.1) O.r14 hs.1 ok2 hr2
      (Nat.lt_of_not_le (ne_of_false he hs.2.1.1)) hs.2.2

/-! ## The loops -/

/-- A part of the code, or a stop, then the next part. -/
theorem andThen {P Q : MachineState → Prop} (h : X.Run (fun s => AtStop s ∨ P s) st)
    (g : ∀ s, P s → X.Run (fun s' => AtStop s' ∨ Q s') s) : X.Run (fun s => AtStop s ∨ Q s) st :=
  h.bindR fun s hs => hs.elim (fun hs => .done _ (.inl hs)) (g s)

/-- **The blocks of a sweep**, from block `b`, with no list of live rows. -/
theorem blks_run (C : X.Ok N) (hnl : X.a.live = none) (hk : NativeRustcX64.Placed code k)
    {r L : Nat} {o : Option (BitVec 64 × Nat)}
    (hB : X.Call r) (hr : r = 1 ∨ r = 2 ∨ r = 3) : ∀ (n b : Nat) (st : MachineState), 2 ^ (L - X.a.outer) ≤ b + n →
      X.AtBlk k (headR r) r L b b .rsi o st →
      X.Run (fun s => AtStop s ∨ (X.AtEnd k s ∨ X.AtSweep k (L + r) none s)) st
  | 0, _, _, hn, O => absurd O.num.blk (Nat.not_lt.mpr hn)
  | n + 1, b, _, hn, O => andThen (blk_call C hnl hk hB hr O) fun _ O1 => (blk_next C hnl hk hr O1).bindR fun s h =>
    h.elim (fun h => blks_run C hnl hk hB hr n (b + 1) s (by omega) h) fun h => .done _ (.inr h)

/-- **A sweep's run**: from its head to the head of the next one, or to the return. -/
@[expose] def SweepRun (X : WCx) (k : Nat) : Prop :=
  ∀ (L : Nat) (o : Option (BitVec 64 × Nat)) (st : MachineState), X.AtSweep k L o st →
    X.Run (fun s => AtStop s ∨ (X.AtEnd k s ∨ X.AtSweep k (L + rad X.a L) none s)) st

omit [Host] in
/-- The layers of a sweep. -/
theorem rad_cases {L : Nat} (h : L < X.a.N) : rad X.a L = 1 ∨ rad X.a L = 2 ∨ rad X.a L = 3 := by
  have t1 : 0 < rad X.a L := radixLayers_pos _ (by omega)
  have t3 : rad X.a L ≤ 3 := radixLayers_le_three _
  omega

/-- **A sweep's run with no list of live rows.** -/
theorem sweep_all (C : X.Ok N) (hnl : X.a.live = none) (hk : NativeRustcX64.Placed code k)
    (hB : ∀ r, r = 1 ∨ r = 2 ∨ r = 3 → X.Call r) : X.SweepRun k := fun L _ _ O =>
  (sweep_head C hnl hk O).bindR fun s1 O1 =>
    blks_run C hnl hk (hB _ (rad_cases O.hi)) (rad_cases O.hi) (2 ^ (L - X.a.outer)) 0 s1 (by omega) O1

/-- **The sweeps**, from layer `L`. -/
theorem sweeps_run (hS : X.SweepRun k) : ∀ (n L : Nat) (o : Option (BitVec 64 × Nat)) (st : MachineState),
    X.a.N ≤ L + n → X.AtSweep k L o st → X.Run (fun s => AtStop s ∨ X.AtEnd k s) st
  | 0, _, _, _, hn, O => absurd O.hi (Nat.not_lt.mpr hn)
  | n + 1, L, o, st, hn, O => by
    have hhi := O.hi
    have t1 : 0 < rad X.a L := radixLayers_pos _ (by omega)
    refine andThen (hS L o st O) fun s h => ?_
    rcases h with h | h
    · exact .done _ (.inr h)
    · exact sweeps_run hS n (L + rad X.a L) none s (by omega) h

end

/-- **The contracts of the three leaves**, as the calls of the sweeps. -/
theorem calls_of [Host] {X : WCx} {NL N0 : Nat} (h3 : OctIn NL) (h2 : QuadIn NL) (h1 : LoneIn NL) (hN : NL + 224 ≤ N0)
    (C : X.Ok N0) : ∀ r, r = 1 ∨ r = 2 ∨ r = 3 → X.Call r := fun r hr => by
  rcases hr with rfl | rfl | rfl
  · exact lone_done h1 C hN
  · exact quad_done h2 C hN
  · exact oct_done h3 C hN

/-- **The whole call**, from the run of a sweep. -/
theorem call_run [Host] {X : WCx} {k N : Nat} (C : X.Ok N) (hk : NativeRustcX64.Placed code k) (hS : X.SweepRun k) :
    X.Run (fun st => AtStop st ∨ st.pc = retOf X.m0 ∧ rspOf st.data = rspOf X.m0 + 8#64 ∧
      RunLayersLivePost X.S X.D X.a X.m0 st.data) ⟨X.m0, Kraken.label! runLayersLabel⟩ := by
  have hfin : ∀ s, X.AtEnd k s → X.Run (fun st => AtStop st ∨ st.pc = retOf X.m0 ∧
      rspOf st.data = rspOf X.m0 + 8#64 ∧ RunLayersLivePost X.S X.D X.a X.m0 st.data) s := fun s O =>
    Eventually.monoR (exit_run C hk O) fun _ h => .inr h
  refine Eventually.bindR (enter C hk) fun s ⟨o, O⟩ => ?_
  refine Eventually.bindR (begin_run C hk O) fun s1 h => ?_
  rcases h with h | ⟨o', h⟩
  · exact hfin s1 h
  · exact andThen (sweeps_run hS X.a.N X.a.first o' s1 (Nat.le_add_left _ _) h) hfin

end WCx

/-- **`run_layers` with a table of its own dimension**, from the placed code and the contracts of its three leaves, with
224 bytes of stack more than a leaf needs. -/
theorem run_layers_wide [Host] {k NL N0 : Nat} (hk : NativeRustcX64.Placed code k) (h3 : OctIn NL) (h2 : QuadIn NL)
    (h1 : LoneIn NL) (hN : NL + 224 ≤ N0) : RunLayersWide N0 := fun D ev tb a rt Rd Wr m hP hR hW => by
  let X : WCx := ⟨rt.budget + N0, D, ev, tb, a, m, rt, Rd, Wr⟩
  have C : X.Ok N0 := ⟨.of_wide hP, hR, fun s hs => absurd (hP.live ▸ hs) (Option.not_mem_none s), hW, Nat.le_refl _,
    by omega⟩
  exact Eventually.monoR (WCx.call_run C hk (WCx.sweep_all C hP.live hk (WCx.calls_of h3 h2 h1 hN C))) fun _ h =>
    h.imp_right fun ⟨p1, p2, p3⟩ => ⟨p1, p2, p3.wide hP.live⟩

#guard_axioms run_layers_wide

end

end ProverAsm.Commit.X64.RunLayers.Wide
