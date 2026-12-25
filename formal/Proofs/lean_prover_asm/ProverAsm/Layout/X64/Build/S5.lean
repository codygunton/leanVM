module

public import ProverAsm.Layout.X64.Build.D5Walks
public import ProverAsm.Layout.X64.Build.D5Panic
public import ProverAsm.Layout.X64.Build.EdgeGen
public import ProverAsm.Layout.X64.Build.D4Defs
public import ProverAsm.Layout.X64.Build.Seg
public import ProverAsm.Commit.X64.Absorb.Div

/-!
# The bytecode counters' width and tasks (S5)

S5 runs from `c6` (2382) to the dispatch's start `cT5` (2447). It reads window `4`'s buffer and length `len`
(ghosts 244, 245), divides `len` by `num_threads() * 32` (2404 or 2409; `T < 2^32` workers, at least one, so the
divisor is neither `0` nor wrapped: the panic at 7827 is unreachable, `div5_false`), clamps the width `w` (ghost 246)
to `[1, max(len, 1)]` at `cW5` (2431), then divides `len + w - 1` (ghost 248) by `w` (2439 or 2445) for the tasks
(ghost 247) at `cT5`. Window `4` lies in a buffer handed out along the fragment, so `8 len ≤ 2^64` and nothing
wraps.

- `PW5`, `PT5`: the facts at `cW5` and `cT5`: D4's (`P6`) with the width's (`W5`), and the tasks';
- `s5_seg`: **S5's segment**, `c6` with `P6` to `cT5` with `PT5`, given `T < 2^32` (`hT`, from `TopologyAt` once
  decision 14(c) bounds it).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution
open ProverAsm.Model.Witness.Columns (Win Bufs)
open ProverAsm.Commit.X64 (add_toNat shl5_toNat ult_toNat)
open ProverAsm.Commit.X64.Absorb (div64_apply div32_apply trunc32_apply low32_ne ofNat_ne eq_ofNat_toNat)

set_option Elab.async false

@[expose] public section

/-- Window `4` of S4's model, the bytecode counters' column. -/
def win4 (M : Model4) : Win := M.wins.getD 4 Win.empty

/-- **The width's facts**: window `4`'s length `len` (ghost 245) with `8 len ≤ 2^64`, its address (ghost 244) when
not empty, and the width (ghost 246) in `[1, max(len, 1)]`. -/
def W5 (M : Model4) (g : Nat → BitVec 64) : Prop :=
  8 * (win4 M).len ≤ 2 ^ 64 ∧ (g 245).toNat = (win4 M).len ∧
    ((win4 M).len ≠ 0 → g 244 = M.ba.at (win4 M).buf + BitVec.ofNat 64 (8 * (win4 M).off)) ∧
    0 < (g 246).toNat ∧ ((g 246).toNat ≤ (win4 M).len ∨ (g 246).toNat = 1)

section
variable [Host]

/-- **The facts at `cW5`**: D4's (`P6`) and the width's (`W5`). -/
def PW5 (R₂ : RtState → MachineData → Prop) (σs : RtState) (T : Nat) (sc : Scratches) (pool wp : BitVec 64)
    (k : Nat) (tb : BitVec 64) (m0 : MachineData) (M : Model4) (a : BuildArgs) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  P6 R₂ σs T sc pool wp k tb m0 M a g d ∧ W5 M g

/-- **The facts at the dispatch's start `cT5`**: `PW5`, `len + w - 1` (ghost 248) and the tasks `⌈len / w⌉` (ghost
247). -/
def PT5 (R₂ : RtState → MachineData → Prop) (σs : RtState) (T : Nat) (sc : Scratches) (pool wp : BitVec 64)
    (k : Nat) (tb : BitVec 64) (m0 : MachineData) (M : Model4) (a : BuildArgs) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  PW5 R₂ σs T sc pool wp k tb m0 M a g d ∧ (g 248).toNat = (win4 M).len + (g 246).toNat - 1 ∧
    (g 247).toNat = ((win4 M).len + (g 246).toNat - 1) / (g 246).toNat

end

/-! ## The values -/

section
variable [Kraken.Labels] {env : Env}

/-- **The 32-bit `div`'s test**: `(x | y) >> 32 = 0` puts both below `2^32`. -/
theorem small5_lt {x y : Sym} (h : (small5 x y).eval env = true) :
    (x.eval env).toNat < 2 ^ 32 ∧ (y.eval env).toNat < 2 ^ 32 := by
  have h' : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (x.eval env) (y.eval env))
      (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true := h
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := rfl
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, hs, beq_iff_eq] at h'
  have := congrArg BitVec.toNat h'
  rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, BitVec.toNat_or, Nat.shiftRight_eq_div_pow] at this
  have h1 := Nat.left_le_or (n := (x.eval env).toNat) (m := (y.eval env).toNat)
  have h2 := Nat.right_le_or (n := (x.eval env).toNat) (m := (y.eval env).toNat)
  have hz : (0#64).toNat = 0 := rfl
  have : ((x.eval env).toNat ||| (y.eval env).toNat) < 2 ^ 32 := by
    rcases Nat.lt_or_ge ((x.eval env).toNat ||| (y.eval env).toNat) (2 ^ 32) with h3 | h3
    · exact h3
    · have := Nat.div_pos h3 (by decide : 0 < 2 ^ 32)
      omega
  omega

/-- **`num_threads() * 32`**, `T` the workers' count below `2^32`. -/
theorem divS5_toNat {T : Nat} (hT : (env.vars 84).toNat + (env.vars 85).toNat = T) (h32 : T < 2 ^ 32) :
    (divS5.eval env).toNat = 32 * T := by
  have hadd : (BinOp.apply .add .W64 (env.vars 85) (env.vars 84)).toNat = T := by
    rw [add_toNat (by omega)]
    omega
  show (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (env.vars 85) (env.vars 84)) (BitVec.ofNat 64 5)).toNat = _
  rw [shl5_toNat (by rw [hadd]; omega), hadd]

/-- `max(len, 1)`. -/
theorem len1S5_toNat {L : Nat} (hL : L ≤ 2 ^ 61) (hlen : (lenS5.eval env).toNat = L) :
    (len1S5.eval env).toNat = if L = 0 then 1 else L := by
  show (BinOp.apply .add .W64 (lenS5.eval env) (if CmpOp.apply .ult .W64 (lenS5.eval env) (BitVec.ofNat 64 1)
    then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)).toNat = _
  rw [ult_toNat, hlen]
  have h1 : (BitVec.ofNat 64 1).toNat = 1 := rfl
  have h0 : (BitVec.ofNat 64 0).toNat = 0 := rfl
  split
  · rename_i hc
    simp only [h1, decide_eq_true_eq] at hc
    rw [add_toNat (by rw [hlen, h1]; omega), hlen, h1]
    split <;> omega
  · rename_i hc
    simp only [h1, decide_eq_true_eq] at hc
    rw [add_toNat (by rw [hlen, h0]; omega), hlen, h0]
    split <;> omega

/-- `max(c, 64)`, `c` the tasks' value. -/
theorem capS5_toNat {c : Nat} (hc : (tasksI5.eval env).toNat = c) :
    (capS5.eval env).toNat = if c < 65 then 64 else c := by
  show (if (!CmpOp.apply .ult .W64 (tasksI5.eval env) (BitVec.ofNat 64 65)) = true then tasksI5.eval env
    else BitVec.ofNat 64 64).toNat = _
  rw [ult_toNat, hc]
  have h65 : (BitVec.ofNat 64 65).toNat = 65 := rfl
  have h64 : (BitVec.ofNat 64 64).toNat = 64 := rfl
  split
  · rename_i hn
    simp only [h65, Bool.not_eq_true', decide_eq_false_iff_not] at hn
    rw [hc]
    split <;> omega
  · rename_i hn
    simp only [h65, Bool.not_eq_true', decide_eq_false_iff_not] at hn
    rw [h64]
    split <;> omega

/-- **The chunk width** in `[1, max(len, 1)]`, the cap `max(⌈len / 32 T⌉, 64)` whatever the first `div` gave. -/
theorem widthS5_toNat {L : Nat} (hL : L ≤ 2 ^ 61) (hlen : (lenS5.eval env).toNat = L) :
    0 < (widthS5.eval env).toNat ∧ ((widthS5.eval env).toNat ≤ L ∨ (widthS5.eval env).toNat = 1) := by
  obtain ⟨c0, hc0⟩ : ∃ c0, (tasksI5.eval env).toNat = c0 := ⟨_, rfl⟩
  have h1 := len1S5_toNat hL hlen
  have h2 := capS5_toNat hc0
  show 0 < (if (!CmpOp.apply .ult .W64 (len1S5.eval env) (capS5.eval env)) = true then capS5.eval env
    else len1S5.eval env).toNat ∧ ((if (!CmpOp.apply .ult .W64 (len1S5.eval env) (capS5.eval env)) = true
      then capS5.eval env else len1S5.eval env).toNat ≤ L ∨
      (if (!CmpOp.apply .ult .W64 (len1S5.eval env) (capS5.eval env)) = true then capS5.eval env
        else len1S5.eval env).toNat = 1)
  have hA : (L ≠ 0 ∧ (len1S5.eval env).toNat = L) ∨ (L = 0 ∧ (len1S5.eval env).toNat = 1) := by
    by_cases h0 : L = 0
    · simp only [h0, ↓reduceIte] at h1
      omega
    · simp only [h0, ↓reduceIte] at h1
      omega
  have hB : 64 ≤ (capS5.eval env).toNat := by
    by_cases hc : c0 < 65
    · simp only [hc, ↓reduceIte] at h2
      omega
    · simp only [hc, ↓reduceIte] at h2
      omega
  generalize len1S5.eval env = A at hA ⊢
  generalize capS5.eval env = B at hB ⊢
  rw [ult_toNat]
  by_cases hlt : A.toNat < B.toNat
  · have hn : (!decide (A.toNat < B.toNat)) = false := by simp [hlt]
    rw [hn]
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · have hn : (!decide (A.toNat < B.toNat)) = true := by simp [hlt]
    rw [hn]
    simp only [↓reduceIte]
    omega

/-- **`len + w - 1`**, the second `div`'s dividend. -/
theorem dvdW5_toNat {L w : Nat} (h245 : (env.vars 245).toNat = L) (h246 : (env.vars 246).toNat = w) (hw : 0 < w)
    (hLw : L + w < 2 ^ 64) : (dvdW5.eval env).toNat = L + w - 1 := by
  have ha : (BinOp.apply .add .W64 (env.vars 245) (env.vars 246)).toNat = L + w := by
    rw [add_toNat (by omega)]
    omega
  show (BinOp.apply .sub .W64 (BinOp.apply .add .W64 (env.vars 245) (env.vars 246)) (BitVec.ofNat 64 1)).toNat = _
  generalize BinOp.apply .add .W64 (env.vars 245) (env.vars 246) = A at ha ⊢
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega)), ha]
  simp

/-- A ghost an edge gives by `s`. -/
theorem gOf_some {σ : List (Nat × Sym)} {j : Nat} {s : Sym} (h : σ.lookup j = some s) :
    gOf σ env j = s.eval env := by
  simp only [gOf, sv, h, Option.getD_some]

omit [Kraken.Labels] in
/-- The width's ghosts at the edge to `cW5`. -/
theorem σW5Ok_spec {σ : List (Nat × Sym)} (h : σW5Ok σ = true) :
    σ.lookup 244 = some (.load rWin 64 8) ∧ σ.lookup 245 = some lenS5 ∧ σ.lookup 246 = some widthS5 ∧
      ∀ q ∈ σ, 244 ≤ q.1 := by
  simp only [σW5Ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, fun q hq => (h.2 q hq).1⟩

omit [Kraken.Labels] in
/-- The tasks' ghosts at the edge to `cT5`. -/
theorem σT5Ok_spec {t : Sym} {σ : List (Nat × Sym)} (h : σT5Ok t σ = true) :
    σ.lookup 247 = some t ∧ σ.lookup 248 = some dvdW5 ∧ σ.lookup 244 = some (.var 244) ∧
      σ.lookup 245 = some (.var 245) ∧ σ.lookup 246 = some (.var 246) ∧ ∀ q ∈ σ, 244 ≤ q.1 := by
  simp only [σT5Ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, fun q hq => (h.2 q hq).1⟩

omit [Kraken.Labels] in
/-- **A leaf `leafD5Ok` accepts at the cut `B` of a directive `j`** that is no stop site: the edge's check. -/
theorem leafD5_at {A B : Cut2} {lf : Leaf} {j : Nat} (h : leafD5Ok A lf = true) (hs : lf.stop = .at j)
    (hj : stopSites.contains j = false) (hB : cutD5 j = some B) : edgeGen A B lf.S = true := by
  unfold leafD5Ok leafGen at h
  rw [hs] at h
  simp only [hj, hB, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
  exact h.1

end

/-! ## The facts across S5 -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {R₂ : RtState → MachineData → Prop} {M : Model4}

/-- **S3's facts with `X` and S4's buffers** read only the ghosts below `200` and `X`'s. -/
theorem P4B.congr {X : (Nat → BitVec 64) → RtState → MachineData → Prop} {b : Bufs} {g g' : Nat → BitVec 64}
    {d : MachineData} (h : P4B R₂ X σs T sc pool wp k tb m0 M b g d) (he : ∀ j < 200, g' j = g j)
    (hX : ∀ σ, X g σ d → X g' σ d) : P4B R₂ X σs T sc pool wp k tb m0 M b g' d := by
  obtain ⟨hPR, h165⟩ := h
  refine ⟨hPR.step (fun j hj => he j (by omega)) rfl (fun _ h => h) fun σ ⟨hr, hb, hx, hB⟩ =>
    ⟨hr, ?_, hX σ hx, Bufs4.congr he hB⟩, (he 165 (by omega)).trans h165⟩
  unfold Blocks3 at hb ⊢
  rw [he 98 (by omega), he 99 (by omega), he 173 (by omega)]
  exact hb

/-- **D4's facts at its end** read only the ghosts below `244`. -/
theorem P6.congr {g g' : Nat → BitVec 64} {d : MachineData} (h : P6 R₂ σs T sc pool wp k tb m0 M a g d)
    (he : ∀ j < 244, g' j = g j) : P6 R₂ σs T sc pool wp k tb m0 M a g' d := by
  obtain ⟨⟨chunk, hc, hPB⟩, hX, hTK, hW⟩ := h
  exact ⟨⟨chunk, hc, P4B.congr hPB (fun j hj => he j (by omega)) fun _ h => h⟩,
    X4D.keepMem hX (fun j hj => he j (by omega)) (he 214 (by omega)) fun _ _ => rfl, hTK,
    fun c hc => by rw [he (227 + c) (by omega)]; exact hW c hc⟩

omit [Host] in
/-- **The width's facts** read only the ghosts 244 to 246. -/
theorem W5.congr {g g' : Nat → BitVec 64} (h : W5 M g) (he : ∀ j, 244 ≤ j → j ≤ 246 → g' j = g j) : W5 M g' := by
  unfold W5 at h ⊢
  rw [he 244 (by omega) (by omega), he 245 (by omega) (by omega), he 246 (by omega) (by omega)]
  exact h

/-- **Window `4` at a cut with S3's regions and S4's buffers**: its length `L` (`8 L ≤ 2^64`: the window lies in
a buffer handed out, which does not wrap) at `72` of the windows' region, its address at `64` when not empty. -/
theorem win4_at {X : (Nat → BitVec 64) → RtState → MachineData → Prop} {b : Bufs} {g : Nat → BitVec 64}
    {d : MachineData} (hP : P4B R₂ X σs T sc pool wp k tb m0 M b g d) {A : Cut2} (hAr : A.rs = rs3)
    {g' : Nat → BitVec 64} (e173 : g' 173 = g 173) :
    8 * (win4 M).len ≤ 2 ^ 64 ∧ ((A.envAt k g' d).load rWin 72 8).toNat = (win4 M).len ∧
      ((win4 M).len ≠ 0 →
        (A.envAt k g' d).load rWin 64 8 = M.ba.at (win4 M).buf + BitVec.ofNat 64 (8 * (win4 M).off)) := by
  obtain ⟨⟨⟨-, σ, ⟨-, -, -, hBf⟩, -⟩, -⟩, -⟩ := hP.1
  obtain ⟨hf, hin, -, hWa, -⟩ := hBf
  have h4 : 4 < M.wins.size := by rw [hWa.1]; decide
  have hget : win4 M = M.wins[4] := by simp [win4, Array.getD, h4]
  have hbase : (A.envAt k g' d).base rWin = g 173 := by
    show ((A.regions g')[rWin]?.map (·.1)).getD 0 = _
    rw [Cut.regions_get, hAr]
    exact e173
  obtain ⟨hl, ha⟩ := hWa.2 4 h4
  rw [hget]
  have h8 : 8 * M.wins[4].len ≤ 2 ^ 64 := by
    by_cases h0 : M.wins[4].len = 0
    · rw [h0]
      decide
    have hle := hin 4 h4
    have hpos : 0 < b.len M.wins[4].buf := by omega
    have hf' := hf _ (List.mem_of_getElem? (blocks_get M.ba hpos)) (by show 0 < 8 * b.len _; omega)
    have hnw := hf'.1.2.2.2.1
    unfold NoWrap at hnw
    dsimp only at hnw
    omega
  refine ⟨h8, ?_, fun hne => ?_⟩
  · rw [load_usizeAt (by rw [hbase]; exact hl), BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [load_usizeAt (by rw [hbase]; exact ha hne)]
    exact BitVec.eq_of_toNat_eq (by simp)

/-- **D4's facts across an edge `edgeGen` accepts** between cuts with S3's regions and aliases, from a cut whose walks
write no `Pool`, the edge's ghosts from 244 on: S3's facts and S4's buffers (`p4b_walk`), `X4`, `TabKeep` and the
windows (`Win5`) kept, and `Q` of the new ghosts. -/
theorem p6_edge (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {tk : List (BitVec 64 × Nat)} (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 tk R₂)
    {A B : Cut2} (hAr : A.rs = rs3) (hAa : A.aliases = c3.aliases) (hpA : poolCuts.contains A.i = false)
    (hBr : B.rs = rs3) (hBa : B.aliases = c3.aliases) (hBb : B.bounds = boundsD)
    {Out : BitVec 64 → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {S' : SState}
    (hA : At2 k m0 8 Out (fun _ _ => False) A (P6 R₂ σs T sc pool wp k tb m0 M a) g st)
    (hm : Match (A.envAt k g st.data) S' st1.data) (hpc : st1.pc = Host.addrOf (k + B.i))
    (hok : edgeGen A B S' = true) (hσ : ∀ q ∈ σE A B S', 244 ≤ q.1) {Q : (Nat → BitVec 64) → Prop}
    (hQ : Q (gOf (σE A B S') (A.envAt k g st.data))) :
    At2 k m0 8 Out (fun _ _ => False) B (fun g d => P6 R₂ σs T sc pool wp k tb m0 M a g d ∧ Q g)
      (gOf (σE A B S') (A.envAt k g st.data)) st1 := by
  obtain ⟨⟨chunk, hc, hPB⟩, hX, hTK, hW⟩ := hA.p
  have he : ∀ j < 244, gOf (σE A B S') (A.envAt k g st.data) j = g j := fun j hj => gOf_low hσ _ hj
  have hw : writesWithin S' lim4 = true := writes_lim4 hok hpA (by simp [limNew, hAr])
  have hA' : At2 k m0 8 Out (fun _ _ => False) A (P4B R₂ (fun _ _ _ => True) σs T sc pool wp k tb m0 M
      (memFillB chunk (fillsTo M.b M.wins M.fill 6) M.wins a)) g st := { hA with p := hPB }
  have hg56 : g 56 = tb + addrOf inTaskDtpoffLabel := hPB.1.1.1.1.2.2.2.1
  exact edgeGen_at h hA (exA := []) (by rw [hAr, List.append_nil]) (alA := []) (by rw [hAa, List.append_nil])
    (exB := []) (by rw [hBr, List.append_nil]) (alB := []) (by rw [hBa, List.append_nil]) hBb
    (fun _ h => absurd h List.not_mem_nil) hm hpc hok hPB.1.2.2.2.2 hPB.2
    (fresh2_none (by rw [hBr]; exact rN_le_pGen B)) (fun _ h => absurd h List.not_mem_nil)
    ⟨⟨⟨chunk, hc, p4b_walk h hS8 hRO hA' (ex := []) (by rw [hAr, List.append_nil]) hm hw
        (fun j hj => he j (by omega)) fun _ _ => trivial⟩,
      X4D.walk h hS8 hA' hAr hm hw (fun j hj => he j (by omega)) (he 214 (by omega)) hX,
      TabKeep.walk h hS8 hA hAr hg56 hm hw hTK, fun c hc4 => by rw [he (227 + c) (by omega)]; exact hW c hc4⟩, hQ⟩

/-! ## The segment -/

/-- **From `c6` to `cW5`**: `num_threads() * 32` neither `0` nor wrapped (the panic at 7827 refuted by
`div5_false`), the first `div` (64-bit at 2404, 32-bit at 2409) and the width's clamp. -/
theorem c6_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {tk : List (BitVec 64 × Nat)} (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 tk R₂)
    (hT : T < 2 ^ 32) {Out : BitVec 64 → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 Out (fun _ _ => False) c6 (P6 R₂ σs T sc pool wp k tb m0 M a) g st) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g, At2 k m0 8 Out (fun _ _ => False) cW5
      (PW5 R₂ σs T sc pool wp k tb m0 M a) g st2) st := by
  obtain ⟨chunk, hc, hPB⟩ := hA.p.1
  have hTs : (g 84).toNat + (g 85).toNat = T := hPB.1.2.2.2.1
  obtain ⟨_, _, -, -, -, -, hT1⟩ := h.2.2.2.2.1.1.1
  obtain ⟨L, hL⟩ : ∃ L, (win4 M).len = L := ⟨_, rfl⟩
  let q := BitVec.ofNat 64 (L / (32 * T))
  let r := BitVec.ofNat 64 (L % (32 * T))
  let g1 := setG (setG g 250 q) 251 r
  have eg : ∀ j, j ≠ 250 → j ≠ 251 → g1 j = g j := fun j h1 h2 => (setG_ne h2).trans (setG_ne h1)
  have e250 : g1 250 = q := (setG_ne (by decide)).trans setG_eq
  have e251 : g1 251 = r := setG_eq
  have hA1 : At2 k m0 8 Out (fun _ _ => False) c6 (P6 R₂ σs T sc pool wp k tb m0 M a) g1 st :=
    At2.update (j := 251) (x := r)
      (At2.update (j := 250) (x := q) hA (by decide) (by decide) c6_free.1 (fun _ => Iff.rfl)
        (P6.congr hA.p fun j hj => setG_ne (by omega)))
      (by decide) (by decide) c6_free.2 (fun _ => Iff.rfl) (P6.congr hA.p fun j hj => eg j (by omega) (by omega))
  have v84 : ((c6.envAt k g1 st.data).vars 84).toNat + ((c6.envAt k g1 st.data).vars 85).toNat = T := by
    show (g1 84).toNat + (g1 85).toNat = T
    rw [eg 84 (by decide) (by decide), eg 85 (by decide) (by decide)]
    exact hTs
  obtain ⟨hL8, hlen, haddr⟩ := win4_at hPB (A := c6) rfl (g' := g1) (eg 173 (by decide) (by decide))
  rw [hL] at hL8 hlen haddr
  have hlen' : (lenS5.eval (c6.envAt k g1 st.data)).toNat = L := hlen
  have hdiv := divS5_toNat v84 hT
  have hlv : lenS5.eval (c6.envAt k g1 st.data) = BitVec.ofNat 64 L := eq_ofNat_toNat hlen'
  have hdv : divS5.eval (c6.envAt k g1 st.data) = BitVec.ofNat 64 (32 * T) := eq_ofNat_toNat hdiv
  -- the edge to `cW5`
  have toW5 : ∀ {S' : SState} {st2 : MachineState}, Match (c6.envAt k g1 st.data) S' st2.data →
      st2.pc = Host.addrOf (k + cW5.i) → edgeGen c6 cW5 S' = true → σW5Ok (σE c6 cW5 S') = true →
      ∃ g, At2 k m0 8 Out (fun _ _ => False) cW5 (PW5 R₂ σs T sc pool wp k tb m0 M a) g st2 := by
    intro S' st2 hm hpc hok hσ
    obtain ⟨s244, s245, s246, hge⟩ := σW5Ok_spec hσ
    have hw := widthS5_toNat (env := c6.envAt k g1 st.data) (by omega : L ≤ 2 ^ 61) hlen'
    refine ⟨_, p6_edge h hS8 hRO (A := c6) (B := cW5) rfl rfl rfl rfl rfl rfl hA1 hm hpc hok hge (Q := W5 M) ?_⟩
    unfold W5
    rw [gOf_some s244, gOf_some s245, gOf_some s246, hL]
    exact ⟨hL8, hlen', haddr, hw.1, hw.2⟩
  refine At2.walk hp hA1 wk6_eq ⟨trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, trivial⟩
  · -- the panic: `num_threads() * 32 = 0`
    intro st' ⟨_, hc, _⟩
    refine absurd (fun c hc' => ?_) (div5_false v84 hT1 hT)
    simp only [pDiv5, List.mem_singleton] at hc'
    subst hc'
    exact hc.1
  · -- the 32-bit `div`
    intro st' ⟨hm, hc, hpc⟩
    have hc1 : (small5 lenS5 divS5).eval (c6.envAt k g1 st.data) = true := hc.1
    have hsm := small5_lt hc1
    rw [hlen', hdiv] at hsm
    obtain ⟨hr1, hr2, hr3, -, -, -⟩ := wk6_div
    obtain ⟨d1, pc1⟩ := st'
    change pc1 = Host.addrOf (k + 2409) at hpc
    subst hpc
    have hq := div32_apply L (32 * T) hsm.1 hsm.2
    refine Eventually.bind (step_div (Or.inl rfl) (r := .rcx) (i := 250) (j := 251) (placed_infix hp code2409) hm
      (by rw [hm.regs .rdx _ hr2]; rfl) (by rw [hm.regs .rcx _ hr3, hdv]; exact low32_ne hsm.2 (by omega))
      (by
        rw [hm.regs .rax _ hr1, hm.regs .rcx _ hr3]
        show g1 250 = udivW .W32 (UnOp.apply .trunc .W32 (lenS5.eval (c6.envAt k g1 st.data)))
          (divS5.eval (c6.envAt k g1 st.data))
        rw [e250, hlv, hdv, hq.1])
      (by
        rw [hm.regs .rax _ hr1, hm.regs .rcx _ hr3]
        show g1 251 = umodW .W32 (UnOp.apply .trunc .W32 (lenS5.eval (c6.envAt k g1 st.data)))
          (divS5.eval (c6.envAt k g1 st.data))
        rw [e251, hlv, hdv, hq.2])) fun s' ⟨hps, hms⟩ => ?_
    have hok := wk6l_ok
    rw [wk6l_eq] at hok
    simp only [leavesOk, List.all_cons, List.all_nil, Bool.and_true] at hok
    refine walk_then hp wk6l_eq hA1.wf ⟨trivial, trivial⟩ (by rw [hps]) hms
      ⟨fun st2 ⟨hm2, _, hpc2⟩ => .done _ (toW5 hm2 hpc2 (leafD5_at hok rfl (by decide) rfl) wk6l_σ), trivial⟩
  · -- the 64-bit `div`
    rintro st' ⟨hm, -, hpc⟩
    obtain ⟨-, -, -, hr1, hr2, hr3⟩ := wk6_div
    obtain ⟨d1, pc1⟩ := st'
    change pc1 = Host.addrOf (k + 2404) at hpc
    subst hpc
    have hq := div64_apply L (32 * T) (by omega) (by omega)
    refine Eventually.bind (step_div (Or.inr rfl) (r := .rcx) (i := 250) (j := 251) (placed_infix hp code2404) hm
      (by rw [hm.regs .rdx _ hr2]; rfl) (by rw [hm.regs .rcx _ hr3, hdv]; exact ofNat_ne (by omega) (by omega))
      (by
        rw [hm.regs .rax _ hr1, hm.regs .rcx _ hr3]
        show g1 250 = udivW .W64 (lenS5.eval (c6.envAt k g1 st.data)) (divS5.eval (c6.envAt k g1 st.data))
        rw [e250, hlv, hdv, hq.1])
      (by
        rw [hm.regs .rax _ hr1, hm.regs .rcx _ hr3]
        show g1 251 = umodW .W64 (lenS5.eval (c6.envAt k g1 st.data)) (divS5.eval (c6.envAt k g1 st.data))
        rw [e251, hlv, hdv, hq.2])) fun s' ⟨hps, hms⟩ => ?_
    have hok := wk6q_ok
    rw [wk6q_eq] at hok
    simp only [leavesOk, List.all_cons, List.all_nil, Bool.and_true] at hok
    refine walk_then hp wk6q_eq hA1.wf ⟨trivial, trivial⟩ (by rw [hps]) hms
      ⟨fun st2 ⟨hm2, _, hpc2⟩ => .done _ (toW5 hm2 hpc2 (leafD5_at hok rfl (by decide) rfl) wk6q_σ), trivial⟩

/-- **From `cW5` to `cT5`**: the second `div` (64-bit at 2439, 32-bit at 2445) of `len + w - 1` by the width,
which `W5` puts in `[1, max(len, 1)]`, `8 len ≤ 2^64`: neither the dividend nor the quotient wraps. -/
theorem cW5_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {tk : List (BitVec 64 × Nat)} (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 tk R₂)
    {Out : BitVec 64 → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 Out (fun _ _ => False) cW5 (PW5 R₂ σs T sc pool wp k tb m0 M a) g st) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g, At2 k m0 8 Out (fun _ _ => False) cT5
      (PT5 R₂ σs T sc pool wp k tb m0 M a) g st2) st := by
  obtain ⟨L, hL⟩ : ∃ L, (win4 M).len = L := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, (g 246).toNat = w := ⟨_, rfl⟩
  have hW5 := hA.p.2
  obtain ⟨hL8, h245, -, hw0, hwL⟩ := hW5
  rw [hL] at hL8 h245 hwL
  rw [hw] at hw0 hwL
  let q := BitVec.ofNat 64 ((L + w - 1) / w)
  let r := BitVec.ofNat 64 ((L + w - 1) % w)
  let g1 := setG (setG g 250 q) 251 r
  have eg : ∀ j, j ≠ 250 → j ≠ 251 → g1 j = g j := fun j h1 h2 => (setG_ne h2).trans (setG_ne h1)
  have e250 : g1 250 = q := (setG_ne (by decide)).trans setG_eq
  have e251 : g1 251 = r := setG_eq
  have hP1 : ∀ {x y : BitVec 64}, PW5 R₂ σs T sc pool wp k tb m0 M a (setG (setG g 250 x) 251 y) st.data ∧
      PW5 R₂ σs T sc pool wp k tb m0 M a (setG g 250 x) st.data := fun {x y} =>
    ⟨⟨P6.congr hA.p.1 fun j hj => (setG_ne (by omega)).trans (setG_ne (by omega)),
      W5.congr hA.p.2 fun j h1 h2 => (setG_ne (by omega)).trans (setG_ne (by omega))⟩,
     ⟨P6.congr hA.p.1 fun j hj => setG_ne (by omega), W5.congr hA.p.2 fun j h1 h2 => setG_ne (by omega)⟩⟩
  have hA1 : At2 k m0 8 Out (fun _ _ => False) cW5 (PW5 R₂ σs T sc pool wp k tb m0 M a) g1 st :=
    At2.update (j := 251) (x := r)
      (At2.update (j := 250) (x := q) hA (by decide) (by decide) cW5_free.1 (fun _ => Iff.rfl) (hP1 (y := r)).2)
      (by decide) (by decide) cW5_free.2 (fun _ => Iff.rfl) hP1.1
  have h245' : ((cW5.envAt k g1 st.data).vars 245).toNat = L := by
    show (g1 245).toNat = L
    rw [eg 245 (by decide) (by decide)]
    exact h245
  have h246' : ((cW5.envAt k g1 st.data).vars 246).toNat = w := by
    show (g1 246).toNat = w
    rw [eg 246 (by decide) (by decide)]
    exact hw
  have hdvd := dvdW5_toNat h245' h246' hw0 (by omega)
  have hdv : dvdW5.eval (cW5.envAt k g1 st.data) = BitVec.ofNat 64 (L + w - 1) := eq_ofNat_toNat hdvd
  have h246g : (g1 246).toNat = w := h246'
  have h246v : g1 246 = BitVec.ofNat 64 w := eq_ofNat_toNat h246'
  -- the edge to `cT5`
  have toT5 : ∀ {t : Sym} {S' : SState} {st2 : MachineState}, Match (cW5.envAt k g1 st.data) S' st2.data →
      st2.pc = Host.addrOf (k + cT5.i) → edgeGen cW5 cT5 S' = true → σT5Ok t (σE cW5 cT5 S') = true →
      (t.eval (cW5.envAt k g1 st.data)).toNat = (L + w - 1) / w →
      ∃ g, At2 k m0 8 Out (fun _ _ => False) cT5 (PT5 R₂ σs T sc pool wp k tb m0 M a) g st2 := by
    intro t S' st2 hm hpc hok hσ ht
    obtain ⟨s247, s248, s244, s245, s246, hge⟩ := σT5Ok_spec hσ
    have e246 : gOf (σE cW5 cT5 S') (cW5.envAt k g1 st.data) 246 = g1 246 := gOf_some s246
    have hB := p6_edge h hS8 hRO (A := cW5) (B := cT5) rfl rfl rfl rfl rfl rfl { hA1 with p := hA1.p.1 } hm hpc hok
      hge (Q := fun g' => W5 M g' ∧ (g' 248).toNat = (win4 M).len + (g' 246).toNat - 1 ∧
        (g' 247).toNat = ((win4 M).len + (g' 246).toNat - 1) / (g' 246).toNat)
      ⟨W5.congr hA1.p.2 fun j h1 h2 => by
          rcases (by omega : j = 244 ∨ j = 245 ∨ j = 246) with rfl | rfl | rfl
          · exact gOf_some s244
          · exact gOf_some s245
          · exact e246,
        by rw [gOf_some s248, e246, hdvd, hL, h246g],
        by rw [gOf_some s247, e246, ht, hL, h246g]⟩
    exact ⟨_, { hB with p := ⟨⟨hB.p.1, hB.p.2.1⟩, hB.p.2.2⟩ }⟩
  refine At2.walk hp hA1 wkW5_eq ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · -- the 32-bit `div`
    intro st' ⟨hm, hc, hpc⟩
    have hc1 : (small5 dvdW5 (.var 246)).eval (cW5.envAt k g1 st.data) = true := hc.1
    have hsm := small5_lt hc1
    rw [hdvd] at hsm
    have hsm2 : w < 2 ^ 32 := by have := hsm.2; rwa [Sym.eval, h246'] at this
    obtain ⟨hr1, hr2, hr3, -, -, -⟩ := wkW5_div
    obtain ⟨d1, pc1⟩ := st'
    change pc1 = Host.addrOf (k + 2445) at hpc
    subst hpc
    have hq := div32_apply (L + w - 1) w hsm.1 hsm2
    refine Eventually.bind (step_div (Or.inl rfl) (r := .r15) (i := 250) (j := 251) (placed_infix hp code2445) hm
      (by rw [hm.regs .rdx _ hr2]; rfl)
      (by rw [hm.regs .r15 _ hr3]; show low .W32 (g1 246) ≠ 0; rw [h246v]; exact low32_ne hsm2 hw0)
      (by
        rw [hm.regs .rax _ hr1, hm.regs .r15 _ hr3]
        show g1 250 = udivW .W32 (UnOp.apply .trunc .W32 (dvdW5.eval (cW5.envAt k g1 st.data))) (g1 246)
        rw [e250, hdv, h246v, hq.1])
      (by
        rw [hm.regs .rax _ hr1, hm.regs .r15 _ hr3]
        show g1 251 = umodW .W32 (UnOp.apply .trunc .W32 (dvdW5.eval (cW5.envAt k g1 st.data))) (g1 246)
        rw [e251, hdv, h246v, hq.2])) fun s' ⟨hps, hms⟩ => ?_
    have hok := wkW5l_ok
    rw [wkW5l_eq] at hok
    simp only [leavesOk, List.all_cons, List.all_nil, Bool.and_true] at hok
    have hdl : (L + w - 1) / w < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hsm.1
    refine walk_then hp wkW5l_eq hA1.wf ⟨trivial, trivial⟩ (by rw [hps]) hms
      ⟨fun st2 ⟨hm2, _, hpc2⟩ => .done _ (toT5 hm2 hpc2 (leafD5_at hok rfl (by decide) rfl) wkW5l_σ ?_), trivial⟩
    show (UnOp.apply .trunc .W32 (g1 250)).toNat = _
    rw [e250, trunc32_apply hdl, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  · -- the 64-bit `div`
    rintro st' ⟨hm, -, hpc⟩
    obtain ⟨-, -, -, hr1, hr2, hr3⟩ := wkW5_div
    obtain ⟨d1, pc1⟩ := st'
    change pc1 = Host.addrOf (k + 2439) at hpc
    subst hpc
    have hq := div64_apply (L + w - 1) w (by omega) (by omega)
    refine Eventually.bind (step_div (Or.inr rfl) (r := .r15) (i := 250) (j := 251) (placed_infix hp code2439) hm
      (by rw [hm.regs .rdx _ hr2]; rfl)
      (by rw [hm.regs .r15 _ hr3]; show low .W64 (g1 246) ≠ 0; rw [h246v]; exact ofNat_ne (by omega) hw0)
      (by
        rw [hm.regs .rax _ hr1, hm.regs .r15 _ hr3]
        show g1 250 = udivW .W64 (dvdW5.eval (cW5.envAt k g1 st.data)) (g1 246)
        rw [e250, hdv, h246v, hq.1])
      (by
        rw [hm.regs .rax _ hr1, hm.regs .r15 _ hr3]
        show g1 251 = umodW .W64 (dvdW5.eval (cW5.envAt k g1 st.data)) (g1 246)
        rw [e251, hdv, h246v, hq.2])) fun s' ⟨hps, hms⟩ => ?_
    have hok := wkW5q_ok
    rw [wkW5q_eq] at hok
    simp only [leavesOk, List.all_cons, List.all_nil, Bool.and_true] at hok
    refine walk_then hp wkW5q_eq hA1.wf ⟨trivial, trivial⟩ (by rw [hps]) hms
      ⟨fun st2 ⟨hm2, _, hpc2⟩ => .done _ (toT5 hm2 hpc2 (leafD5_at hok rfl (by decide) rfl) wkW5q_σ ?_), trivial⟩
    show (g1 250).toNat = _
    rw [e250, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))

/-- **S5's segment**: from `c6` with D4's facts to the dispatch's start `cT5` with the width and the tasks
(`PT5`), no stop on the way, the outer memory S4's (`SegF`); `T < 2^32` (`hT`) until decision 14(c)'s `TopologyAt`
bound. -/
theorem s5_seg (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {tk : List (BitVec 64 × Nat)} (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 tk R₂)
    (hT : T < 2 ^ 32) :
    SegF k S σs T pool wp sc tb a m0 c6 (P6 R₂ σs T sc pool wp k tb m0 M a) cT5
      (PT5 R₂ σs T sc pool wp k tb m0 M a) := fun _ _ hA =>
  (c6_step hp h hS8 hRO hT hA).bind fun _ ⟨_, hA1⟩ => (cW5_step hp h hS8 hRO hA1).mono fun _ h2 => .inl h2

end

end

end ProverAsm.Layout.X64.Build
