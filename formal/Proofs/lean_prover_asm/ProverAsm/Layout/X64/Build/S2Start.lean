module

public import ProverAsm.Layout.X64.Build.S2AKit
public import ProverAsm.Layout.X64.Build.S2Walks
public import NativeRustcProverX64.Transcript.Proof.Common

/-!
# `split_stack` (S2): the stack's allocation (x86-64)

S2 starts at `c339`, with the facts `PF` that `front_run` gives (`PA.of_front`).

- `QLen.committed`: `q`'s length is the model's `committed_len` (`qLenV_committed`: ghosts 42 and 43 are the
  `Layout`'s `mu` and `n_lanes`, `start_shape`, and `BuildPre`'s shape clause keeps the shift exact);
- `c339_step`: `w339` panics (`log_n_rows ≤ 5`), stops (`handle_error`), takes the dangling `q` (no slot) to `c574`,
  or calls `malloc` of `q`'s `8 · qLen` bytes, to `c534`;
- `c534_step`: a null block stops, else to `c574`, `q` a block handed out along the fragment (`QAt`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-- `q`'s length as `w339` computes it (`qLenS`): the `Layout`'s `n_lanes` (ghost 43) shifted by
`log_n_rows - 6` (ghost 42). -/
def qLenV (g : Nat → BitVec 64) : BitVec 64 :=
  BinOp.apply .shl .W64 (g 43) (BinOp.apply .merge .W8 (g 42) (BinOp.apply .add .W8 (BitVec.ofNat 64 58) (g 42)))

/-- `q`'s length (ghost 94): `qLenV`, below `2^61`, `log_n_rows` above `5`. -/
def QLen (g : Nat → BitVec 64) : Prop := g 94 = qLenV g ∧ (g 94).toNat < 2 ^ 61 ∧ 5 < (g 42).toNat

/-- `w339`'s shift count from `log_n_rows` (`58 + log_n_rows` in its low byte, masked by `63`): `log_n_rows - 6`. -/
theorem qShift_eq : ∀ mu < 70, 6 ≤ mu → shiftCount .W64 (BinOp.apply .merge .W8 (BitVec.ofNat 64 mu)
    (BinOp.apply .add .W8 (BitVec.ofNat 64 58) (BitVec.ofNat 64 mu))) = mu - 6 := by
  decide +kernel

/-- A 64-bit `shl`: the value shifted by the masked count. -/
theorem shl_W64 (x y : BitVec 64) : BinOp.apply .shl .W64 x y = x <<< shiftCount .W64 y := by
  simp only [BinOp.apply, low_W64, ext_W64]

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Stp : MachineState → Prop} [StopOk Stp a]

/-- **The `Layout`'s `mu` and `n_lanes`** (ghosts 42, 43), the start's words. -/
theorem start_shape (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) {it : BitVec 64}
    {g : Nat → BitVec 64} {d : MachineData} (hB : PB k it m0 g d) :
    g 42 = BitVec.ofNat 64 a.layout.shape.mu ∧ g 43 = BitVec.ofNat 64 a.layout.shape.nLanes := by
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
  have h96 := ha 96
  have h104 := ha 104
  simp only [Nat.reduceAdd] at h96 h104
  obtain ⟨-, -, -, -, -, -, -, -, hmu, hn, -⟩ := h.args
  refine ⟨?_, ?_⟩
  · rw [hσ 42 (by omega) (by omega), show sv σ0 42 = .load 0 2536 8 from rfl]
    refine (NativeRustcProverX64.Transcript.load_word (w := a.layout.shape.mu.toUInt64) ?_).trans rfl
    rw [h96]
    exact hmu.2
  · rw [hσ 43 (by omega) (by omega), show sv σ0 43 = .load 0 2544 8 from rfl]
    refine (NativeRustcProverX64.Transcript.load_word (w := a.layout.shape.nLanes.toUInt64) ?_).trans rfl
    rw [h104]
    exact hn.2

/-- **`q`'s length** in numbers: `n_lanes · 2^(mu - 6)`. -/
theorem qLenV_nat (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) {it : BitVec 64}
    {g : Nat → BitVec 64} {d : MachineData} (hB : PB k it m0 g d) (h6 : 6 ≤ a.layout.shape.mu) :
    (qLenV g).toNat = a.layout.shape.nLanes * 2 ^ (a.layout.shape.mu - 6) := by
  obtain ⟨h42, h43⟩ := start_shape h hB
  obtain ⟨hmu, hlen, -⟩ := h.shape
  have hn : a.layout.shape.nLanes < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) hlen
  unfold qLenV
  rw [shl_W64, h42, h43, qShift_eq _ hmu h6, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlen]

/-- **`q`'s length is `committed_len`**: `w339`'s `qLenV` over the start's `mu` and `n_lanes`, `log_n_rows`
above `5`. -/
theorem qLenV_committed (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) {it : BitVec 64}
    {g : Nat → BitVec 64} {d : MachineData} (hB : PB k it m0 g d) (h5 : 5 < (g 42).toNat) :
    ProverAsm.Model.Witness.Columns.committedLen a.stackLayout.mu a.stackLayout.nLanes = some (qLenV g).toNat := by
  obtain ⟨h42, -⟩ := start_shape h hB
  obtain ⟨hmu, -⟩ := h.shape
  have hm : (g 42).toNat = a.layout.shape.mu := by
    rw [h42, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hmu (by decide))
  show (if 6 ≤ a.layout.shape.mu then some (a.layout.shape.nLanes <<< (a.layout.shape.mu - 6)) else none) = _
  simp only [show 6 ≤ a.layout.shape.mu by omega, ↓reduceIte]
  rw [qLenV_nat h hB (by omega), Nat.shiftLeft_eq]

/-- **`q`'s length (ghost 94) is `committed_len`** wherever S2 carries `QLen`. -/
theorem QLen.committed (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) {it : BitVec 64}
    {g : Nat → BitVec 64} {d : MachineData} (hB : PB k it m0 g d) (hq : QLen g) :
    ProverAsm.Model.Witness.Columns.committedLen a.stackLayout.mu a.stackLayout.nLanes = some (g 94).toNat := by
  rw [hq.1]
  exact qLenV_committed h hB hq.2.2

end

/-- **After `q`'s `malloc`** (`c534`): `q`'s length positive, the result (ghost 95) null, with its cause
(`Host.refuses`), or a block of its `8 · qLen` bytes handed out along the fragment, apart from `g_powers`' buffer. -/
def X534 [Host] (σs : RtState) (m0 : MachineData) (g : Nat → BitVec 64) (σ : RtState) (d : MachineData) : Prop :=
  QLen g ∧ 0 < (g 94).toNat ∧ ((g 95 = 0 ∧ Host.refuses) ∨ Blk σs m0 (gbOf g) (g 95, 8 * (g 94).toNat) σ d)

/-- **`q` allocated** (`c574` on): no slot and the dangling `8`, or a block of `8 · qLen` bytes handed out along the
fragment, apart from `g_powers`' buffer. -/
def QAt (σs : RtState) (m0 : MachineData) (g : Nat → BitVec 64) (σ : RtState) (d : MachineData) : Prop :=
  QLen g ∧ ((g 94 = 0 ∧ g 95 = 8) ∨ (0 < (g 94).toNat ∧ Blk σs m0 (gbOf g) (g 95, 8 * (g 94).toNat) σ d))

/-! ## `w339`'s conditions -/

section
variable [Host] {env : Env}

/-- **`log_n_rows` above `5`** past `panic_fmt`'s branch. -/
theorem mu_gt (h : ((SBool.cmp .ult .W64 (.var 42) (.lit 5)).or (SBool.cmp .eq .W64 (.var 42) (.lit 5))).eval env =
    false) : 5 < (env.vars 42).toNat := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Bool.or_eq_false_iff, BitVec.ult, decide_eq_false_iff_not,
    beq_eq_false_iff_ne, BitVec.toNat_ofNat] at h
  obtain ⟨h1, h2⟩ := h
  by_contra h3
  rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt h3) with h4 | h4
  · exact h1 (by simpa using h4)
  · exact h2 (BitVec.eq_of_toNat_eq (by simpa using h4))

/-- **`panic_fmt`'s branch** needs `log_n_rows` of at most `5`. -/
theorem mu_le (h6 : 6 ≤ (env.vars 42).toNat)
    (h : ((SBool.cmp .ult .W64 (.var 42) (.lit 5)).or (SBool.cmp .eq .W64 (.var 42) (.lit 5))).eval env = true) :
    False := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Bool.or_eq_true, BitVec.ult, decide_eq_true_eq,
    beq_iff_eq] at h
  rcases h with h | h
  · have : (env.vars 42).toNat < 5 := h
    omega
  · rw [h] at h6
    exact absurd h6 (by decide)

/-- **A block not null** on `handle_error`'s other branch. -/
theorem ne_zero_of {j : Nat}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).not.eval env = true) : env.vars j ≠ 0 := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, Bool.not_eq_true',
    beq_eq_false_iff_ne] at h
  exact h

end

/-! ## The steps -/

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S Sr : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Stp : MachineState → Prop} [StopOk Stp a]

omit [StopOk Stp a] in
/-- **From `split_stack`'s start** (`c339`): `w339` stops, reaches `c574` with no slot, or calls `malloc` of `q`'s
bytes, its contract (with `Sr + 8 ≤ S` bytes of stack) returning at `c534`, the call kept. Only the panics are asked
of `Stp`. -/
theorem c339_stepC [PanicOk Stp a] (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S)
    (hmal : MallocSpec rt Sr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 c339 (fun _ _ _ => True) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 c534
        (WithCall Stp "malloc" (Host.addrOf (k + c534.i)) 95 (X534 σs m0)) g st2) ∨
      (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 c574 (QAt σs m0) g st2) ∨ Stp st2) st := by
  have hS8 : 8 ≤ S := by omega
  have hrs : c339.rs[0]? = some (17, 2896) := rfl
  refine At2.walkB (cuts := cutsS2) (jt := jt) hp hA w339 ⟨trivial, trivial, rfl, trivial, trivial⟩ ?_
  obtain ⟨r0, r3, -⟩ := stopsA_rsp
  obtain ⟨-, -, h94c, h94, h95⟩ := w339_ghosts
  obtain ⟨g42, g43⟩ := start_shape h hA.p.1.1
  obtain ⟨hmu, hlen, -⟩ := h.shape
  have h6 : 6 ≤ a.layout.shape.mu := by
    obtain ⟨q, r, hq, -⟩ := h.carveOk
    unfold ProverAsm.Model.Witness.Columns.committedLen at hq
    split at hq
    · assumption
    · cases hq
  refine ⟨fun s hl => (panic_leafB (a := a) hp hA hrs hl.1 r0 (by decide) hl.2.2 fun _ => ?_).mono fun _ h => .inr
      (.inr h),
    fun st1 hl => ?_, fun st1 hl => ?_,
    fun s hl => (panic_leafB (a := a) hp hA hrs hl.1 r3 (by decide) hl.2.2 fun hf => ?_).mono fun _ h => .inr (.inr h),
    trivial⟩
  · -- `log_n_rows` is above `5`
    obtain ⟨-, ⟨hx, -⟩, -⟩ := hl
    exact mu_le (by rw [show (c339.envAt k g st.data).vars 42 = g 42 from rfl, g42, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hmu (by decide))]; exact h6) hx
  · -- size `0`: the dangling `q`, to `c574`
    obtain ⟨hm, ⟨hz, hov, h5, -⟩, hpc⟩ := hl
    have hb := n_lt (x := qLenS) hov
    have hq0 := n_zero (x := qLenS) hz hb
    obtain ⟨hok, hcov⟩ := w339_q_ok
    have he : ∀ j < 93, gOf (σOfX [] c574 w339.S1) (c339.envAt k g st.data) j = g j := fun j hj => gOf_low
        (σOfX_ge _ _ _) _ hj
    have e94 : gOf (σOfX [] c574 w339.S1) (c339.envAt k g st.data) 94 = qLenS.eval (c339.envAt k g st.data) := by
      show (sv _ 94).eval _ = _
      rw [sv, h94]
      rfl
    have e95 : gOf (σOfX [] c574 w339.S1) (c339.envAt k g st.data) 95 = 8 := by
      show (sv _ 95).eval _ = _
      rw [sv, h95]
      rfl
    refine .done _ (.inr (.inl ⟨_, edgeS2 h hS8 (A := c339) (B := c574) (o := false) (i := false) (o' := false)
        (i' := false)
      rfl rfl rfl rfl rfl rfl hA (fun _ _ => ⟨nofun, nofun⟩) hm hpc hok hcov (fresh2_none (by decide)) fun _ _ _ _ _ =>
          ⟨⟨?_, ?_, ?_⟩, .inl ⟨?_, e95⟩⟩⟩))
    · rw [e94]
      unfold qLenV
      rw [he 42 (by omega), he 43 (by omega)]
      rfl
    · rw [e94]
      exact hb
    · rw [he 42 (by omega)]
      exact mu_gt h5
    · rw [e94]
      exact hq0
  · -- `malloc`'s call, to `c534`
    obtain ⟨hm, ⟨hz, hov, h5, -⟩, hpc⟩ := hl
    have hb := n_lt (x := qLenS) hov
    have hnp := n_pos (x := qLenS) hz hb
    obtain ⟨rdi, rsp⟩ := w339_malloc_regs
    obtain ⟨hok, hcov⟩ := w339_malloc_ok
    have hrdi : (reg st1.data .rdi).toNat = 8 * (qLenS.eval (c339.envAt k g st.data)).toNat := by
      rw [show reg st1.data .rdi = _ from hm.regs _ _ rdi]
      exact size_eq hb
    by_cases hstp : Stp st1
    · exact .done _ (.inr (.inr hstp))
    have hcall : st1.pc = Kraken.label! "malloc" ∧ retOf st1.data = Host.addrOf (k + c534.i) := hpc
    refine (mallocS2R h hSr hmal (A := c339) (B := c534) (o := false) (i := false) (o' := false)
        (i' := false) rfl rfl rfl rfl rfl rfl rfl rfl
      (Nat.le_refl _) (res := 95) (by decide) (lf := ⟨_, w339.S2, _⟩) hA (fun _ _ => ⟨nofun,
          nofun⟩) hm hpc rsp hrdi (Nat.mul_pos (by decide) hnp) hok hcov
      fun σ σ' st2 hr8 hruns _ _ _ _ _ hres => ⟨?_, rfl, CallRec.of_run hstp hcall.1 hcall.2 hruns hr8⟩).mono
        fun _ h => .inl h
    have he : ∀ j < 93, gC (σOfX [95] c534 w339.S2) [(.rax, 95)] []
        (c339.envAt k g st.data) st2.data j = g j := fun j hj =>
      (gC_gok _ _ _ _ st2.data j (by simp [exOf]; omega)).trans (gOf_low (σOfX_ge _ _ _) _ hj)
    have e94 : gC (σOfX [95] c534 w339.S2) [(.rax, 95)] [] (c339.envAt k g st.data) st2.data 94 = qLenS.eval
        (c339.envAt k g st.data) := by
      refine (gC_gok _ _ _ _ st2.data 94 (by simp [exOf])).trans ?_
      show (sv _ 94).eval _ = _
      rw [sv, h94c]
      rfl
    have e95 : gC (σOfX [95] c534 w339.S2) [(.rax, 95)] [] (c339.envAt k g st.data) st2.data 95 = reg st2.data
        .rax := rfl
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [e94]
      unfold qLenV
      rw [he 42 (by omega), he 43 (by omega)]
      rfl
    · rw [e94]
      exact hb
    · rw [he 42 (by omega)]
      exact mu_gt h5
    · rw [e94]
      exact hnp
    · rw [e95, e94, gbOf_lt he (by omega)]
      exact hres.imp_right (·.1)
  · -- `q`'s length is below the largest allocation
    obtain ⟨-, ⟨hx, -⟩, -⟩ := hl
    have hge := n_ge (x := qLenS) hx
    have hq := qLenV_nat h hA.p.1.1 h6
    have hl' := hf.len
    rw [show qLenS.eval (c339.envAt k g st.data) = qLenV g from rfl, hq] at hge
    omega

/-- **From `split_stack`'s start** (`c339`): `w339` stops, reaches `c574` with no slot, or calls `malloc` of `q`'s
bytes, its contract (with `Sr + 8 ≤ S` bytes of stack) returning at `c534`. -/
theorem c339_step (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S)
    (hmal : MallocSpec rt Sr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 c339 (fun _ _ _ => True) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 c534 (X534 σs m0) g st2) ∨
      (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 c574 (QAt σs m0) g st2) ∨ Stp st2) st :=
  (c339_stepC (Stp := Stp) hp h hSr hmal hA).mono fun _ h =>
    h.imp_left fun ⟨g, hA⟩ => ⟨g, { hA with p := hA.p.imp fun _ h => h.1 }⟩

omit [StopOk Stp a] in
/-- **From `q`'s `malloc`'s return** (`c534`): a null block (ghost 95 `0`) comes to a failed allocation
(`handle_error`, 361), else `w534` reaches `c574`. -/
theorem c534_stepF (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 c534 (X534 σs m0) g st)
    :
    Eventually (step1 Host.exe) (fun st2 => (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 c574 (QAt σs m0) g st2) ∨
        Stp st2 ∨ (FailStop st2 ∧ g 95 = 0)) st := by
  have hrs : c534.rs[0]? = some (17, 2896) := rfl
  obtain ⟨-, -, _, hr0, -, hx0⟩ := id hA.p
  refine At2.walkB (cuts := cutsS2) (jt := jt) hp hA w534 ⟨trivial, trivial, trivial⟩ ?_
  obtain ⟨-, -, r1⟩ := stopsA_rsp
  refine ⟨fun st1 hl => ?_, fun s hl => ?_, trivial⟩
  swap
  · obtain ⟨hm, ⟨hc, -⟩, hpc⟩ := hl
    have h0 : g 95 = 0 := by
      revert hc
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
      intro h
      simpa using h
    exact (fail_leaf_rawB (lf := ⟨[], w534.S1, _⟩) hp hA hrs hm r1 w534_fail rfl hpc
      (hx0.2.2.resolve_right fun hb => (hr0.rt.1.2.1.2.2 _ hb.1.1.1).2.2.1 h0).2).mono
      fun _ h => .inr (.inr ⟨h, h0⟩)
  obtain ⟨hm, ⟨hc, -⟩, hpc⟩ := hl
  obtain ⟨hok, hcov⟩ := w534_ok
  have h95 : g 95 ≠ 0 := ne_zero_of hc
  refine .done _ (.inl ⟨_, edgeP h hS8 (A := c534) (B := c574) (rA := []) (rB := []) (ax := [])
      (bx := []) rfl rfl rfl rfl rfl hA hm hpc (σl := [])
    (fun _ hq => absurd hq List.not_mem_nil) (p := rD) hok
    (fun σ _ _ hq => limS2_blk h hA (o := false) (i := false) rfl rfl hA.p.1.1.2.2.2.1 ⟨nofun, nofun⟩ hq)
    (fun _ hq => .inl (covered_all (fun _ _ => rfl) hcov hq)) (fresh2_none (by decide))
        (fun _ hq => absurd hq List.not_mem_nil)
    (fun _ hq => absurd hq List.not_mem_nil) fun σ hP ⟨hq, hpos, hx⟩ hkb hk => ?_⟩)
  have hb := hx.resolve_left fun h => h95 h.1
  exact ⟨hq, .inr ⟨hpos, hb.keep hkb hb.1.1.1⟩⟩

/-- **From `q`'s `malloc`'s return** (`c534`): a null block stops (`handle_error`), else `w534` reaches `c574`. -/
theorem c534_step (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 c534 (X534 σs m0) g st)
    :
    Eventually (step1 Host.exe) (fun st2 => (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 c574 (QAt σs m0) g st2) ∨
        Stp
        st2) st :=
  (c534_stepF (Stp := Stp) hp h hS8 hA).mono fun s h =>
    h.imp_right fun h => h.elim id fun h => StopOk.fail (a := a) s h.1

end

end

end ProverAsm.Layout.X64.Build
